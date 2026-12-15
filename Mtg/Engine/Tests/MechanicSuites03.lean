import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander

/-! ## Consolidated from `Ingest.lean` -/

section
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

namespace Mtg.Engine.Tests.Ingest
open Mtg.Engine.Tests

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

end Mtg.Engine.Tests.Ingest
end

/-! ## Consolidated from `Poisonous.lean` -/

section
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

namespace Mtg.Engine.Tests.Poisonous
open Mtg.Engine.Tests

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
  (KeywordAbility.counted .poisonous 1).displayOrder == 131 &&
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

end Mtg.Engine.Tests.Poisonous
end

/-! ## Consolidated from `Absorb.lean` -/

section
/-!
# Absorb (CR 702.64)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.64 (`702.64a`, `702.64b`, `702.64c`):
- Parser, AST, `CountedKeyword.absorb`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.hasAbsorb`, `KeywordAbility.absorbValues`, `KeywordAbility.expand`,
  `KeywordAbility.displayOrder`, `HasTextChange` identity (CR 612.1 / 612.2 / 207.2a / 702.1),
  CR 122.1b non-keyword-counter guard, negative parse guards (word numbers, bare `Absorb`,
  negative counts, `Absorb X`), explicit CR 702.64a static wording equivalence (`"If a source
  would deal damage to this creature, prevent N of that damage."`), and `renderFullOracle`
  structural `BEq CardDef` round-trips across *Lymph Sliver* (official Gatherer Oracle text),
  standalone, reminder-text, inline, duplicate/mixed, `Absorb 0`, noncreature (Planeswalker,
  Vehicle), transforming DFC, Morph, static/tribal/Equipment/Aura/Emblem/token/mechanic-label
  (`Max speed —`, `Solved —`, `∞ —`)/Backup/temporary, keyword-predicate (`with` / `without
  absorb`), `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.64a core damage-prevention semantics:
  - Partial and full prevention for noncombat and combat damage (attacking & blocking),
    recording exact `DamageEvent.prevented` amounts (`min(d, N)`)
  - `Absorb 0` prevents no damage and emits no `DamageEvent.prevented`
  - Noncreature permanents with Absorb (Planeswalker CR 700.7 / 120.3c preventing loyalty
    removal in combat and noncombat; crewed Vehicle CR 702.122)
  - Exact runtime equivalence with explicit CR 702.64a static wording
  - Damage triggers (`"Whenever this creature is dealt damage"`) suppressed on full prevention
    and firing on partial prevention
  - Indestructible + Absorb still prevents damage (reducing marked damage and Lifelink)
- CR 702.64b per-source, per-event isolation & combat/keyword interactions:
  - Multiple simultaneous sources: multi-blocker combat (two blockers each absorbed separately)
    and mass damage (*Pyroclasm*-style spell across multiple Absorb creatures)
  - Same source at different times: Double strike (first-strike + regular combat damage steps)
    and repeated spells/activations
  - Single source, single event: self-fight (CR 701.14c: single `2 * power` event absorbed once)
    vs. regular fight (CR 701.14a)
  - Trample (CR 702.19b ignoring prevention on lethal assignment) and Deathtouch + Trample
    (CR 702.2c / 702.19b: 1 lethal prevented → survives vs. 2 assigned → 1 dealt → dies)
  - Deathtouch (CR 702.2 / 704.5h), Lifelink (CR 702.15), Wither (CR 702.80), Infect (CR 702.90),
    excess damage (CR 120.10), and departed LKI damage sources (CR 113.7a / 608.2h)
- CR 702.64c cumulative multiple instances & CR 615.12 / 616.1 replacement/prevention interactions:
  - Printed duplicates (`Absorb 1, Absorb 1`), mixed (`Absorb 1, Absorb 2`, `Absorb 2, Absorb 0`),
    dual *Lymph Sliver*s, and printed + lord + Equipment stacking without spurious prompts
  - CR 615.12 unpreventable damage: global (`"Damage can't be prevented this turn."`) and
    combat-only (`"Combat damage can't be prevented."` still allowing noncombat Absorb)
  - CR 616.1 non-commuting interactive ordering:
    - `Absorb 1` + *Furnace of Rath* (`x2`), plus 3-step interleaved `Absorb 1` + `Absorb 2` +
      *Furnace of Rath* (`x2`) proving CR 702.64c separate application
    - `Absorb 0` + *Furnace of Rath* (`x2`): no prompt
    - `Absorb 2` + additive `+2` damage modifier (*Torbran*-style) on 1 damage (CR 615.6 / 614.7a)
    - `Absorb 1` + Shield counter preservation on 1 damage
    - `Absorb 1` + CR 615.7 finite prevention shield preservation
    - `Absorb 1` + *Hyperion, Supreme Hero* (`preventAllButDamageToPermanent 1`)
    - `Absorb 1` + *Panther Habit* (`preventDamagePutCounters`)
    - `Absorb 1` + *Heroic Sacrifice* damage redirection (CR 614.9: creature A → creature B and
      player combat damage → creature B)
- Layers 1a/3/6, Morph (CR 708), transforming DFCs (CR 712), Phasing (CR 702.26), non-battlefield
  zones (CR 113.6 / 702.178b), multiplayer (3-player FFA incl. CR 800.4a departure & Two-Headed
  Giant CR 810.5 / 810.7), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.Absorb
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def abMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def abEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def abRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def abIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def abPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def abEnterPermanent (g : Game) (card : CardDef) (ctrl : PlayerId) : Game :=
  let (g1, obj) := g.allocObject card ctrl (.outside ctrl) none
  let (g2, _) := g1.putOntoBattlefield obj.id ctrl (summoningSick := false)
  g2

private def abCastToBf (g : Game) (p : PlayerId) (card : CardDef) : Game :=
  let g0 := abPassTo g p
  let g1 := addToHand (abEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle (mustApply (mustApply g1 p (.cast cid)) p .pay) 50

private def abCastTargetPerm (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := abPassTo g p
  let g1 := addToHand (abEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle
    (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent target))) p .pay) 50

private def abCastTargetPermToPrompt (g : Game) (p : PlayerId) (card : CardDef)
    (target : ObjectId) : Game :=
  let g0 := abPassTo g p
  let g1 := addToHand (abEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  let g2 := mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent target))) p .pay
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.over || g.stack.isEmpty then g
      else
        match g.pending with
        | .chooseReplacement .. => g
        | .none => go (mustApply g g.priority .pass) n
        | _ => go (applyIdle g) n
  go g2 30

private def abCastTargetTwoPerms (g : Game) (p : PlayerId) (card : CardDef)
    (t0 t1 : ObjectId) : Game :=
  let g0 := abPassTo g p
  let g1 := addToHand (abEveryColor g0 p 10) card p
  let cid := (handCardNamed g1 p card.name).id
  Idle.settle
    (mustApply
      (mustApply (mustApply (mustApply g1 p (.cast cid)) p (.target (.permanent t0)))
        p (.target (.permanent t1)))
      p .pay) 50

private def abAdvanceToMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "abAdvanceToMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def abAttackAndBlock (g : Game) (attackers : Array ObjectId)
    (blocks : Array (ObjectId × ObjectId)) (defender : PlayerId := ⟨1⟩) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let g2 := mustApply g1 p (.declareAttackers attackers (defender := some defender))
  let g3 := skipToPending (Idle.settle g2 20) .declareBlockers 40
  let bp := g3.currentBlockersPlayer
  let g4 := mustApply g3 bp (.declareBlockers blocks)
  skipTo g4 .postcombatMain 120

private def abAttackPlaneswalker (g : Game) (attacker : ObjectId) (pw : ObjectId) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let g2 := mustApply g1 p (.declareAttackers #[attacker] (planeswalkers := #[some pw]))
  let g3 := skipToPending (Idle.settle g2 20) .declareBlockers 40
  let bp := g3.currentBlockersPlayer
  let g4 := mustApply g3 bp (.declareBlockers #[])
  skipTo g4 .postcombatMain 120

private def abPreventedOnSince (g : Game) (oid : ObjectId) (startIdx : Nat) : Nat :=
  (g.events.extract startIdx g.events.size).foldl (fun acc ev =>
    match ev.change with
    | .rules (.damage (.prevented _ (.permanent eo) amt)) =>
      if eo.id == some oid then acc + amt else acc
    | _ => acc) 0

private def abBfHas (g : Game) (name : String) : Bool :=
  g.battlefield.any (fun o => o.isOnBattlefield && o.name == name)

private def abGyHas (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def abLife (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

private def abPickRepl (pred : ReplacementId → Bool) (g : Game) : Game :=
  match g.pending with
  | .chooseReplacement p choices =>
    match choices.find? pred with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def abSettleReplOrder (preds : Array (ReplacementId → Bool)) (g : Game) : Game :=
  let g1 := preds.foldl (fun acc pred =>
    let acc' := abPickRepl pred acc
    let rec stepToNext (cur : Game) : Nat → Game
      | 0 => cur
      | n + 1 =>
        if cur.over || cur.stack.isEmpty then cur
        else
          match cur.pending with
          | .chooseReplacement .. => cur
          | .none => stepToNext (mustApply cur cur.priority .pass) n
          | _ => stepToNext (applyIdle cur) n
    stepToNext acc' 25) g
  Idle.settle g1 50

/-! ### 1. Parser, Structural AST, Explicit CR 702.64a Equivalence & Canonical `ToOracle` Round-Trip -/

-- Official Gatherer Oracle text of Lymph Sliver (Future Sight)
private def abLymphSliver : CardDef :=
  fromOracle [
    "Lymph Sliver", "{4}{W}", "Creature — Sliver", "3/3",
    "All Sliver creatures have absorb 1."
  ]

private def abLymphSliverRem : CardDef :=
  fromOracle [
    "Lymph Sliver Rem Test", "{4}{W}", "Creature — Sliver", "3/3",
    "All Sliver creatures have absorb 1. (If a source would deal damage to a Sliver, prevent 1 of that damage.)"
  ]

private def abAbsorb1 : CardDef :=
  fromOracle [
    "Absorb Guard Test", "{2}{W}", "Creature — Human Soldier", "3/3",
    "Absorb 1 (If a source would deal damage to this creature, prevent 1 of that damage.)"
  ]

private def abAbsorb2 : CardDef :=
  fromOracle [
    "Absorb Warden Test", "{3}{W}", "Creature — Human Soldier", "3/3",
    "Absorb 2"
  ]

private def abAbsorb0 : CardDef :=
  fromOracle [
    "Absorb Zero Test", "{1}{W}", "Creature — Human", "2/2",
    "Absorb 0"
  ]

private def abAbsorb2Small : CardDef :=
  fromOracle [
    "Absorb Squire Test", "{1}{W}", "Creature — Human", "2/2",
    "Absorb 2"
  ]

private def abAbsorb1Small : CardDef :=
  fromOracle [
    "Absorb Recruit Test", "{1}{W}", "Creature — Human", "2/2",
    "Absorb 1"
  ]

private def abAbsorb1Big : CardDef :=
  fromOracle [
    "Absorb Giant Test", "{3}{W}", "Creature — Giant", "4/4",
    "Absorb 1"
  ]

private def abAbsorbInline : CardDef :=
  fromOracle [
    "Absorb Angel Test", "{3}{W}", "Creature — Angel", "3/3",
    "Flying, absorb 2"
  ]

private def abAbsorbDup11 : CardDef :=
  fromOracle [
    "Dual Absorb Test", "{3}{W}", "Creature — Soldier", "3/3",
    "Absorb 1",
    "Absorb 1"
  ]

private def abAbsorbMix12 : CardDef :=
  fromOracle [
    "Mixed Absorb Test", "{4}{W}", "Creature — Soldier", "4/4",
    "Absorb 1",
    "Absorb 2"
  ]

private def abAbsorbMix20 : CardDef :=
  fromOracle [
    "Mixed Zero Absorb Test", "{3}{W}", "Creature — Soldier", "3/3",
    "Absorb 2",
    "Absorb 0"
  ]

private def abExplicitStatic2 : CardDef :=
  fromOracle [
    "Explicit Absorb Creature Test", "{3}{W}", "Creature — Human Soldier", "3/3",
    "If a source would deal damage to this creature, prevent 2 of that damage."
  ]

private def abExplicitStaticPerm2 : CardDef :=
  fromOracle [
    "Explicit Absorb Perm Test", "{3}{W}", "Creature — Human Soldier", "3/3",
    "If a source would deal damage to this permanent, prevent 2 of that damage."
  ]

private def abPlaneswalkerAbsorb2 : CardDef :=
  fromOracle [
    "Jace of the Absorb Test", "{2}{W}", "Legendary Planeswalker — Jace", "Loyalty: 3",
    "Absorb 2"
  ]

private def abVehicleAbsorb2 : CardDef :=
  fromOracle [
    "Absorb Cruiser Test", "{3}", "Artifact — Vehicle", "4/4",
    "Absorb 2",
    "Crew 1"
  ]

private def abDfcAbsorb2 : CardDef :=
  fromOracle [
    "Mild Squire Ab Test // Armored Squire Ab Test",
    "{1}{W}", "Creature — Human", "2/2",
    "{0}: Transform this creature.",
    "//",
    "Armored Squire Ab Test", "Creature — Human Knight", "2/2",
    "Absorb 2"
  ]

private def abMorphAbsorb2 : CardDef :=
  fromOracle [
    "Veiled Shieldbearer Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Absorb 2",
    "Morph {1}{W}"
  ]

private def abEquipmentAbsorb2 : CardDef :=
  fromOracle [
    "Absorb Plate Test", "{1}", "Artifact — Equipment",
    "Equipped creature has absorb 2.",
    "Equip {1}"
  ]

private def abAuraAbsorb2 : CardDef :=
  fromOracle [
    "Absorb Blessing Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has absorb 2."
  ]

private def abEmblemAbsorb2 : CardDef :=
  fromOracle [
    "Absorb Banner Test", "{W}", "Sorcery",
    "You get an emblem with \"Creatures you control have absorb 2.\""
  ]

private def abTempGrantAbsorb2 : CardDef :=
  fromOracle [
    "Moment of Absorb Test", "{W}", "Instant",
    "Target creature gains absorb 2 until end of turn."
  ]

private def abTokenAbsorb1 : CardDef :=
  fromOracle [
    "Call Absorb Token Test", "{1}{W}", "Sorcery",
    "Create a 2/2 white Soldier creature token with absorb 1."
  ]

private def abMaxSpeedCard : CardDef :=
  fromOracle [
    "Max Speed Absorb Test", "{2}{W}", "Creature — Human", "2/2",
    "Start your engines!",
    "Max speed — This creature has absorb 2."
  ]

private def abSolvedCase : CardDef :=
  fromOracle [
    "Case of the Absorb Shield Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more creatures.",
    "Solved — Creatures you control have absorb 2."
  ]

private def abInfinityCard : CardDef :=
  fromOracle [
    "Harnessed Absorb Test", "{2}{W}", "Creature — Human", "2/2",
    "{0}: Harness this creature.",
    "∞ — This creature has absorb 2."
  ]

private def abBackupCard : CardDef :=
  fromOracle [
    "Absorb Mentor Test", "{2}{W}", "Creature — Human", "2/2",
    "Backup 1",
    "Absorb 2"
  ]

private def abPredLord : CardDef :=
  fromOracle [
    "Absorb Lord Test", "{2}{W}", "Enchantment",
    "Creatures you control with absorb get +1/+1."
  ]

private def abPredNoBlock : CardDef :=
  fromOracle [
    "Absorb Gate Test", "{2}{W}", "Enchantment",
    "Creatures without absorb can't block."
  ]

private def abDepLifelink : CardDef :=
  fromOracle [
    "Absorb Lifelink Dep Test", "{2}{W}", "Enchantment",
    "Creatures with absorb have lifelink."
  ]

private def abLoseAbsorb1 : CardDef :=
  fromOracle [
    "Strip Absorb 1 Test", "{U}", "Instant",
    "Target creature loses absorb 1 until end of turn."
  ]

private def abCantHaveAbsorb2 : CardDef :=
  fromOracle [
    "Forbid Absorb 2 Test", "{1}{B}", "Enchantment",
    "Creatures your opponents control can't have absorb 2."
  ]

private def abDressDown : CardDef :=
  fromOracle [
    "Dress Down Ab Test", "{1}{U}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def abClone : CardDef :=
  fromOracle [
    "Clone Ab Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def abCopyToken : CardDef :=
  fromOracle [
    "Copy Token Ab Test", "{2}{U}", "Sorcery",
    "Create a token that's a copy of target creature you control."
  ]

private def abVanillaBear : CardDef :=
  fromOracle ["Vanilla Bear Ab Test", "{1}{G}", "Creature — Bear", "2/2"]

private def abVanillaSliver : CardDef :=
  fromOracle ["Metallic Sliver Ab Test", "{1}", "Artifact Creature — Sliver", "2/2"]

private def abVanillaGoblin : CardDef :=
  fromOracle ["Goblin Piker Ab Test", "{1}{R}", "Creature — Goblin", "2/2"]

private def abVanilla33 : CardDef :=
  fromOracle ["Centaur Courser Ab Test", "{2}{G}", "Creature — Centaur", "3/3"]

private def abVanilla55 : CardDef :=
  fromOracle ["Gigantosaurus Ab Test", "{3}{G}", "Creature — Dinosaur", "5/5"]

private def abDoubleStrike22 : CardDef :=
  fromOracle [
    "Fencing Ace Ab Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Double strike"
  ]

private def abTrample55 : CardDef :=
  fromOracle [
    "Trampling Beast Ab Test", "{3}{G}", "Creature — Beast", "5/5",
    "Trample"
  ]

private def abDtTrample55 : CardDef :=
  fromOracle [
    "Venomous Beast Ab Test", "{3}{G}{B}", "Creature — Beast", "5/5",
    "Deathtouch, trample"
  ]

private def abDeathtouch11 : CardDef :=
  fromOracle [
    "Typhoid Rats Ab Test", "{B}", "Creature — Rat", "1/1",
    "Deathtouch"
  ]

private def abDeathtouch22 : CardDef :=
  fromOracle [
    "Gifted Aetherborn Ab Test", "{B}{B}", "Creature — Vampire", "2/2",
    "Deathtouch"
  ]

private def abLifelink33 : CardDef :=
  fromOracle [
    "Lifelink Knight Ab Test", "{2}{W}", "Creature — Knight", "3/3",
    "Lifelink"
  ]

private def abLifelink22 : CardDef :=
  fromOracle [
    "Lifelink Squire Ab Test", "{1}{W}", "Creature — Knight", "2/2",
    "Lifelink"
  ]

private def abWither33 : CardDef :=
  fromOracle [
    "Wither Brawler Ab Test", "{2}{R}", "Creature — Elemental", "3/3",
    "Wither"
  ]

private def abWither22 : CardDef :=
  fromOracle [
    "Wither Imp Ab Test", "{1}{B}", "Creature — Imp", "2/2",
    "Wither"
  ]

private def abInfect33 : CardDef :=
  fromOracle [
    "Infect Drake Ab Test", "{2}{G}", "Creature — Phyrexian", "3/3",
    "Infect"
  ]

private def abInfect22 : CardDef :=
  fromOracle [
    "Infect Myr Ab Test", "{2}", "Artifact Creature — Myr", "2/2",
    "Infect"
  ]

private def abIndestrAbsorb1 : CardDef :=
  fromOracle [
    "Indestructible Absorb Test", "{3}{W}", "Creature — God", "3/3",
    "Indestructible, absorb 1"
  ]

private def abEnrageAbsorb1 : CardDef :=
  fromOracle [
    "Enrage Absorb Test", "{2}{W}", "Creature — Dinosaur", "3/3",
    "Absorb 1",
    "Whenever this creature is dealt damage, you gain 1 life."
  ]

private def abAbsorb1Hero : CardDef :=
  fromOracle [
    "Absorb Hero Test", "{2}{W}", "Creature — Human Hero", "3/3",
    "Absorb 1"
  ]

private def abAbsorb1WithFiniteShield : CardDef :=
  fromOracle [
    "Shielded Absorb Test", "{2}{W}", "Creature — Human Soldier", "4/4",
    "Absorb 1",
    "{0}: Prevent the next 3 damage that would be dealt to this creature this turn."
  ]

private def abPing1 : CardDef :=
  fromOracle ["Ping 1 Ab Test", "{R}", "Instant", "This spell deals 1 damage to any target."]

private def abShock2 : CardDef :=
  fromOracle ["Shock 2 Ab Test", "{R}", "Instant", "This spell deals 2 damage to any target."]

private def abBolt3 : CardDef :=
  fromOracle ["Bolt 3 Ab Test", "{R}", "Instant", "This spell deals 3 damage to any target."]

private def abBlast4 : CardDef :=
  fromOracle ["Blast 4 Ab Test", "{2}{R}", "Instant", "This spell deals 4 damage to any target."]

private def abPyroclasm2 : CardDef :=
  fromOracle ["Pyroclasm Ab Test", "{1}{R}", "Sorcery", "This spell deals 2 damage to each creature."]

private def abFightSpell : CardDef :=
  fromOracle [
    "Prey Upon Ab Test", "{G}", "Sorcery",
    "Target creature you control fights target creature you don't control."
  ]

private def abNoPreventTurn : CardDef :=
  fromOracle [
    "Skullcrack Ab Test", "{1}{R}", "Instant",
    "Damage can't be prevented this turn."
  ]

private def abCombatNoPrevent : CardDef :=
  fromOracle [
    "Combat No Prevent Ab Test", "{1}{G}", "Enchantment",
    "Combat damage can't be prevented."
  ]

private def abFurnace : CardDef :=
  fromOracle [
    "Furnace Ab Test", "{1}{R}{R}{R}", "Enchantment",
    "If a source would deal damage to a permanent or player, it deals double that damage to that permanent or player instead."
  ]

private def abAddPlus2 : CardDef :=
  fromOracle [
    "Torbran Ab Test", "{1}{R}{R}", "Enchantment",
    "If a red source you control would deal damage to an opponent or a permanent an opponent controls, it deals that much damage plus 2 instead."
  ]

private def abPutShield : CardDef :=
  fromOracle [
    "Shield Boon Ab Test", "{W}", "Instant",
    "Put a shield counter on target creature."
  ]

private def abPhaseOut : CardDef :=
  fromOracle [
    "Phase Out Ab Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def abLkiPinger : CardDef :=
  fromOracle [
    "Sac Pinger Ab Test", "{R}", "Creature — Goblin", "1/1",
    "Sacrifice this creature: It deals 2 damage to target creature."
  ]

private def abExcess5 : CardDef :=
  fromOracle [
    "Flame Spill Ab Test", "{2}{R}", "Instant",
    "This spell deals 5 damage to target creature. Excess damage is dealt to that creature's controller instead."
  ]

private def abExcess4 : CardDef :=
  fromOracle [
    "Flame Spill 4 Ab Test", "{2}{R}", "Instant",
    "This spell deals 4 damage to target creature. Excess damage is dealt to that creature's controller instead."
  ]

private def abTextChangeSliverToGoblin : CardDef :=
  fromOracle [
    "Hack Ab Test", "{U}", "Instant",
    "Change the text of target permanent by replacing all instances of Sliver with Goblin."
  ]

#guard
  -- AST, KeywordTag, isCumulative, absorbValues, hasAbsorb, expand, displayOrder, HasTextChange,
  -- CR 122.1b non-keyword-counter guard, negative parse guards, explicit CR 702.64a equivalence,
  -- and structural BEq CardDef round-trips across all Oracle forms.
  let roundtripAll : Bool :=
    [abLymphSliver, abAbsorb1, abAbsorb2, abAbsorb0, abAbsorbInline, abAbsorbDup11,
     abAbsorbMix12, abAbsorbMix20, abExplicitStatic2, abPlaneswalkerAbsorb2, abVehicleAbsorb2,
     abDfcAbsorb2, abMorphAbsorb2, abEquipmentAbsorb2, abAuraAbsorb2, abEmblemAbsorb2,
     abTempGrantAbsorb2, abTokenAbsorb1, abMaxSpeedCard, abSolvedCase, abInfinityCard,
     abBackupCard, abPredLord, abPredNoBlock, abDepLifelink, abLoseAbsorb1, abCantHaveAbsorb2].all
      abRoundtripOk
  let reminderEqOk : Bool :=
    abLymphSliver.staticAbilities == abLymphSliverRem.staticAbilities &&
    abAbsorb1.keywords == #[Keyword.absorb 1] &&
    abAbsorbDup11.keywords == #[Keyword.absorb 1, Keyword.absorb 1] &&
    abAbsorbMix12.keywords == #[Keyword.absorb 1, Keyword.absorb 2] &&
    abAbsorbMix20.keywords == #[Keyword.absorb 2, Keyword.absorb 0] &&
    abAbsorb0.keywords == #[Keyword.absorb 0]
  let astHelpersOk : Bool :=
    CountedKeyword.absorb.oracleName == "absorb" &&
    CountedKeyword.ofOracle? "absorb" == some .absorb &&
    CountedKeyword.absorb.isCumulative &&
    (Keyword.absorb 2).isCumulative &&
    KeywordAbility.hasAbsorb #[Keyword.absorb 0] &&
    !KeywordAbility.hasAbsorb #[Keyword.flying] &&
    KeywordAbility.absorbValues #[Keyword.flying, Keyword.absorb 1, Keyword.absorb 2, Keyword.absorb 0] == #[1, 2, 0] &&
    KeywordAbility.merge #[Keyword.absorb 1] #[Keyword.absorb 1] == #[Keyword.absorb 1, Keyword.absorb 1] &&
    (Keyword.absorb 2).matchesTag (.param (.counted .absorb)) &&
    (Keyword.absorb 0).matchesTag (.param (.counted .absorb)) &&
    KeywordTag.ofOracle? "absorb" == some (.param (.counted .absorb)) &&
    (KeywordAbility.expand (Keyword.absorb 2)).staticAbilities == abExplicitStatic2.staticAbilities &&
    abExplicitStatic2.staticAbilities == abExplicitStaticPerm2.staticAbilities &&
    (KeywordAbility.expand (Keyword.absorb 2)).triggeredAbilities.isEmpty &&
    (KeywordAbility.expand (Keyword.absorb 2)).activatedAbilities.isEmpty &&
    KeywordAbility.displayOrder (Keyword.absorb 1) == 118 + CountedKeyword.absorb.displayOffset &&
    KeywordAbility.displayOrder (Keyword.absorb 1) < KeywordAbility.displayOrder (.foretell {}) &&
    HasTextChange.applyTextChanges #[.replaceCreatureType .sliver .goblin, .replaceColorWord .white .red] (Keyword.absorb 2) == Keyword.absorb 2 &&
    CounterKind.all.all (fun k => k.grantedKeyword? != some (Keyword.absorb 1))
  let negParseOk : Bool :=
    abIsErr (parseOracleCard "Bad Ab Word\n{1}{W}\nCreature — Human\nAbsorb two\n1/1") &&
    abIsErr (parseOracleCard "Bad Ab Bare\n{1}{W}\nCreature — Human\nAbsorb\n1/1") &&
    abIsErr (parseOracleCard "Bad Ab Neg\n{1}{W}\nCreature — Human\nAbsorb -1\n1/1") &&
    abIsErr (parseOracleCard "Bad Ab X\n{1}{W}\nCreature — Human\nAbsorb X\n1/1")
  roundtripAll && reminderEqOk && astHelpersOk && negParseOk

/-! ### 2. CR 702.64a Core Damage Prevention (Combat, Noncombat, `Absorb 0`, Noncreatures, Explicit Equivalence) -/

#guard
  -- (i) Noncombat partial prevention (3 dmg vs Absorb 1 -> 2 marked, 1 prevented, survives)
  -- and full prevention (1 dmg vs Absorb 2 -> 0 marked, EXACTLY 1 prevented, NOT 2; 2 dmg vs Absorb 2 -> 0 marked, 2 prevented).
  let g0 := addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩
  let a1Id := (namedPermanent g0 "Absorb Guard Test").id
  let ev0 := g0.events.size
  let gBolt := abCastTargetPerm g0 ⟨1⟩ abBolt3 a1Id
  let g1 := addPermanent abMain abAbsorb2 ⟨0⟩ ⟨0⟩
  let a2Id := (namedPermanent g1 "Absorb Warden Test").id
  let ev1 := g1.events.size
  let gPing := abCastTargetPerm g1 ⟨1⟩ abPing1 a2Id
  let ev2 := gPing.events.size
  let gShock := abCastTargetPerm gPing ⟨1⟩ abShock2 a2Id
  let noncombatOk :=
    (gBolt.object! a1Id).isOnBattlefield &&
    (gBolt.object! a1Id).status.damage == 2 &&
    abPreventedOnSince gBolt a1Id ev0 == 1 &&
    (gPing.object! a2Id).isOnBattlefield &&
    (gPing.object! a2Id).status.damage == 0 &&
    abPreventedOnSince gPing a2Id ev1 == 1 &&
    (gShock.object! a2Id).isOnBattlefield &&
    (gShock.object! a2Id).status.damage == 0 &&
    abPreventedOnSince gShock a2Id ev2 == 2
  -- (ii) `Absorb 0`: 2 damage to 2/2 with Absorb 0 kills it and emits 0 prevented damage.
  let gZ0 := addPermanent abMain abAbsorb0 ⟨0⟩ ⟨0⟩
  let zId := (namedPermanent gZ0 "Absorb Zero Test").id
  let evZ := gZ0.events.size
  let gZ1 := abCastTargetPerm gZ0 ⟨1⟩ abShock2 zId
  let zeroOk :=
    !abBfHas gZ1 "Absorb Zero Test" &&
    abGyHas gZ1 ⟨0⟩ "Absorb Zero Test" &&
    abPreventedOnSince gZ1 zId evZ == 0
  -- (iii) Combat damage (both attacking & blocking): 3/3 Absorb 1 vs 3/3 vanilla -> Absorb survives (2 marked), vanilla dies!
  let gC0 := addPermanent (addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩) abVanilla33 ⟨1⟩ ⟨1⟩
  let attId := (namedPermanent gC0 "Absorb Guard Test").id
  let blkId := (namedPermanent gC0 "Centaur Courser Ab Test").id
  let gC1 := abAttackAndBlock gC0 #[attId] #[(blkId, attId)]
  let gCRev0 := addPermanent (addPermanent abMain abVanilla33 ⟨0⟩ ⟨0⟩) abAbsorb1 ⟨1⟩ ⟨1⟩
  let attR := (namedPermanent gCRev0 "Centaur Courser Ab Test").id
  let blkR := (namedPermanent gCRev0 "Absorb Guard Test").id
  let gCRev1 := abAttackAndBlock gCRev0 #[attR] #[(blkR, attR)]
  let combatCoreOk :=
    (gC1.object! attId).isOnBattlefield && (gC1.object! attId).status.damage == 2 &&
    !abBfHas gC1 "Centaur Courser Ab Test" &&
    (gCRev1.object! blkR).isOnBattlefield && (gCRev1.object! blkR).status.damage == 2 &&
    !abBfHas gCRev1 "Centaur Courser Ab Test"
  -- (iv) Noncreature permanent with Absorb (CR 700.7 / 120.3c): Planeswalker with Absorb 2 (loyalty 3).
  -- Hit by Bolt 3 -> loses 1 loyalty (2 left, survives); hit by Shock 2 -> loses 0 loyalty (stays at 2);
  -- attacked by 3/3 combat damage -> loses 1 loyalty (1 left, survives!).
  let gPw0 := abEnterPermanent (addPermanent abMain abVanilla33 ⟨0⟩ ⟨0⟩) abPlaneswalkerAbsorb2 ⟨1⟩
  let pwId := (namedPermanent gPw0 "Jace of the Absorb Test").id
  let pwAttId := (namedPermanent gPw0 "Centaur Courser Ab Test").id
  let gPw1 := abCastTargetPerm gPw0 ⟨0⟩ abBolt3 pwId
  let gPw2 := abCastTargetPerm gPw1 ⟨0⟩ abShock2 pwId
  let gPw3 := abAttackPlaneswalker gPw2 pwAttId pwId
  let pwOk :=
    (gPw1.object! pwId).status.counterCount .loyalty == 2 &&
    (gPw2.object! pwId).status.counterCount .loyalty == 2 &&
    (gPw3.object! pwId).isOnBattlefield &&
    (gPw3.object! pwId).status.counterCount .loyalty == 1
  -- (v) Crewed Vehicle with Absorb 2 (CR 702.122): crewed 4/4 fights 3/3 -> takes 1 damage.
  let gVeh0 := addPermanent (addPermanent (addPermanent abMain abVehicleAbsorb2 ⟨0⟩ ⟨0⟩) abVanillaBear ⟨0⟩ ⟨0⟩) abVanilla33 ⟨1⟩ ⟨1⟩
  let vehId := (namedPermanent gVeh0 "Absorb Cruiser Test").id
  let pilotId := (namedPermanent gVeh0 "Vanilla Bear Ab Test").id
  let opp33Id := (namedPermanent gVeh0 "Centaur Courser Ab Test").id
  let gVehCrew := Idle.settle (mustApply (mustApply gVeh0 ⟨0⟩ (.activate vehId 0)) ⟨0⟩ (.choosePermanents #[pilotId])) 40
  let gVehCombat := abAttackAndBlock gVehCrew #[vehId] #[(opp33Id, vehId)]
  let vehOk :=
    (gVehCombat.object! vehId).isOnBattlefield &&
    (gVehCombat.object! vehId).status.damage == 1 &&
    !abBfHas gVehCombat "Centaur Courser Ab Test"
  -- (vi) Exact runtime equivalence with explicit CR 702.64a static wording (noncombat & combat).
  let gExpA0 := addPermanent (addPermanent abMain abAbsorb2 ⟨0⟩ ⟨0⟩) abVanilla33 ⟨1⟩ ⟨1⟩
  let gExpB0 := addPermanent (addPermanent abMain abExplicitStatic2 ⟨0⟩ ⟨0⟩) abVanilla33 ⟨1⟩ ⟨1⟩
  let gExpA1 := abCastTargetPerm gExpA0 ⟨1⟩ abBolt3 (namedPermanent gExpA0 "Absorb Warden Test").id
  let gExpB1 := abCastTargetPerm gExpB0 ⟨1⟩ abBolt3 (namedPermanent gExpB0 "Explicit Absorb Creature Test").id
  let gExpA2 := abCastTargetPerm gExpA1 ⟨1⟩ abShock2 (namedPermanent gExpA1 "Absorb Warden Test").id
  let gExpB2 := abCastTargetPerm gExpB1 ⟨1⟩ abShock2 (namedPermanent gExpB1 "Explicit Absorb Creature Test").id
  let gExpAC := abAttackAndBlock gExpA0 #[(namedPermanent gExpA0 "Absorb Warden Test").id]
    #[((namedPermanent gExpA0 "Centaur Courser Ab Test").id, (namedPermanent gExpA0 "Absorb Warden Test").id)]
  let gExpBC := abAttackAndBlock gExpB0 #[(namedPermanent gExpB0 "Explicit Absorb Creature Test").id]
    #[((namedPermanent gExpB0 "Centaur Courser Ab Test").id, (namedPermanent gExpB0 "Explicit Absorb Creature Test").id)]
  let equivOk :=
    (namedPermanent gExpA1 "Absorb Warden Test").status.damage == 1 &&
    (namedPermanent gExpB1 "Explicit Absorb Creature Test").status.damage == 1 &&
    (namedPermanent gExpA2 "Absorb Warden Test").status.damage == 1 &&
    (namedPermanent gExpB2 "Explicit Absorb Creature Test").status.damage == 1 &&
    (namedPermanent gExpAC "Absorb Warden Test").status.damage == 1 &&
    (namedPermanent gExpBC "Explicit Absorb Creature Test").status.damage == 1
  -- (vii) Damage trigger suppression vs. firing, and Indestructible + Absorb 1.
  let gEnr0 := addPermanent abMain abEnrageAbsorb1 ⟨0⟩ ⟨0⟩
  let enrId := (namedPermanent gEnr0 "Enrage Absorb Test").id
  let life0 := abLife gEnr0 ⟨0⟩
  let gEnr1 := abCastTargetPerm gEnr0 ⟨1⟩ abPing1 enrId -- 1 prevented -> 0 dealt -> NO trigger!
  let gEnr2 := abCastTargetPerm gEnr1 ⟨1⟩ abShock2 enrId -- 1 prevented, 1 dealt -> triggers (+1 life)!
  let gInd0 := addPermanent (addPermanent abMain abIndestrAbsorb1 ⟨0⟩ ⟨0⟩) abLifelink33 ⟨1⟩ ⟨1⟩
  let indId := (namedPermanent gInd0 "Indestructible Absorb Test").id
  let llId := (namedPermanent gInd0 "Lifelink Knight Ab Test").id
  let llLife0 := abLife gInd0 ⟨1⟩
  let gInd1 := abAttackAndBlock gInd0 #[indId] #[(llId, indId)]
  let trigIndOk :=
    abLife gEnr1 ⟨0⟩ == life0 &&
    abLife gEnr2 ⟨0⟩ == life0 + 1 &&
    (gInd1.object! indId).isOnBattlefield &&
    (gInd1.object! indId).status.damage == 2 &&
    abLife gInd1 ⟨1⟩ == llLife0 + 2
  noncombatOk && zeroOk && combatCoreOk && pwOk && vehOk && equivOk && trigIndOk

/-! ### 3. CR 702.64b Per-Source / Per-Event Isolation & Combat/Keyword Interactions -/

#guard
  -- (i) Multiple simultaneous sources (CR 702.64b):
  -- 4/4 Absorb 1 blocked by TWO 2/2 Bears -> prevents 1 from EACH blocker (1 + 1 = 2 marked, survives!).
  let gMb0 := addPermanent (addPermanent (addPermanent abMain abAbsorb1Big ⟨0⟩ ⟨0⟩) abVanillaBear ⟨1⟩ ⟨1⟩) abVanillaBear ⟨1⟩ ⟨1⟩
  let bigId := (namedPermanent gMb0 "Absorb Giant Test").id
  let oppBears := (gMb0.creaturesControlledBy ⟨1⟩).map (·.id)
  let evMb := gMb0.events.size
  let gMb1 := abAttackAndBlock gMb0 #[bigId] #[(oppBears[0]!, bigId), (oppBears[1]!, bigId)]
  -- Mass damage (*Pyroclasm* 2 dmg to each creature): two Absorb 1 creatures each prevent 1 -> each takes 1!
  let gPy0 := addPermanent (addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩) abAbsorb1Small ⟨1⟩ ⟨1⟩
  let gPy1 := abCastToBf gPy0 ⟨0⟩ abPyroclasm2
  let multiSrcOk :=
    (gMb1.object! bigId).isOnBattlefield &&
    (gMb1.object! bigId).status.damage == 2 &&
    abPreventedOnSince gMb1 bigId evMb == 2 &&
    (namedPermanent gPy1 "Absorb Guard Test").status.damage == 1 &&
    (namedPermanent gPy1 "Absorb Recruit Test").status.damage == 1
  -- (ii) Same source at different times (CR 702.64b):
  -- 2/2 Double strike attacking into 3/3 Absorb 1 -> first-strike prevents 1 (1 marked), regular prevents 1 (2 marked total, survives!).
  let gDs0 := addPermanent (addPermanent abMain abDoubleStrike22 ⟨0⟩ ⟨0⟩) abAbsorb1 ⟨1⟩ ⟨1⟩
  let dsAtt := (namedPermanent gDs0 "Fencing Ace Ab Test").id
  let dsBlk := (namedPermanent gDs0 "Absorb Guard Test").id
  let evDs := gDs0.events.size
  let gDs1 := abAttackAndBlock gDs0 #[dsAtt] #[(dsBlk, dsAtt)]
  -- Two separate Shock 2 spells at different times on 3/3 Absorb 1 -> prevents 1 each -> 1 + 1 = 2 marked!
  let gRep0 := addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩
  let repId := (namedPermanent gRep0 "Absorb Guard Test").id
  let gRep1 := abCastTargetPerm (abCastTargetPerm gRep0 ⟨1⟩ abShock2 repId) ⟨1⟩ abShock2 repId
  let multiTimeOk :=
    (gDs1.object! dsBlk).isOnBattlefield &&
    (gDs1.object! dsBlk).status.damage == 2 &&
    abPreventedOnSince gDs1 dsBlk evDs == 2 &&
    (gRep1.object! repId).isOnBattlefield &&
    (gRep1.object! repId).status.damage == 2
  -- (iii) Self-fight (CR 701.14c: single 2*power event -> Absorb 1 prevents 1 once, 4-1=3 -> dies!)
  -- vs. regular fight (CR 701.14a: 3/3 Absorb 1 fights 3/3 -> takes 2, survives; other takes 3, dies!).
  let gSf0 := addPermanent abMain abAbsorb1Small ⟨0⟩ ⟨0⟩
  let sfId := (namedPermanent gSf0 "Absorb Recruit Test").id
  let evSf := gSf0.events.size
  let gSf1 := (gSf0.fightCreatures (gSf0.object! sfId) (gSf0.object! sfId)).checkSBA
  let gF0 := addPermanent (addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩) abVanilla33 ⟨1⟩ ⟨1⟩
  let fA := (namedPermanent gF0 "Absorb Guard Test").id
  let fB := (namedPermanent gF0 "Centaur Courser Ab Test").id
  let gF1 := abCastTargetTwoPerms gF0 ⟨0⟩ abFightSpell fA fB
  let fightOk :=
    !abBfHas gSf1 "Absorb Recruit Test" &&
    abPreventedOnSince gSf1 sfId evSf == 1 &&
    (gF1.object! fA).isOnBattlefield &&
    (gF1.object! fA).status.damage == 2 &&
    !abBfHas gF1 "Centaur Courser Ab Test"
  -- (iv) Trample (CR 702.19b) & Deathtouch + Trample (CR 702.2c / 702.19b):
  -- 5/5 Trample blocked by 2/2 Absorb 1 -> assigns 2 lethal (ignoring Absorb!) to blocker + 3 to player ->
  -- blocker absorbs 1 (takes 1, SURVIVES!), player loses 3!
  let gTr0 := addPermanent (addPermanent abMain abTrample55 ⟨0⟩ ⟨0⟩) abAbsorb1Small ⟨1⟩ ⟨1⟩
  let trAtt := (namedPermanent gTr0 "Trampling Beast Ab Test").id
  let trBlk := (namedPermanent gTr0 "Absorb Recruit Test").id
  let trLife0 := abLife gTr0 ⟨1⟩
  let gTr1 := abAttackAndBlock gTr0 #[trAtt] #[(trBlk, trAtt)]
  -- 5/5 Deathtouch + Trample blocked by 2/2 Absorb 1:
  -- Default assignment (1 to blocker, 4 to player): 1 prevented -> blocker takes 0 & SURVIVES Deathtouch SBA, player loses 4!
  let gDtTr0 := addPermanent (addPermanent abMain abDtTrample55 ⟨0⟩ ⟨0⟩) abAbsorb1Small ⟨1⟩ ⟨1⟩
  let dtAtt := (namedPermanent gDtTr0 "Venomous Beast Ab Test").id
  let dtBlk := (namedPermanent gDtTr0 "Absorb Recruit Test").id
  let dtLife0 := abLife gDtTr0 ⟨1⟩
  let gDtTrDefault := abAttackAndBlock gDtTr0 #[dtAtt] #[(dtBlk, dtAtt)]
  -- With two blockers (2/2 Absorb 1 + 2/2 Bear), combat-damage assignment opens: assigning 2 to
  -- Absorb 1 blocker + 1 to Bear + 2 to player deals 1 Deathtouch damage through Absorb 1 -> BOTH die!
  let gDtTr20 := addPermanent gDtTr0 abVanillaBear ⟨1⟩ ⟨1⟩
  let dtBear := (namedPermanent gDtTr20 "Vanilla Bear Ab Test").id
  let gDtTrA := skipToPending gDtTr20 .declareAttackers 40
  let gDtTrB := mustApply gDtTrA ⟨0⟩ (.declareAttackers #[dtAtt] (defender := some ⟨1⟩))
  let gDtTrC := skipToPending (Idle.settle gDtTrB 20) .declareBlockers 40
  let gDtTrD := mustApply gDtTrC ⟨1⟩ (.declareBlockers #[(dtBlk, dtAtt), (dtBear, dtAtt)])
  let gDtTrAssign := skipToPending gDtTrD (.assignCombatDamage ⟨0⟩ true) 40
  let gDtTrKill :=
    skipTo
      (mustApply gDtTrAssign ⟨0⟩ (.assignCombatDamage #[{ source := dtAtt, toCreatures := #[(dtBlk, 2), (dtBear, 1)], toPlayer := 2 }]))
      .postcombatMain 120
  let trampleOk :=
    (gTr1.object! trBlk).isOnBattlefield &&
    (gTr1.object! trBlk).status.damage == 1 &&
    abLife gTr1 ⟨1⟩ == trLife0 - 3 &&
    (gDtTrDefault.object! dtBlk).isOnBattlefield &&
    (gDtTrDefault.object! dtBlk).status.damage == 0 &&
    abLife gDtTrDefault ⟨1⟩ == dtLife0 - 4 &&
    !abBfHas gDtTrKill "Absorb Recruit Test" &&
    !abBfHas gDtTrKill "Vanilla Bear Ab Test" &&
    abLife gDtTrKill ⟨1⟩ == dtLife0 - 2
  -- (v) Deathtouch, Lifelink, Wither, Infect, Excess Damage, and Departed LKI Source:
  -- 1/1 Deathtouch vs 2/2 Absorb 1 -> 0 dealt -> survives; 2/2 Deathtouch vs 3/3 Absorb 1 -> 1 dealt -> dies!
  let gDt1 := abAttackAndBlock
    (addPermanent (addPermanent abMain abDeathtouch11 ⟨0⟩ ⟨0⟩) abAbsorb1Small ⟨1⟩ ⟨1⟩)
    #[(namedPermanent (addPermanent abMain abDeathtouch11 ⟨0⟩ ⟨0⟩) "Typhoid Rats Ab Test").id]
    #[((namedPermanent (addPermanent (addPermanent abMain abDeathtouch11 ⟨0⟩ ⟨0⟩) abAbsorb1Small ⟨1⟩ ⟨1⟩) "Absorb Recruit Test").id,
       (namedPermanent (addPermanent abMain abDeathtouch11 ⟨0⟩ ⟨0⟩) "Typhoid Rats Ab Test").id)]
  let gDt2Setup := addPermanent (addPermanent abMain abDeathtouch22 ⟨0⟩ ⟨0⟩) abAbsorb1 ⟨1⟩ ⟨1⟩
  let gDt2 := abAttackAndBlock gDt2Setup
    #[(namedPermanent gDt2Setup "Gifted Aetherborn Ab Test").id]
    #[((namedPermanent gDt2Setup "Absorb Guard Test").id, (namedPermanent gDt2Setup "Gifted Aetherborn Ab Test").id)]
  -- Lifelink 2/2 vs 2/2 Absorb 2 -> 0 dealt -> 0 life gained!
  let gLl0 := addPermanent (addPermanent abMain abLifelink22 ⟨0⟩ ⟨0⟩) abAbsorb2Small ⟨1⟩ ⟨1⟩
  let gLl1 := abAttackAndBlock gLl0
    #[(namedPermanent gLl0 "Lifelink Squire Ab Test").id]
    #[((namedPermanent gLl0 "Absorb Squire Test").id, (namedPermanent gLl0 "Lifelink Squire Ab Test").id)]
  -- Wither 3/3 vs 3/3 Absorb 2 -> 1 `-1/-1` counter; Wither 2/2 vs 3/3 Absorb 2 -> 0 `-1/-1` counters!
  let gW3Setup := addPermanent (addPermanent abMain abWither33 ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨1⟩ ⟨1⟩
  let gW3 := abAttackAndBlock gW3Setup
    #[(namedPermanent gW3Setup "Wither Brawler Ab Test").id]
    #[((namedPermanent gW3Setup "Absorb Warden Test").id, (namedPermanent gW3Setup "Wither Brawler Ab Test").id)]
  let gW2Setup := addPermanent (addPermanent abMain abWither22 ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨1⟩ ⟨1⟩
  let gW2 := abAttackAndBlock gW2Setup
    #[(namedPermanent gW2Setup "Wither Imp Ab Test").id]
    #[((namedPermanent gW2Setup "Absorb Warden Test").id, (namedPermanent gW2Setup "Wither Imp Ab Test").id)]
  -- Infect 3/3 vs 3/3 Absorb 2 -> 1 `-1/-1` counter; Infect 2/2 vs 3/3 Absorb 2 -> 0 `-1/-1` counters!
  let gI3Setup := addPermanent (addPermanent abMain abInfect33 ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨1⟩ ⟨1⟩
  let gI3 := abAttackAndBlock gI3Setup
    #[(namedPermanent gI3Setup "Infect Drake Ab Test").id]
    #[((namedPermanent gI3Setup "Absorb Warden Test").id, (namedPermanent gI3Setup "Infect Drake Ab Test").id)]
  let gI2Setup := addPermanent (addPermanent abMain abInfect22 ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨1⟩ ⟨1⟩
  let gI2 := abAttackAndBlock gI2Setup
    #[(namedPermanent gI2Setup "Infect Myr Ab Test").id]
    #[((namedPermanent gI2Setup "Absorb Warden Test").id, (namedPermanent gI2Setup "Infect Myr Ab Test").id)]
  -- Excess damage:
  -- (a) CR 120.4a (*Flame Spill*): excess split happens BEFORE CR 120.4b prevention (Absorb):
  --     5 dmg to 2/2 Absorb 2 -> 2 to creature (all 2 absorbed -> survives with 0 marked!) + 3 excess to controller;
  --     4 dmg to 2/2 Absorb 2 -> 2 to creature (all 2 absorbed -> survives with 0 marked!) + 2 excess to controller.
  -- (b) CR 120.10 (post-dealt excess check): checks AFTER CR 120.4b prevention (Absorb):
  --     5 dmg to 2/2 Absorb 2 -> 3 dealt (1 excess life gained); 4 dmg -> 2 dealt (0 excess life gained).
  let gEx0 := addPermanent abMain abAbsorb2Small ⟨1⟩ ⟨1⟩
  let exId := (namedPermanent gEx0 "Absorb Squire Test").id
  let exLife0 := abLife gEx0 ⟨1⟩
  let gEx5 := abCastTargetPerm gEx0 ⟨0⟩ abExcess5 exId
  let gEx4 := abCastTargetPerm gEx0 ⟨0⟩ abExcess4 exId
  let postExcess5 : Effect := {
    targets := .creature
    body := .bind ⟨0⟩
      (.damage (.deal .this (.targetSlot 0) (.const 5) { trackExcess := true }))
      (Instruction.gainLife (.stepMetric .excessDamage ⟨0⟩))
  }
  let postExcess4 : Effect := {
    targets := .creature
    body := .bind ⟨0⟩
      (.damage (.deal .this (.targetSlot 0) (.const 4) { trackExcess := true }))
      (Instruction.gainLife (.stepMetric .excessDamage ⟨0⟩))
  }
  let exP0Life0 := abLife gEx0 ⟨0⟩
  let gPostEx5 := gEx0.applyEffect ⟨0⟩ postExcess5 #[.permanent exId]
  let gPostEx4 := gEx0.applyEffect ⟨0⟩ postExcess4 #[.permanent exId]
  -- Departed LKI source (CR 113.7a / 608.2h): Sac Pinger deals 2 damage after being sacrificed -> Absorb 1 prevents 1!
  let gLki0 := addPermanent (addPermanent abMain abLkiPinger ⟨0⟩ ⟨0⟩) abAbsorb1 ⟨1⟩ ⟨1⟩
  let pingerId := (namedPermanent gLki0 "Sac Pinger Ab Test").id
  let lkiTgt := (namedPermanent gLki0 "Absorb Guard Test").id
  let gLki1 := Idle.settle
    (mustApply (mustApply gLki0 ⟨0⟩ (.activate pingerId 0)) ⟨0⟩ (.target (.permanent lkiTgt))) 40
  let kwInteractOk :=
    abBfHas gDt1 "Absorb Recruit Test" &&
    !abBfHas gDt2 "Absorb Guard Test" &&
    abLife gLl1 ⟨0⟩ == abLife gLl0 ⟨0⟩ &&
    (namedPermanent gW3 "Absorb Warden Test").status.counterCount .minusOneMinusOne == 1 &&
    (namedPermanent gW2 "Absorb Warden Test").status.counterCount .minusOneMinusOne == 0 &&
    (namedPermanent gI3 "Absorb Warden Test").status.counterCount .minusOneMinusOne == 1 &&
    (namedPermanent gI2 "Absorb Warden Test").status.counterCount .minusOneMinusOne == 0 &&
    (gEx5.object! exId).isOnBattlefield && (gEx5.object! exId).status.damage == 0 &&
    abLife gEx5 ⟨1⟩ == exLife0 - 3 &&
    (gEx4.object! exId).isOnBattlefield && (gEx4.object! exId).status.damage == 0 &&
    abLife gEx4 ⟨1⟩ == exLife0 - 2 &&
    abLife gPostEx5 ⟨0⟩ == exP0Life0 + 1 &&
    abLife gPostEx4 ⟨0⟩ == exP0Life0 &&
    !abBfHas gLki1 "Sac Pinger Ab Test" &&
    (gLki1.object! lkiTgt).status.damage == 1
  multiSrcOk && multiTimeOk && fightOk && trampleOk && kwInteractOk

/-! ### 4. CR 702.64c Cumulative Multiple Instances & CR 615.12 / 616.1 Replacement/Prevention Interactions -/

#guard
  -- (i) Cumulative multiple instances (CR 702.64c): no spurious choice prompts between Absorb instances!
  let gDup0 := addPermanent abMain abAbsorbDup11 ⟨0⟩ ⟨0⟩
  let gDup1 := abCastTargetPerm gDup0 ⟨1⟩ abBolt3 (namedPermanent gDup0 "Dual Absorb Test").id
  let gMix0 := addPermanent abMain abAbsorbMix12 ⟨0⟩ ⟨0⟩
  let gMix1 := abCastTargetPerm gMix0 ⟨1⟩ abBlast4 (namedPermanent gMix0 "Mixed Absorb Test").id
  let gMixZ0 := addPermanent abMain abAbsorbMix20 ⟨0⟩ ⟨0⟩
  let gMixZ1 := abCastTargetPerm gMixZ0 ⟨1⟩ abBolt3 (namedPermanent gMixZ0 "Mixed Zero Absorb Test").id
  -- Dual Lymph Sliver (`All Sliver creatures have absorb 1.` x 2): Sliver prevents 2, non-Sliver Bear prevents 0!
  let gSliv0 :=
    addPermanent (addPermanent (addPermanent (addPermanent abMain abLymphSliver ⟨0⟩ ⟨0⟩) abLymphSliver ⟨0⟩ ⟨0⟩)
      abVanillaSliver ⟨0⟩ ⟨0⟩) abVanillaBear ⟨0⟩ ⟨0⟩
  let slivId := (namedPermanent gSliv0 "Metallic Sliver Ab Test").id
  let bearId := (namedPermanent gSliv0 "Vanilla Bear Ab Test").id
  let gSliv1 := abCastTargetPerm gSliv0 ⟨1⟩ abBolt3 slivId -- 3 - 1 - 1 = 1 marked!
  let gSlivBear := abCastTargetPerm gSliv0 ⟨1⟩ abShock2 bearId -- 2 marked -> dies!
  -- Printed Absorb 1 + Lymph Sliver (on a Sliver? Use Equipment Absorb 2 + Aura Absorb 2 + printed Absorb 1 = 5!)
  let gStack0 := addPermanent (addPermanent (abEveryColor abMain ⟨0⟩ 10) abAbsorb1 ⟨0⟩ ⟨0⟩) abEquipmentAbsorb2 ⟨0⟩ ⟨0⟩
  let stTgt := (namedPermanent gStack0 "Absorb Guard Test").id
  let stEq := (namedPermanent gStack0 "Absorb Plate Test").id
  let gStack1 := Idle.settle
    (mustApply (mustApply (mustApply gStack0 ⟨0⟩ (.activate stEq 0)) ⟨0⟩ (.target (.permanent stTgt))) ⟨0⟩ .pay) 40
  let gStack2 := abCastTargetPerm gStack1 ⟨0⟩ abAuraAbsorb2 stTgt -- Absorb 1 + 2 + 2 = 5!
  let gStackHit := abCastTargetPerm gStack2 ⟨1⟩ abBlast4 stTgt -- 4 prevented -> 0 marked!
  let cumOk :=
    gDup1.pending == .none && (namedPermanent gDup1 "Dual Absorb Test").status.damage == 1 &&
    gMix1.pending == .none && (namedPermanent gMix1 "Mixed Absorb Test").status.damage == 1 &&
    gMixZ1.pending == .none && (namedPermanent gMixZ1 "Mixed Zero Absorb Test").status.damage == 1 &&
    gSliv1.pending == .none && (gSliv1.object! slivId).status.damage == 1 &&
    !abBfHas gSlivBear "Vanilla Bear Ab Test" &&
    gStackHit.pending == .none && (gStackHit.object! stTgt).status.damage == 0
  -- (ii) CR 615.12 Unpreventable damage:
  -- Global "Damage can't be prevented this turn": 3 dmg to 3/3 Absorb 2 kills it, 0 prevented!
  let gNp0 := addPermanent abMain abAbsorb2 ⟨0⟩ ⟨0⟩
  let npId := (namedPermanent gNp0 "Absorb Warden Test").id
  let gNp1 := abCastToBf gNp0 ⟨0⟩ abNoPreventTurn
  let evNp := gNp1.events.size
  let gNp2 := abCastTargetPerm gNp1 ⟨1⟩ abBolt3 npId
  -- Combat-only "Combat damage can't be prevented": bypassed in combat (3/3 vs 3/3 Absorb 2 -> Absorb dies!),
  -- yet noncombat Bolt 3 STILL prevented by 2 (1 marked, survives)!
  let gCnp0 := addPermanent (addPermanent (addPermanent abMain abCombatNoPrevent ⟨0⟩ ⟨0⟩) abVanilla33 ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨1⟩ ⟨1⟩
  let cnpAtt := (namedPermanent gCnp0 "Centaur Courser Ab Test").id
  let cnpBlk := (namedPermanent gCnp0 "Absorb Warden Test").id
  let gCnpCombat := abAttackAndBlock gCnp0 #[cnpAtt] #[(cnpBlk, cnpAtt)]
  let gCnpBolt := abCastTargetPerm gCnp0 ⟨0⟩ abBolt3 cnpBlk
  let unprevOk :=
    !abBfHas gNp2 "Absorb Warden Test" &&
    abPreventedOnSince gNp2 npId evNp == 0 &&
    !abBfHas gCnpCombat "Absorb Warden Test" &&
    (gCnpBolt.object! cnpBlk).isOnBattlefield &&
    (gCnpBolt.object! cnpBlk).status.damage == 1
  -- (iii) CR 616.1 Non-commuting interactive ordering:
  -- (a) Absorb 1 + Furnace of Rath (x2) on 3 dmg to 6/6 (or 4/4 Giant):
  --     Absorb first: (3 - 1) * 2 = 4 (lethal on 4/4 -> dies!).
  --     Furnace first: (3 * 2) - 1 = 5 (lethal on 4/4; let's use 5/5? Use Bolt 3 -> 4 vs 5 on 6/6 or Shock 2 -> 2 vs 3 on 4/4!).
  --     With Shock 2 on 4/4 Absorb 1 + Furnace: Absorb first => (2 - 1) * 2 = 2; Furnace first => (2 * 2) - 1 = 3!
  let gFn0 := addPermanent (addPermanent abMain abAbsorb1Big ⟨0⟩ ⟨0⟩) abFurnace ⟨1⟩ ⟨1⟩
  let fnId := (namedPermanent gFn0 "Absorb Giant Test").id
  let gFnPrompt := abCastTargetPermToPrompt gFn0 ⟨1⟩ abShock2 fnId
  let fnPromptOk : Bool :=
    match gFnPrompt.pending with
    | .chooseReplacement p cs =>
      p == ⟨0⟩ &&
      cs.any (fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false) &&
      cs.any (fun r => r.kind == .multiplyDamage)
    | _ => false
  let gFnAbsFirst := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gFnPrompt
  let gFnMulFirst := abSettleReplOrder #[fun r => r.kind == .multiplyDamage] gFnPrompt
  -- (b) 3-step interleaved choice (CR 702.64c): Absorb 1 + Absorb 2 + Furnace x2 on Bolt 3 to 4/4:
  --     Order 1: Absorb 1 -> Absorb 2 -> (3 - 1 - 2 = 0, Furnace skipped -> 0 marked!)
  --     Order 2: Absorb 1 -> Furnace -> Absorb 2 -> ((3 - 1) * 2) - 2 = 2 marked!
  --     Order 3: Furnace -> Absorb 1 -> Absorb 2 -> (3 * 2) - 1 - 2 = 3 marked!
  let g3s0 := addPermanent (addPermanent abMain abAbsorbMix12 ⟨0⟩ ⟨0⟩) abFurnace ⟨1⟩ ⟨1⟩
  let s3Id := (namedPermanent g3s0 "Mixed Absorb Test").id
  let g3sPrompt := abCastTargetPermToPrompt g3s0 ⟨1⟩ abBolt3 s3Id
  let g3sOrd1 := abSettleReplOrder #[
    fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false,
    fun r => match r.kind with | .absorbPreventDamage 1 2 => true | _ => false
  ] g3sPrompt
  let g3sOrd2 := abSettleReplOrder #[
    fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false,
    fun r => r.kind == .multiplyDamage
  ] g3sPrompt
  let g3sOrd3 := abSettleReplOrder #[
    fun r => r.kind == .multiplyDamage
  ] g3sPrompt
  -- (c) Absorb 0 + Furnace x2: NO choice prompt, straight to 4 damage (kills 2/2)!
  let gZFn0 := addPermanent (addPermanent abMain abAbsorb0 ⟨0⟩ ⟨0⟩) abFurnace ⟨1⟩ ⟨1⟩
  let gZFn1 := abCastTargetPermToPrompt gZFn0 ⟨1⟩ abShock2 (namedPermanent gZFn0 "Absorb Zero Test").id
  -- (d) Absorb 2 + Torbran (+2 to red sources) on Ping 1:
  --     Absorb first -> 1 - 2 = 0 (CR 615.6 / 614.7a: +2 never applies -> 0 marked!)
  --     +2 first -> (1 + 2) - 2 = 1 marked!
  let gTb0 := addPermanent (addPermanent abMain abAbsorb2 ⟨0⟩ ⟨0⟩) abAddPlus2 ⟨1⟩ ⟨1⟩
  let tbId := (namedPermanent gTb0 "Absorb Warden Test").id
  let gTbPrompt := abCastTargetPermToPrompt gTb0 ⟨1⟩ abPing1 tbId
  let gTbAbsFirst := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 2 => true | _ => false] gTbPrompt
  let gTbAddFirst := abSettleReplOrder #[fun r => r.kind == .addNoncombatDamage] gTbPrompt
  -- (e) Absorb 1 + Shield counter on Ping 1:
  --     Absorb first -> 0 marked AND shield counter PRESERVED!
  --     Shield first -> 0 marked AND shield counter REMOVED!
  let gSh0 := addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩
  let shId := (namedPermanent gSh0 "Absorb Guard Test").id
  let gSh1 := abCastTargetPerm gSh0 ⟨0⟩ abPutShield shId
  let gShPrompt := abCastTargetPermToPrompt gSh1 ⟨1⟩ abPing1 shId
  let gShAbsFirst := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gShPrompt
  let gShShieldFirst := abSettleReplOrder #[fun r => r.kind == .shieldCounterPreventDamage] gShPrompt
  -- (f) Absorb 1 + CR 615.7 finite prevention shield (3) on Shock 2, then follow-up Bolt 3:
  --     Absorb first on Shock 2: uses 1 of shield (2 remaining) -> Bolt 3 (Absorb 1 + 2 shield) -> 0 marked!
  --     Finite shield first on Shock 2: uses 2 of shield (1 remaining) -> Bolt 3 (Absorb 1 + 1 shield) -> 1 marked!
  let gFin0 := addPermanent abMain abAbsorb1WithFiniteShield ⟨0⟩ ⟨0⟩
  let finId := (namedPermanent gFin0 "Shielded Absorb Test").id
  let gFinAct := Idle.settle (mustApply gFin0 ⟨0⟩ (.activate finId 0)) 40
  let gFinPrompt := abCastTargetPermToPrompt gFinAct ⟨1⟩ abShock2 finId
  let gFinAbsFirst1 := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gFinPrompt
  let gFinAbsFirst2 := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false]
    (abCastTargetPermToPrompt gFinAbsFirst1 ⟨1⟩ abBolt3 finId)
  let gFinShieldFirst1 := abSettleReplOrder
    #[fun r => r.kind == .preventAllDamageToPermanent] gFinPrompt
  let gFinShieldFirst2 := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false]
    (abCastTargetPermToPrompt gFinShieldFirst1 ⟨1⟩ abBolt3 finId)
  -- (g) Absorb 1 + Hyperion (`preventAllButDamageToPermanent 1`) on Shock 2 to Hero:
  --     Hyperion first (2 -> 1), then Absorb 1 (1 -> 0) -> 0 marked!
  --     Absorb 1 first (2 -> 1), then Hyperion (already <= 1) -> 1 marked!
  let gHyp0 := addPermanent (addPermanent abMain abAbsorb1Hero ⟨0⟩ ⟨0⟩) hyperionSupremeHero ⟨0⟩ ⟨0⟩
  let hypId := (namedPermanent gHyp0 "Absorb Hero Test").id
  let gHypPrompt := abCastTargetPermToPrompt gHyp0 ⟨1⟩ abShock2 hypId
  let gHypFirst := abSettleReplOrder #[fun r => r.kind == .preventAllButDamage] gHypPrompt
  let gHypAbsFirst := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gHypPrompt
  -- (h) Absorb 1 + Panther Habit (`preventDamagePutCounters`) on Bolt 3:
  --     Absorb first (3 -> 2), then Panther Habit -> 2 +1/+1 counters!
  --     Panther Habit first -> 3 +1/+1 counters!
  let gPh0 := addPermanent (addPermanent (abEveryColor abMain ⟨0⟩ 10) abAbsorb1 ⟨0⟩ ⟨0⟩) pantherHabit ⟨0⟩ ⟨0⟩
  let phTgt := (namedPermanent gPh0 "Absorb Guard Test").id
  let phEq := (namedPermanent gPh0 "Panther Habit").id
  let gPhEq := Idle.settle
    (mustApply (mustApply (mustApply gPh0 ⟨0⟩ (.activate phEq 0)) ⟨0⟩ (.target (.permanent phTgt))) ⟨0⟩ .pay) 40
  let gPhPrompt := abCastTargetPermToPrompt gPhEq ⟨1⟩ abBolt3 phTgt
  let gPhAbsFirst := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gPhPrompt
  let gPhHabitFirst := abSettleReplOrder #[fun r => r.kind == .preventDamagePutCounters] gPhPrompt
  -- (i) Absorb 1 + Heroic Sacrifice redirection (CR 614.9):
  --     Creature A (Absorb 1) -> redirected to Creature B (Absorb 1) on Bolt 3:
  --       A's Absorb 1 first (3 -> 2), redirect to B, B's Absorb 1 (2 -> 1) -> B has 1 marked!
  --       Redirect first (3 to B), B's Absorb 1 (3 -> 2) -> B has 2 marked!
  --     Combat damage (3/3) to Player 0 redirected to Creature B (Absorb 2) -> B takes 1 damage!
  let gRd0 := addPermanent (addPermanent abMain abAbsorb1 ⟨0⟩ ⟨0⟩) abAbsorb1Big ⟨0⟩ ⟨0⟩
  let rdA := (namedPermanent gRd0 "Absorb Guard Test").id
  let rdB := (namedPermanent gRd0 "Absorb Giant Test").id
  let gRd1 := abCastTargetPerm gRd0 ⟨0⟩ heroicSacrifice rdB
  let gRdPrompt := abCastTargetPermToPrompt gRd1 ⟨1⟩ abBolt3 rdA
  let gRdAbsFirst := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gRdPrompt
  let gRdRedirFirst := abSettleReplOrder #[fun r => r.kind == .redirectDamage] gRdPrompt
  let gRdC0 := addPermanent (addPermanent abMain abVanilla33 ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨1⟩ ⟨1⟩
  let rdCB := (namedPermanent gRdC0 "Absorb Warden Test").id
  let rdCAtt := (namedPermanent gRdC0 "Centaur Courser Ab Test").id
  let gRdC1 := abCastTargetPerm gRdC0 ⟨1⟩ heroicSacrifice rdCB
  let gRdC2 := abAttackAndBlock gRdC1 #[rdCAtt] #[]
  let repl616Ok :=
    fnPromptOk &&
    (gFnAbsFirst.object! fnId).status.damage == 2 &&
    (gFnMulFirst.object! fnId).status.damage == 3 &&
    (g3sOrd1.object! s3Id).status.damage == 0 &&
    (g3sOrd2.object! s3Id).status.damage == 2 &&
    (g3sOrd3.object! s3Id).status.damage == 3 &&
    gZFn1.pending == .none && !abBfHas gZFn1 "Absorb Zero Test" &&
    (gTbAbsFirst.object! tbId).status.damage == 0 &&
    (gTbAddFirst.object! tbId).status.damage == 1 &&
    (gShAbsFirst.object! shId).status.damage == 0 && (gShAbsFirst.object! shId).status.shield == 1 &&
    (gShShieldFirst.object! shId).status.damage == 0 && (gShShieldFirst.object! shId).status.shield == 0 &&
    (gFinAbsFirst2.object! finId).status.damage == 0 &&
    (gFinShieldFirst2.object! finId).status.damage == 1 &&
    (gHypFirst.object! hypId).status.damage == 0 &&
    (gHypAbsFirst.object! hypId).status.damage == 1 &&
    (gPhAbsFirst.object! phTgt).status.plusOnePlusOne == 2 &&
    (gPhHabitFirst.object! phTgt).status.plusOnePlusOne == 3 &&
    (gRdAbsFirst.object! rdB).status.damage == 1 &&
    (gRdRedirFirst.object! rdB).status.damage == 2 &&
    (gRdC2.object! rdCB).status.damage == 1
  cumOk && unprevOk && repl616Ok

/-! ### 5. Layers 1a/3/6, Morph, Transforming DFCs, Phasing, Non-Battlefield Zones, Multiplayer & Replay -/

#guard
  -- (i) Layer 1a copies (*Clone* CR 707.5 & token copy CR 707.2) + Layer 3 text change (CR 612.2):
  -- Clone of Absorb 2 prevents 2; token copy of Lymph Sliver gives Slivers +1 more Absorb;
  -- text-changing `Sliver -> Goblin` leaves printed Absorb 2 untouched while making Lymph Sliver
  -- grant Absorb 1 to Goblins instead of Slivers!
  let gCl0 := addPermanent abMain abAbsorb2 ⟨0⟩ ⟨0⟩
  let origAbId := (namedPermanent gCl0 "Absorb Warden Test").id
  let gCl1 := addToHand (abEveryColor gCl0 ⟨0⟩ 10) abClone ⟨0⟩
  let clCid := (handCardNamed gCl1 ⟨0⟩ "Clone Ab Test").id
  let gCl2 := mustApply (mustApply gCl1 ⟨0⟩ (.cast clCid)) ⟨0⟩ .pay
  let gClPrompt :=
    let rec go (g : Game) : Nat → Game
      | 0 => g
      | n + 1 =>
        if g.over || g.stack.isEmpty then g
        else match g.pending with
          | .chooseReplacement .. => g
          | .none => go (mustApply g g.priority .pass) n
          | _ => go (applyIdle g) n
    go gCl2 20
  let gCl3 : Game :=
    match gClPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun (c : ReplacementId) => c.kind == .entersAsCopy && c.grantor == some origAbId) with
      | some rid => Idle.settle (mustApply gClPrompt p (.chooseReplacement rid)) 40
      | none => gClPrompt
    | _ => gClPrompt
  let cloneId := ((gCl3.permanentsOf ⟨0⟩).find? fun o => o.id != origAbId).get!.id
  let gClHit := abCastTargetPerm gCl3 ⟨1⟩ abBolt3 cloneId
  let gTok0 := addPermanent (addPermanent abMain abLymphSliver ⟨0⟩ ⟨0⟩) abVanillaSliver ⟨0⟩ ⟨0⟩
  let lsId := (namedPermanent gTok0 "Lymph Sliver").id
  let gTok1 := abCastTargetPerm gTok0 ⟨0⟩ abCopyToken lsId
  let gTokHit := abCastTargetPerm gTok1 ⟨1⟩ abBolt3 (namedPermanent gTok1 "Metallic Sliver Ab Test").id
  let gTc0 :=
    addPermanent (addPermanent (addPermanent (addPermanent abMain abLymphSliver ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨0⟩ ⟨0⟩)
      abVanillaSliver ⟨0⟩ ⟨0⟩) abVanillaGoblin ⟨0⟩ ⟨0⟩
  let gTc1 := abCastTargetPerm gTc0 ⟨0⟩ abTextChangeSliverToGoblin (namedPermanent gTc0 "Lymph Sliver").id
  let gTc2 := abCastTargetPerm gTc1 ⟨0⟩ abTextChangeSliverToGoblin (namedPermanent gTc1 "Absorb Warden Test").id
  let gTcHitAb := abCastTargetPerm gTc2 ⟨1⟩ abBolt3 (namedPermanent gTc2 "Absorb Warden Test").id
  let gTcHitGob := abCastTargetPerm gTc2 ⟨1⟩ abShock2 (namedPermanent gTc2 "Goblin Piker Ab Test").id
  let gTcHitSliv := abCastTargetPerm gTc2 ⟨1⟩ abShock2 (namedPermanent gTc2 "Metallic Sliver Ab Test").id
  let copyTextOk :=
    (gClHit.object! cloneId).status.damage == 1 &&
    (gTokHit.object! (namedPermanent gTok1 "Metallic Sliver Ab Test").id).status.damage == 1 &&
    (namedPermanent gTcHitAb "Absorb Warden Test").status.damage == 1 &&
    (namedPermanent gTcHitGob "Goblin Piker Ab Test").isOnBattlefield &&
    (namedPermanent gTcHitGob "Goblin Piker Ab Test").status.damage == 1 &&
    !abBfHas gTcHitSliv "Metallic Sliver Ab Test"
  -- (ii) Layer 6 grants, removals, timestamps (CR 613.7), dependencies (CR 613.8), predicates,
  -- Emblem, `Max speed —` (incl. CR 702.178b non-battlefield guard), `Solved —`, `∞ —`, Backup,
  -- temporary grant + CR 514.2 cleanup expiry, selective `loseKeywords`, and `cantHaveKeywords`.
  let gMs0 := addToHand (addPermanent abMain abMaxSpeedCard ⟨0⟩ ⟨0⟩) abMaxSpeedCard ⟨0⟩
  let gMs1 := { gMs0 with players := gMs0.players.map fun pl =>
    if pl.id == ⟨0⟩ then { pl with speed := some 4 } else pl }
  let msBf := namedPermanent gMs1 "Max Speed Absorb Test"
  let msHand := handCardNamed gMs1 ⟨0⟩ "Max Speed Absorb Test"
  let gMsHit := abCastTargetPerm gMs1 ⟨1⟩ abShock2 msBf.id
  let gDdBefore := abCastTargetPerm (addPermanent (addPermanent abMain abDressDown ⟨1⟩ ⟨1⟩) abVanillaBear ⟨0⟩ ⟨0⟩)
    ⟨0⟩ abTempGrantAbsorb2 (namedPermanent (addPermanent (addPermanent abMain abDressDown ⟨1⟩ ⟨1⟩) abVanillaBear ⟨0⟩ ⟨0⟩) "Vanilla Bear Ab Test").id
  let gDdBeforeHit := abCastTargetPerm gDdBefore ⟨1⟩ abShock2 (namedPermanent gDdBefore "Vanilla Bear Ab Test").id
  let gDdAfter0 := addPermanent abMain abVanillaBear ⟨0⟩ ⟨0⟩
  let ddBearId := (namedPermanent gDdAfter0 "Vanilla Bear Ab Test").id
  let gDdAfter1 := abCastToBf (abCastTargetPerm gDdAfter0 ⟨0⟩ abTempGrantAbsorb2 ddBearId) ⟨1⟩ abDressDown
  let gDdAfterHit := abCastTargetPerm gDdAfter1 ⟨1⟩ abShock2 ddBearId
  -- CR 613.8 dependency: `"Creatures with absorb have lifelink."` sees Lymph Sliver regardless of timestamp order!
  let gDepA := addPermanent (addPermanent (addPermanent abMain abDepLifelink ⟨0⟩ ⟨0⟩) abLymphSliver ⟨0⟩ ⟨0⟩) abVanillaSliver ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent abMain abLymphSliver ⟨0⟩ ⟨0⟩) abDepLifelink ⟨0⟩ ⟨0⟩) abVanillaSliver ⟨0⟩ ⟨0⟩
  -- Keyword predicates (`with` / `without absorb`) match Absorb 2 AND Absorb 0, exclude vanilla!
  let gPred := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent abMain abPredLord ⟨0⟩ ⟨0⟩)
    abPredNoBlock ⟨0⟩ ⟨0⟩) abAbsorb2 ⟨0⟩ ⟨0⟩) abAbsorb0 ⟨0⟩ ⟨0⟩) abVanillaBear ⟨0⟩ ⟨0⟩
  -- Selective `loseKeywords` (`loses absorb 1` leaves `absorb 2`) and `cantHaveKeywords` (`can't have absorb 2` leaves `absorb 1`)!
  let gLose0 := addPermanent abMain abAbsorbMix12 ⟨0⟩ ⟨0⟩
  let loseId := (namedPermanent gLose0 "Mixed Absorb Test").id
  let gLose1 := abCastTargetPerm gLose0 ⟨1⟩ abLoseAbsorb1 loseId
  let gLoseHit := abCastTargetPerm gLose1 ⟨1⟩ abBolt3 loseId -- only Absorb 2 remains -> 1 marked!
  let gCant0 := addPermanent (addPermanent abMain abAbsorbMix12 ⟨0⟩ ⟨0⟩) abCantHaveAbsorb2 ⟨1⟩ ⟨1⟩
  let gCantHit := abCastTargetPerm gCant0 ⟨1⟩ abBolt3 (namedPermanent gCant0 "Mixed Absorb Test").id -- only Absorb 1 remains -> 2 marked!
  -- Emblem, Solved Case, Infinity, Backup, and EOT temporary grant + CR 514.2 cleanup expiry!
  let gEmb0 := addPermanent abMain abVanillaBear ⟨0⟩ ⟨0⟩
  let gEmb1 := abCastToBf gEmb0 ⟨0⟩ abEmblemAbsorb2
  let gEmbHit := abCastTargetPerm gEmb1 ⟨1⟩ abShock2 (namedPermanent gEmb1 "Vanilla Bear Ab Test").id
  let gCase0 := addPermanent (addPermanent (addPermanent abMain abSolvedCase ⟨0⟩ ⟨0⟩) abVanillaBear ⟨0⟩ ⟨0⟩) abVanillaBear ⟨0⟩ ⟨0⟩
  let gCaseSolved := abAdvanceToMainOf gCase0 ⟨1⟩
  let gInf0 := addPermanent (abEveryColor abMain ⟨0⟩ 10) abInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Absorb Test").id
  let gInf1 := Idle.settle (mustApply (mustApply gInf0 ⟨0⟩ (.activate infId 0)) ⟨0⟩ .pay) 40
  let gBk0 := addPermanent abMain abVanillaBear ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Ab Test").id
  let gBkCast := addToHand (abEveryColor gBk0 ⟨0⟩ 10) abBackupCard ⟨0⟩
  let bkCardId := (handCardNamed gBkCast ⟨0⟩ "Absorb Mentor Test").id
  let gBkEnter := passBoth (mustApply (mustApply gBkCast ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay)
  let gBkRes : Game :=
    match gBkEnter.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEnter p (.target (.permanent bkBearId))) 40
    | _ => Idle.settle gBkEnter 40
  let gTmp0 := addPermanent abMain abVanillaBear ⟨0⟩ ⟨0⟩
  let tmpId := (namedPermanent gTmp0 "Vanilla Bear Ab Test").id
  let gTmp1 := abCastTargetPerm gTmp0 ⟨0⟩ abTempGrantAbsorb2 tmpId
  let gTmpNext := abAdvanceToMainOf gTmp1 ⟨0⟩
  let layer6Ok :=
    gMs1.hasAbsorb msBf && !gMs1.hasAbsorb msHand && (gMsHit.object! msBf.id).status.damage == 0 &&
    (gDdBeforeHit.object! (namedPermanent gDdBefore "Vanilla Bear Ab Test").id).status.damage == 0 &&
    !abBfHas gDdAfterHit "Vanilla Bear Ab Test" &&
    gDepA.hasLifelink (namedPermanent gDepA "Metallic Sliver Ab Test") &&
    gDepB.hasLifelink (namedPermanent gDepB "Metallic Sliver Ab Test") &&
    gPred.power (namedPermanent gPred "Absorb Warden Test") == 4 &&
    gPred.power (namedPermanent gPred "Absorb Zero Test") == 3 &&
    gPred.power (namedPermanent gPred "Vanilla Bear Ab Test") == 2 &&
    gPred.mayDeclareAsBlocker (namedPermanent gPred "Absorb Warden Test") &&
    gPred.mayDeclareAsBlocker (namedPermanent gPred "Absorb Zero Test") &&
    !gPred.mayDeclareAsBlocker (namedPermanent gPred "Vanilla Bear Ab Test") &&
    (gLoseHit.object! loseId).status.damage == 1 &&
    (gCantHit.object! (namedPermanent gCant0 "Mixed Absorb Test").id).status.damage == 2 &&
    (gEmbHit.object! (namedPermanent gEmb1 "Vanilla Bear Ab Test").id).status.damage == 0 &&
    !gCase0.hasAbsorb (namedPermanent gCase0 "Vanilla Bear Ab Test") &&
    gCaseSolved.hasAbsorb (namedPermanent gCaseSolved "Vanilla Bear Ab Test") &&
    !gInf0.hasAbsorb (gInf0.object! infId) &&
    gInf1.hasAbsorb (gInf1.object! infId) &&
    gBkRes.hasAbsorb (gBkRes.object! bkBearId) &&
    gTmp1.hasAbsorb (gTmp1.object! tmpId) &&
    !gTmpNext.hasAbsorb (gTmpNext.object! tmpId)
  -- (iii) Face-down Morph masking (CR 708.2a / 708.8 / 116.2b):
  -- While face down, printed Absorb 2 is masked (Shock 2 kills it); after turning face up, Absorb 2 prevents Shock 2!
  let gM0 := addToHand (abEveryColor abMain ⟨0⟩ 10) abMorphAbsorb2 ⟨0⟩
  let mCid := (handCardNamed gM0 ⟨0⟩ "Veiled Shieldbearer Test").id
  let gM1 := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCid)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let mPerm := (gM1.permanentsOf ⟨0⟩).find? (·.status.faceDown) |>.get!
  let gMDownHit := abCastTargetPerm gM1 ⟨1⟩ abShock2 mPerm.id
  let gMUp := Idle.settle (mustApply (mustApply (abEveryColor gM1 ⟨0⟩ 5) ⟨0⟩ (.activate mPerm.id 0)) ⟨0⟩ .pay) 40
  let gMUpHit := abCastTargetPerm gMUp ⟨1⟩ abShock2 mPerm.id
  -- Transforming DFC (CR 712.11a / 712.15): front face has no Absorb (Shock 2 kills); back face has Absorb 2 (survives Shock 2)!
  let gDfc0 := addPermanent abMain abDfcAbsorb2 ⟨0⟩ ⟨0⟩
  let dfcId := (namedPermanent gDfc0 "Mild Squire Ab Test").id
  let gDfcFrontHit := abCastTargetPerm gDfc0 ⟨1⟩ abShock2 dfcId
  let gDfcBack := Idle.settle (mustApply gDfc0 ⟨0⟩ (.activate dfcId 0)) 40
  let gDfcBackHit := abCastTargetPerm gDfcBack ⟨1⟩ abShock2 dfcId
  -- Phasing (CR 702.26b): phased-out Lymph Sliver stops granting Absorb 1 until it phases back in!
  let gPh0 := addPermanent (addPermanent abMain abLymphSliver ⟨0⟩ ⟨0⟩) abVanillaSliver ⟨0⟩ ⟨0⟩
  let phLsId := (namedPermanent gPh0 "Lymph Sliver").id
  let phSlivId := (namedPermanent gPh0 "Metallic Sliver Ab Test").id
  let gPhOut := abCastTargetPerm gPh0 ⟨0⟩ abPhaseOut phLsId
  let gPhIn := abAdvanceToMainOf gPhOut ⟨0⟩
  let morphDfcPhaseOk :=
    !gM1.hasAbsorb mPerm &&
    !(gMDownHit.findObject? mPerm.id).any (·.isOnBattlefield) &&
    gMUp.hasAbsorb (gMUp.object! mPerm.id) &&
    (gMUpHit.object! mPerm.id).isOnBattlefield &&
    (gMUpHit.object! mPerm.id).status.damage == 0 &&
    !abBfHas gDfcFrontHit "Mild Squire Ab Test" &&
    (gDfcBackHit.object! dfcId).isOnBattlefield &&
    (gDfcBackHit.object! dfcId).status.damage == 0 &&
    !gPhOut.hasAbsorb (gPhOut.object! phSlivId) &&
    gPhIn.hasAbsorb (gPhIn.object! phSlivId)
  -- (iv) 3-player FFA multiplayer (incl. CR 800.4a departure):
  -- P0's Lymph Sliver grants Absorb 1 to P1's and P2's Slivers too; when P0 leaves, they immediately lose Absorb 1!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p0_3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents p0_3
  let opp3A := opps3[0]!.id
  let opp3B := opps3[1]!.id
  let g3p1 := addPermanent (addPermanent (addPermanent g3p0 abLymphSliver p0_3 p0_3) abVanillaSliver opp3A opp3A) abVanillaSliver opp3B opp3B
  let sAId := (g3p1.permanentsOf opp3A)[0]!.id
  let sBId := (g3p1.permanentsOf opp3B)[0]!.id
  let g3pHitA := abCastTargetPerm g3p1 p0_3 abShock2 sAId -- 2 - 1 = 1 marked!
  let g3pDep := mustApply g3p1 p0_3 .concede
  let ffaOk :=
    g3p1.hasAbsorb (g3p1.object! sAId) &&
    g3p1.hasAbsorb (g3p1.object! sBId) &&
    (g3pHitA.object! sAId).isOnBattlefield &&
    (g3pHitA.object! sAId).status.damage == 1 &&
    !g3pDep.hasAbsorb (g3pDep.object! sAId) &&
    !g3pDep.hasAbsorb (g3pDep.object! sBId)
  -- (v) Two-Headed Giant (CR 810.5 / 810.7):
  -- Joint blocking with teammate's Absorb 1 creature + per-head CR 616.1 chooser isolation & full
  -- combat-step pause/resume under Furnace: 2/2 attacker vs 3/3 Absorb 1 under Furnace x2 ->
  -- opp2B chooses Absorb first ((2-1)*2 = 2, survives!) OR Furnace first ((2*2)-1 = 3, dies!).
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let opps2h := g2h0.livingOpponents p0
  let opp2A := opps2h[0]!.id
  let opp2B := opps2h[1]!.id
  let g2h1 := addPermanent (addPermanent (addPermanent g2h0 abVanillaBear p0 p0) abAbsorb1 opp2B opp2B) abFurnace p0 p0
  let thgAtt := (namedPermanent g2h1 "Vanilla Bear Ab Test").id
  let thgBlk := (namedPermanent g2h1 "Absorb Guard Test").id
  -- Attack opp2A; opp2B's creature legally blocks in 2HG, and CR 616.1 chooser is opp2B (controller of Absorb Guard, NOT opp2A)!
  let g2hA := skipToPending g2h1 .declareAttackers 40
  let g2hB := mustApply g2hA p0 (.declareAttackers #[thgAtt] (defender := some opp2A))
  let g2hC := skipToPending (Idle.settle g2hB 20) .declareBlockers 40
  let g2hD := mustApply g2hC g2hC.currentBlockersPlayer (.declareBlockers #[(thgBlk, thgAtt)])
  let g2hChoice :=
    let rec go2 (g : Game) : Nat → Game
      | 0 => g
      | n + 1 =>
        if g.over || g.step == .postcombatMain then g
        else match g.pending with
          | .chooseReplacement .. => g
          | .none => go2 (mustApply g g.priority .pass) n
          | _ => go2 (applyIdle g) n
    go2 g2hD 40
  let g2hAbsFirst :=
    skipTo (abPickRepl (fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false) g2hChoice)
      .postcombatMain 80
  let g2hMulFirst :=
    skipTo (abPickRepl (fun r => r.kind == .multiplyDamage) g2hChoice)
      .postcombatMain 80
  let twoHgOk : Bool :=
    (match g2hChoice.pending with
     | .chooseReplacement chooser cs =>
       chooser == opp2B &&
       cs.any (fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false) &&
       cs.any (fun r => r.kind == .multiplyDamage)
     | _ => false) &&
    (g2hAbsFirst.object! thgBlk).isOnBattlefield &&
    (g2hAbsFirst.object! thgBlk).status.damage == 2 &&
    !abBfHas g2hMulFirst "Absorb Guard Test"
  -- (vi) Deterministic `Game.replayEvents` replay across Lymph Sliver, combat, noncombat, and CR 616.1 choice!
  let gRp0 := addPermanent (addPermanent (addPermanent abMain abLymphSliver ⟨0⟩ ⟨0⟩) abVanillaSliver ⟨0⟩ ⟨0⟩) abFurnace ⟨1⟩ ⟨1⟩
  let rpSlivId := (namedPermanent gRp0 "Metallic Sliver Ab Test").id
  let gRpPrompt := abCastTargetPermToPrompt gRp0 ⟨1⟩ abPing1 rpSlivId
  let gRpEnd := abSettleReplOrder
    #[fun r => match r.kind with | .absorbPreventDamage 0 1 => true | _ => false] gRpPrompt
  let replayed := gRp0.replayEvents (gRpEnd.events.extract gRp0.events.size gRpEnd.events.size)
  let replayOk :=
    (replayed.object! rpSlivId).status.damage == 0 &&
    replayed.hasAbsorb (replayed.object! rpSlivId) &&
    replayed.events.size == gRpEnd.events.size
  copyTextOk && layer6Ok && morphDfcPhaseOk && ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests.Absorb
end

/-! ## Consolidated from `JumpStart.lean` -/

section
/-!
# Jump-Start (CR 702.133)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of **CR 702.133** (sole subrule **CR 702.133a**) and its
cross-CR interactions:
- Parser, AST (`MechanicKeyword.jumpStart`, `Keyword.jumpStart`,
  `KeywordAbility.hasJumpStart`, `CardDef.hasJumpStart`, `CastContextPred.jumpStartPaid`,
  `KeywordAbility.expand`, `KeywordAbility.matchesTag`), CR 612.2 `HasTextChange`
  immunity, CR 122.1b absence of jump-start counters, negative parse guards, and
  canonical `renderFullOracle` structural `BEq CardDef` round-trips across all 13
  official Gatherer paper Jump-start fixtures (*Beacon Bolt*, *Chemister's Insight*,
  *Dihada's Ploy*, *Direct Current*, *Filigree Racer*, *Gravitic Punch*,
  *Maximize Altitude*, *Maximize Velocity*, *Niv-Mizzet, Supreme*, *Quasiduplicate*,
  *Radical Idea*, *Risk Factor*, *Sonic Assault*), plus reminder-text, duplicate,
  `"with"`/`"without jump-start"`, `loseKeywords`, `cantHaveKeywords`, `Max speed —`,
  and `"If this spell was cast using its jump-start ability"` Oracle forms
- CR 702.133a core lifecycle & Gatherer rulings:
  - Cast from hand (no discard, resolves to graveyard) → immediate graveyard Jump-start
    cast on the same turn before an opponent acts (pays mana + discards a card as an
    additional cost, exiles on resolution)
  - Empty hand rejection (`canCast` / `mayPlayFromGraveyard` false, `castSpell` error)
  - Timing invariance: Sorceries restricted to main phase + empty stack (unless granted
    Flash); Instants castable on opponent's turn and in response on a non-empty stack
  - Leave-stack exile replacement on EVERY non-exile stack exit: resolution, countering
    (*Counterspell*), fizzling (CR 608.2b), bounce from stack (*Unsubstantiate*), tuck
    to library (*Memory Lapse*), already moving to exile (*Dissipate*), and CR 707.10
    stack copy (*Twincast* copy ceases to exist while original exiles), contrasted with
    hand-cast spells not being exiled
- Iconic Gatherer card behaviors & rulings:
  - *Beacon Bolt* (doesn't count itself on the stack; counts discarded instant/sorcery +
    exiled/graveyard instants/sorceries; ignores creatures/lands)
  - *Dihada's Ploy* (counts Jump-start discard + resolution discard + earlier turn discards)
  - *Sonic Assault* (tapped target still deals 2 damage; illegal target fizzles & exiles)
  - *Risk Factor* (opponent takes 4 vs. declines so you draw 3, both exiling on Jump-start)
  - *Gravitic Punch*, *Quasiduplicate*, *Maximize Altitude*, *Maximize Velocity*,
    *Chemister's Insight*, *Direct Current*, *Radical Idea*, and
    `"If this spell was cast using its jump-start ability"` conditional bonus
  - *Niv-Mizzet, Supreme* (exactly two colors in your graveyard: excludes 0/1/3 colors,
    Devoid, creatures, and opponent graveyard; includes 2-color split card *Fire // Ice*
    casting either half; still exiles if *Niv-Mizzet* leaves battlefield mid-stack)
  - *Filigree Racer* (ETB `{E}{E}{E}{E}`, Crew 1, attack trigger pays `{E}{E}`, reflexive
    trigger grants Jump-start until EOT to target instant/sorcery in your graveyard,
    exiles on leaving stack, and expires cleanly at cleanup CR 514.2 if unused)
- CR 702.133a `"if the resulting spell is an instant or sorcery spell"` gate:
  - Non-instant/non-sorcery cards (creature, artifact, enchantment, land) rejected even
    when granted Jump-start
  - Adventurer cards (CR 716: creature blocked, Instant Adventure allowed, resolves to
    Adventure exile CR 716.3d, countered/fizzled exiles normally)
  - Omen cards (CR 721: creature blocked, Sorcery Omen allowed, Jump-start replaces
    library shuffle with exile)
  - Modal DFCs (CR 712: creature front blocked, instant/sorcery back face allowed & exiled)
- CR 118.9d alternative costs, additional costs, simultaneous double-discard, taxes, `{X}`,
  Madness, *Rest in Peace*, & CR 734.1 reversal:
  - Alternative costs (*Fist of Suns*, *Overload*, *Spectacle*, CR 118.6a Suspend card)
    compose with Jump-start while still requiring the discard and exiling
  - Simultaneous mandatory discard (*Tormenting Voice* + Jump-start) requires 2 cards in
    hand and discards both; alternative additional cost (`"pay {2} or discard a card"`)
    preserves Jump-start discard on the `{2}` branch and requires 2 cards on the discard branch
  - Kicker, Thalia tax & Goblin Electromancer reduction, `{X}` spells, discard triggers,
    Madness CR 702.35a on discarded card, *Rest in Peace* on discarded card, and CR 734.1
    illegal-cast reversal
- Multiple graveyard cast permissions (`GyCastOption` choice with *Yawgmoth's Will* and
  Flashback), locks (Split Second, *Silence*, *Drannith Magistrate*, forbidden spell name),
  Layers 3 & 6 (`cantHaveKeywords`, graveyard ability removal, `Max speed —` CR 702.178b,
  CR 612.2 text-change immunity), 3-player FFA (opponent graveyard isolation & CR 800.4a
  departure), Two-Headed Giant per-head graveyard/hand isolation (CR 810.5), and
  `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests.JumpStart
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def jsMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def jsEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def jsRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def jsIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def jsPassTo (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.priority == p || g.over then g
      else go (mustApply g g.priority .pass) n
  go g 8

private def jsInHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def jsInGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def jsInExile (g : Game) (name : String) : Bool :=
  (g.zoneObjects .exile).any (·.name == name)

private def jsInLibrary (g : Game) (p : PlayerId) (name : String) : Bool :=
  ((g.findPlayer? p).map (·.library) |>.getD #[]).any fun id =>
    (g.findObject? id).any (·.name == name)

private def jsWithSpeed (g : Game) (p : PlayerId) (s : Nat) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with speed := some s } else pl }

private def jsAdvanceToMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "jsAdvanceToMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.activePlayer != p || g.step != .precombatMain
        let g' :=
          match g.pending with
          | .none => mustApply g g.priority .pass
          | _ => applyIdle g
        go g' left' n
  go g false 200

/-- True when `g` is waiting for `p` to discard a card to pay a proposal discard cost. -/
private def jsIsDiscardPrompt (g : Game) (p : PlayerId) : Bool :=
  match g.pending with
  | .resolutionChoice q (.payProposalCost _ (.discardCard _)) => q == p
  | _ => false

/-- Discard `discId` to pay a pending `.payProposalCost _ (.discardCard _)` prompt. -/
private def jsPayDiscard (g : Game) (p : PlayerId) (discId : ObjectId) : Game :=
  mustApply g p (.discard discId)

/-- Choose a `.graveyardCastPermission` option matching `pred`. -/
private def jsPickGyOpt (g : Game) (p : PlayerId) (pred : GyCastOption → Bool) : Game :=
  match g.pending with
  | .resolutionChoice _ (.chooseOption (.graveyardCastPermission opts)) =>
    match opts.findIdx? pred with
    | some idx => mustApply g p (.chooseMode idx)
    | none => panic! "jsPickGyOpt: no matching GyCastOption"
  | _ => panic! "jsPickGyOpt: expected .resolutionChoice (.chooseOption (.graveyardCastPermission ..))"

-- ============================================================================
-- Section 1: All 13 Official Gatherer Paper Jump-Start Fixtures
-- ============================================================================

private def jsBeaconBolt : CardDef :=
  fromOracle [
    "Beacon Bolt",
    "{1}{U}{R}",
    "Sorcery",
    "Beacon Bolt deals damage to target creature equal to the total number of instant and sorcery cards you own in exile and in your graveyard.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsChemistersInsight : CardDef :=
  fromOracle [
    "Chemister's Insight",
    "{3}{U}",
    "Instant",
    "Draw two cards.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsDihadasPloy : CardDef :=
  fromOracle [
    "Dihada's Ploy",
    "{1}{U}{B}",
    "Instant",
    "Draw two cards, then discard a card. You gain life equal to the number of cards you've discarded this turn.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsDirectCurrent : CardDef :=
  fromOracle [
    "Direct Current",
    "{1}{R}{R}",
    "Sorcery",
    "Direct Current deals 2 damage to any target.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsFiligreeRacer : CardDef :=
  fromOracle [
    "Filigree Racer",
    "{3}{R}",
    "Artifact — Vehicle",
    "5/5",
    "When this Vehicle enters, you get {E}{E}{E}{E} (four energy counters).",
    "Whenever this Vehicle attacks, you may pay {E}{E}. When you do, target instant or sorcery card in your graveyard gains jump-start until end of turn. (You may cast that card from your graveyard by discarding a card in addition to paying its other costs. Then exile it.)",
    "Crew 1"
  ]

private def jsGraviticPunch : CardDef :=
  fromOracle [
    "Gravitic Punch",
    "{3}{R}",
    "Sorcery",
    "Target creature you control deals damage equal to its power to target player.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsMaximizeAltitude : CardDef :=
  fromOracle [
    "Maximize Altitude",
    "{U}",
    "Sorcery",
    "Target creature gets +1/+1 and gains flying until end of turn.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsMaximizeVelocity : CardDef :=
  fromOracle [
    "Maximize Velocity",
    "{R}",
    "Sorcery",
    "Target creature gets +1/+1 and gains haste until end of turn.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsNivMizzetSupreme : CardDef :=
  fromOracle [
    "Niv-Mizzet, Supreme",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Dragon Avatar",
    "5/5",
    "Flying, hexproof from monocolored",
    "Each instant and sorcery card in your graveyard that's exactly two colors has jump-start. (You may cast that card from your graveyard by discarding a card in addition to paying its other costs. Then exile it.)"
  ]

private def jsQuasiduplicate : CardDef :=
  fromOracle [
    "Quasiduplicate",
    "{1}{U}{U}",
    "Sorcery",
    "Create a token that's a copy of target creature you control.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsRadicalIdea : CardDef :=
  fromOracle [
    "Radical Idea",
    "{1}{U}",
    "Instant",
    "Draw a card.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsRiskFactor : CardDef :=
  fromOracle [
    "Risk Factor",
    "{2}{R}",
    "Instant",
    "Target opponent may have Risk Factor deal 4 damage to them. If that player doesn't, you draw three cards.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

private def jsSonicAssault : CardDef :=
  fromOracle [
    "Sonic Assault",
    "{1}{U}{R}",
    "Instant",
    "Tap target creature. Sonic Assault deals 2 damage to that creature's controller.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

-- Supporting test fixtures
private def jsBear : CardDef :=
  fromOracle ["Grizzly Bears", "{1}{G}", "Creature — Bear", "2/2"]

private def jsBigBear : CardDef :=
  fromOracle ["Hill Giant", "{3}{R}", "Creature — Giant", "3/3"]

private def jsFodder : CardDef :=
  fromOracle ["Forest Fodder", "{G}", "Creature — Elf", "1/1"]

private def jsCounterspell : CardDef :=
  fromOracle ["Counterspell", "{U}{U}", "Instant", "Counter target spell."]

private def jsUnsubstantiate : CardDef :=
  fromOracle ["Unsubstantiate", "{1}{U}", "Instant", "Return target spell or creature to its owner's hand."]

private def jsMemoryLapse : CardDef :=
  fromOracle ["Aether Tuck", "{1}{U}", "Instant", "The owner of target spell or creature puts it on their choice of the top or bottom of their library."]

private def jsDissipate : CardDef :=
  fromOracle ["Dissipate", "{1}{U}{U}", "Instant", "Counter target spell. If that spell is countered this way, exile it instead of putting it into its owner's graveyard."]

private def jsTwincast : CardDef :=
  fromOracle ["Twincast", "{U}{U}", "Instant", "Copy target instant or sorcery spell. You may choose new targets for the copy."]

private def jsMurder : CardDef :=
  fromOracle ["Murder", "{1}{B}{B}", "Instant", "Destroy target creature."]

private def jsLightningBolt : CardDef :=
  fromOracle ["Lightning Bolt", "{R}", "Instant", "Lightning Bolt deals 3 damage to any target."]

private def jsDivination : CardDef :=
  fromOracle ["Divination", "{2}{U}", "Sorcery", "Draw two cards."]

private def jsJumpStartWatcher : CardDef :=
  fromOracle [
    "Jump-Start Watcher", "{1}{U}", "Instant",
    "Draw a card. If this spell was cast using its jump-start ability, draw two cards.",
    "Jump-start"
  ]

private def jsTwoColorInstant : CardDef :=
  fromOracle ["Izzet Spark", "{U}{R}", "Instant", "Izzet Spark deals 2 damage to any target."]

private def jsTwoColorSorcery : CardDef :=
  fromOracle ["Boros Blast", "{R}{W}", "Sorcery", "Boros Blast deals 3 damage to any target."]

private def jsZeroColorInstant : CardDef :=
  fromOracle ["Colorless Ping", "{2}", "Instant", "Colorless Ping deals 1 damage to any target."]

private def jsDevoidTwoPipInstant : CardDef :=
  fromOracle ["Devoid Spark", "{U}{R}", "Instant", "Devoid", "Devoid Spark deals 2 damage to any target."]

private def jsThreeColorInstant : CardDef :=
  fromOracle ["Jeskai Spark", "{U}{R}{W}", "Instant", "Jeskai Spark deals 2 damage to any target."]

private def jsTwoColorCreature : CardDef :=
  fromOracle ["Izzet Goblin", "{U}{R}", "Creature — Goblin", "2/2"]

private def jsFireIce : CardDef :=
  fromOracle [
    "Fire", "{1}{R}", "Instant",
    "Fire deals 2 damage divided as you choose among one or two targets.",
    "//SPLIT//",
    "Ice", "{1}{U}", "Instant",
    "Tap target permanent.",
    "Draw a card."
  ]

-- ============================================================================
-- Section 2: Parser, AST, Expansion, TextChange & Round-Trip Checks
-- ============================================================================

#guard MechanicKeyword.jumpStart.oracleName == "jump-start"
#guard MechanicKeyword.ofName? "jump-start" == some .jumpStart
#guard SimpleKeyword.ofName? "Jump-start" == some (.mechanic .jumpStart)
#guard KeywordAbility.ofSimpleName? "Jump-start" == some Keyword.jumpStart
#guard Keyword.jumpStart.isCumulative == false
#guard KeywordAbility.merge #[Keyword.jumpStart] #[Keyword.jumpStart] == #[Keyword.jumpStart]
#guard HasTextChange.applyTextChanges #[.replaceColorWord .blue .red, .replaceCreatureType .goblin .elf] Keyword.jumpStart == Keyword.jumpStart
#guard CounterKind.keywordCounters.all (fun (_, kw) => kw != Keyword.jumpStart)

-- Negative parse guards
#guard jsIsErr (parseOracleCard "Bad One\n{U}\nInstant\nDraw a card.\nJump start")
#guard jsIsErr (parseOracleCard "Bad Two\n{U}\nInstant\nDraw a card.\nJump-start {1}{R}")
#guard jsIsErr (parseOracleCard "Bad Three\n{U}\nInstant\nDraw a card.\nJumpstart")

-- All 13 official Gatherer paper Jump-start fixtures parse cleanly and round-trip structurally
#guard [
  jsBeaconBolt, jsChemistersInsight, jsDihadasPloy, jsDirectCurrent,
  jsFiligreeRacer, jsGraviticPunch, jsMaximizeAltitude, jsMaximizeVelocity,
  jsNivMizzetSupreme, jsQuasiduplicate, jsRadicalIdea, jsRiskFactor, jsSonicAssault
].all jsRoundtripOk

#guard jsBeaconBolt.hasJumpStart
#guard jsChemistersInsight.hasJumpStart
#guard jsDihadasPloy.hasJumpStart
#guard jsDirectCurrent.hasJumpStart
#guard jsGraviticPunch.hasJumpStart
#guard jsMaximizeAltitude.hasJumpStart
#guard jsMaximizeVelocity.hasJumpStart
#guard jsQuasiduplicate.hasJumpStart
#guard jsRadicalIdea.hasJumpStart
#guard jsRiskFactor.hasJumpStart
#guard jsSonicAssault.hasJumpStart
#guard !jsFiligreeRacer.hasJumpStart
#guard !jsNivMizzetSupreme.hasJumpStart

-- Keyword predicates, removals, prohibitions, Max speed, and CastContextPred round-trips
private def jsPredicateCard : CardDef :=
  fromOracle [
    "Jump-Start Checker", "{1}{U}", "Enchantment",
    "Instant and sorcery cards in your graveyard have jump-start.",
    "Instant and sorcery cards in your graveyard can't have jump-start."
  ]
private def jsLoseKwCard : CardDef :=
  fromOracle [
    "Jump-Start Stripper", "{1}{U}", "Enchantment",
    "Instant and sorcery cards in your graveyard lose jump-start."
  ]
private def jsMaxSpeedCard : CardDef :=
  fromOracle [
    "Speedy Insight", "{1}{U}", "Instant",
    "Max speed — Jump-start",
    "Draw a card."
  ]

#guard jsRoundtripOk jsJumpStartWatcher
#guard jsRoundtripOk jsPredicateCard
#guard jsRoundtripOk jsLoseKwCard
#guard jsRoundtripOk jsMaxSpeedCard

-- ============================================================================
-- Section 3: Core CR 702.133a Lifecycle, Empty Hand, Timing & Leave-Stack Exile
-- ============================================================================

-- 3a. Hand cast (no discard, resolves to graveyard) -> immediate graveyard Jump-start
-- cast on the same turn before opponent acts (pays mana + discards, resolves & exiles)
#guard
  let g0 := jsEveryColor (addToHand (addToHand jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let cardId := (handCardNamed g0 ⟨0⟩ "Radical Idea").id
  let handBefore := (g0.handObjects ⟨0⟩).size
  -- Cast from hand: no discard prompt!
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast cardId)) ⟨0⟩ .pay
  let g2 := Idle.settle g1 40
  -- After hand cast: active player still has priority on same turn, Radical Idea is in graveyard!
  let gyObj := namedGraveyardCard g2 ⟨0⟩ "Radical Idea"
  let activeHasPrio := g2.priority == ⟨0⟩ && g2.canCast ⟨0⟩ gyObj
  -- Immediately cast via Jump-start from graveyard, discarding Forest Fodder
  let fodderId := (handCardNamed g2 ⟨0⟩ "Forest Fodder").id
  let g3 := mustApply g2 ⟨0⟩ (.cast gyObj.id)
  let g4 := mustApply g3 ⟨0⟩ .pay
  let promptedDiscard := jsIsDiscardPrompt g4 ⟨0⟩
  let g5 := jsPayDiscard g4 ⟨0⟩ fodderId
  let onStack := g5.stack.size == 1 && g5.castViaJumpStart (g5.object! g5.stack[0]!.objectId)
  let g6 := Idle.settle g5 40
  let replayed := g0.replayEvents (g6.events.extract g0.events.size g6.events.size)
  handBefore == 2 && activeHasPrio && promptedDiscard && onStack &&
    jsInGraveyard g6 ⟨0⟩ "Forest Fodder" &&
    jsInExile g6 "Radical Idea" && !jsInGraveyard g6 ⟨0⟩ "Radical Idea" &&
    (g6.handObjects ⟨0⟩).size == 2 &&
    jsInExile replayed "Radical Idea" && replayed.events.size == g6.events.size

-- 3b. Empty hand rejection & `hasGameStatePriorityAction`: cannot cast Jump-start without a card
-- in hand to discard; `hasGameStatePriorityAction` is false with empty hand and true with hand card + mana
#guard
  let g0 := jsEveryColor (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) ⟨0⟩ 6
  let gyObj := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let gWithCard := addToHand g0 jsFodder ⟨0⟩
  !g0.mayPlayFromGraveyard ⟨0⟩ gyObj &&
    !g0.canCast ⟨0⟩ gyObj &&
    !g0.canCastWithJumpStart ⟨0⟩ gyObj jsRadicalIdea &&
    !g0.hasGameStatePriorityAction ⟨0⟩ &&
    gWithCard.hasGameStatePriorityAction ⟨0⟩ &&
    jsIsErr (g0.castSpell ⟨0⟩ gyObj.id)

-- 3c. Timing invariance: Sorcery (*Direct Current*) blocked on opponent's turn & non-empty stack;
-- Instant (*Radical Idea*) legal on opponent's turn & in response on non-empty stack
#guard
  let g0 := jsEveryColor (addToHand (addToGraveyard (addToGraveyard jsMain jsDirectCurrent ⟨0⟩) jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 10
  let dcGy := namedGraveyardCard g0 ⟨0⟩ "Direct Current"
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let canDcMainEmpty := g0.canCast ⟨0⟩ dcGy
  -- Put a spell on the stack so stack is non-empty
  let g1 := addToHand g0 jsLightningBolt ⟨0⟩
  let boltId := (handCardNamed g1 ⟨0⟩ "Lightning Bolt").id
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast boltId)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let canDcNonEmpty := g2.canCast ⟨0⟩ dcGy
  let canRiNonEmpty := g2.canCast ⟨0⟩ riGy
  -- Advance to opponent's main phase and pass priority to P0
  let gOpp := jsPassTo (jsAdvanceToMainOf g0 ⟨1⟩) ⟨0⟩
  let dcOpp := namedGraveyardCard gOpp ⟨0⟩ "Direct Current"
  let riOpp := namedGraveyardCard gOpp ⟨0⟩ "Radical Idea"
  canDcMainEmpty && !canDcNonEmpty && canRiNonEmpty &&
    !gOpp.canCast ⟨0⟩ dcOpp && gOpp.canCast ⟨0⟩ riOpp

-- 3d. Sorcery with granted Flash CAN be jump-started on opponent's turn
#guard
  let flashGrantor := fromOracle [
    "Quicken Leyline", "{2}{U}", "Enchantment",
    "You may cast sorcery spells as though they had flash."
  ]
  let g0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsDirectCurrent ⟨0⟩) jsFodder ⟨0⟩) flashGrantor ⟨0⟩ ⟨0⟩) ⟨0⟩ 10
  let gOpp := jsPassTo (jsAdvanceToMainOf g0 ⟨1⟩) ⟨0⟩
  let dcOpp := namedGraveyardCard gOpp ⟨0⟩ "Direct Current"
  gOpp.canCast ⟨0⟩ dcOpp

-- 3e. Leave-stack exile on Counterspell (countered -> exiled, NOT graveyard)
#guard
  let g0 := jsEveryColor (jsEveryColor (addToHand (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) jsCounterspell ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 ⟨0⟩ (.cast riGy.id)) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let spellId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let csId := (handCardNamed g2 ⟨1⟩ "Counterspell").id
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast csId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  jsInExile g3 "Radical Idea" && !jsInGraveyard g3 ⟨0⟩ "Radical Idea"

-- 3f. Leave-stack exile on Fizzle (all targets illegal CR 608.2b -> exiled, NOT graveyard)
#guard
  let g0 := jsEveryColor (jsEveryColor (addPermanent (addToHand (addToHand (addToGraveyard jsMain jsSonicAssault ⟨0⟩) jsFodder ⟨0⟩) jsMurder ⟨1⟩) jsBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let saGy := namedGraveyardCard g0 ⟨0⟩ "Sonic Assault"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast saGy.id)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let murderId := (handCardNamed g2 ⟨1⟩ "Murder").id
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast murderId)) ⟨1⟩ (.target (.permanent bearId))) ⟨1⟩ .pay) 40
  (g3.player ⟨1⟩).life == 20 &&
    jsInExile g3 "Sonic Assault" && !jsInGraveyard g3 ⟨0⟩ "Sonic Assault"

-- 3g. Leave-stack exile on Bounce from stack (*Unsubstantiate* -> exiled, NOT returned to hand!)
-- and *Remand* counter-to-hand replacement (CR 614.6 / 616.1 -> ALWAYS exiled, NOT returned to hand!)
#guard
  let remand := fromOracle [
    "Remand", "{1}{U}", "Instant",
    "Counter target spell. If that spell is countered this way, put it into its owner's hand instead of into that player's graveyard.",
    "Draw a card."
  ]
  let g0 := jsEveryColor (jsEveryColor (addToHand (addToHand (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) jsUnsubstantiate ⟨1⟩) remand ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 ⟨0⟩ (.cast riGy.id)) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let spellId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let unsubId := (handCardNamed g2 ⟨1⟩ "Unsubstantiate").id
  let gUnsub := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast unsubId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  let remId := (handCardNamed g2 ⟨1⟩ "Remand").id
  let gRem := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast remId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  jsInExile gUnsub "Radical Idea" && !jsInHand gUnsub ⟨0⟩ "Radical Idea" && !jsInGraveyard gUnsub ⟨0⟩ "Radical Idea" &&
    jsInExile gRem "Radical Idea" && !jsInHand gRem ⟨0⟩ "Radical Idea" && !jsInGraveyard gRem ⟨0⟩ "Radical Idea"

-- 3h. Leave-stack exile on Tuck to library (*Memory Lapse* -> exiled, NOT library!)
#guard
  let g0 := jsEveryColor (jsEveryColor (addToHand (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) jsMemoryLapse ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 ⟨0⟩ (.cast riGy.id)) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let spellId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let mlId := (handCardNamed g2 ⟨1⟩ "Aether Tuck").id
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast mlId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  jsInExile g3 "Radical Idea" && !jsInLibrary g3 ⟨0⟩ "Radical Idea" && !jsInGraveyard g3 ⟨0⟩ "Radical Idea"

-- 3i. Already moving to exile (*Dissipate*) exiles cleanly with no spurious replacement prompt
#guard
  let g0 := jsEveryColor (jsEveryColor (addToHand (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) jsDissipate ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 ⟨0⟩ (.cast riGy.id)) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let spellId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let disId := (handCardNamed g2 ⟨1⟩ "Dissipate").id
  let g3 := mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast disId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay
  let g4 := mustApply (mustApply g3 ⟨1⟩ .pass) ⟨0⟩ .pass
  g4.pending == .none && jsInExile g4 "Radical Idea"

-- 3j. CR 707.10 stack copy (*Twincast*): copy was NOT cast using Jump-start (ceases to exist;
-- `jumpStartPaid` is false on copy, true on original); original IS exiled
#guard
  let g0 := jsEveryColor (addToHand (addToHand (addToGraveyard jsMain jsJumpStartWatcher ⟨0⟩) jsFodder ⟨0⟩) jsTwincast ⟨0⟩) ⟨0⟩ 10
  let wGy := namedGraveyardCard g0 ⟨0⟩ "Jump-Start Watcher"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 ⟨0⟩ (.cast wGy.id)) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let origSpellId := g1.stack[0]!.objectId
  let tcId := (handCardNamed g1 ⟨0⟩ "Twincast").id
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast tcId)) ⟨0⟩ (.target (.card origSpellId))) ⟨0⟩ .pay
  let g3 := mustApply (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ .pass
  let copyObj := g3.object! g3.stack.back!.objectId
  let copyNotJs := copyObj.isCopy && !g3.castViaJumpStart copyObj
  let origIsJs := g3.castViaJumpStart (g3.object! origSpellId)
  let g4 := Idle.settle g3 40
  let exileCount := ((g4.zoneObjects .exile).filter (·.name == "Jump-Start Watcher")).size
  copyNotJs && origIsJs && (g4.handObjects ⟨0⟩).size == 4 && exileCount == 1

-- 3k. Hand-cast spell with printed Jump-start bounced by *Unsubstantiate* returns to hand (NOT exiled!)
#guard
  let g0 := jsEveryColor (jsEveryColor (addToHand (addToHand jsMain jsRadicalIdea ⟨0⟩) jsUnsubstantiate ⟨1⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let riId := (handCardNamed g0 ⟨0⟩ "Radical Idea").id
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast riId)) ⟨0⟩ .pay
  let spellId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let unsubId := (handCardNamed g2 ⟨1⟩ "Unsubstantiate").id
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast unsubId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  jsInHand g3 ⟨0⟩ "Radical Idea" && !jsInExile g3 "Radical Idea"

-- ============================================================================
-- Section 4: Iconic Gatherer Card Behaviors & Rulings
-- ============================================================================

-- 4a. *Beacon Bolt*: doesn't count itself on the stack; counts discarded instant + existing
-- graveyard sorcery + exiled instant; ignores creature in graveyard and creature in exile (total = 3)
#guard
  let g0 := addPermanent (addToHand (addToGraveyard (addToGraveyard (addToGraveyard jsMain jsBeaconBolt ⟨0⟩) jsDivination ⟨0⟩) jsBear ⟨0⟩) jsLightningBolt ⟨0⟩) jsBigBear ⟨1⟩ ⟨1⟩
  let g0 := insertObject (insertObject g0 jsRadicalIdea ⟨0⟩ .exile) jsFodder ⟨0⟩ .exile
  let g0 := jsEveryColor g0 ⟨0⟩ 6
  let bbGy := namedGraveyardCard g0 ⟨0⟩ "Beacon Bolt"
  let boltId := (handCardNamed g0 ⟨0⟩ "Lightning Bolt").id
  let giantId := (namedPermanent g0 "Hill Giant").id
  let g1 := jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bbGy.id)) ⟨0⟩ (.target (.permanent giantId))) ⟨0⟩ .pay) ⟨0⟩ boltId
  let g2 := Idle.settle g1 40
  !onBattlefield g2 "Hill Giant" && jsInExile g2 "Beacon Bolt" && jsInGraveyard g2 ⟨0⟩ "Lightning Bolt"

-- 4b. *Dihada's Ploy* Gatherer ruling: counts Jump-start discard (1) + resolution discard (1) = 2 life gained!
#guard
  let g0 := jsEveryColor (addToHand (addToGraveyard jsMain jsDihadasPloy ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let dpGy := namedGraveyardCard g0 ⟨0⟩ "Dihada's Ploy"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 ⟨0⟩ (.cast dpGy.id)) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let disc2 := (g2.handObjects ⟨0⟩)[0]!.id
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.discard disc2)) 40
  (g3.player ⟨0⟩).life == 22 && jsInExile g3 "Dihada's Ploy"

-- 4c. *Sonic Assault* Gatherer ruling: can target an already-tapped creature and still deals 2 damage
#guard
  let g0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsSonicAssault ⟨0⟩) jsFodder ⟨0⟩) jsBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g0 := g0.becomeTapped (g0.object! bearId)
  let saGy := namedGraveyardCard g0 ⟨0⟩ "Sonic Assault"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast saGy.id)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) ⟨0⟩ fodderId) 40
  (g1.player ⟨1⟩).life == 18 && jsInExile g1 "Sonic Assault"

-- 4d. *Risk Factor*: opponent chooses take 4 damage vs. decline (caster draws 3), both exiling on Jump-start
#guard
  let g0 := jsEveryColor (addToHand (addToGraveyard jsMain jsRiskFactor ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let rfGy := namedGraveyardCard g0 ⟨0⟩ "Risk Factor"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rfGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let gTake := Idle.settle (mustApply g2 ⟨1⟩ .accept) 40
  let gDecline := Idle.settle (mustApply g2 ⟨1⟩ .decline) 40
  (gTake.player ⟨1⟩).life == 16 && (gTake.handObjects ⟨0⟩).size == 0 && jsInExile gTake "Risk Factor" &&
    (gDecline.player ⟨1⟩).life == 20 && (gDecline.handObjects ⟨0⟩).size == 3 && jsInExile gDecline "Risk Factor"

-- 4e. *Gravitic Punch*, *Maximize Altitude*, *Maximize Velocity*, *Quasiduplicate*, *Chemister's Insight*, *Direct Current*
#guard
  let gGp0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsGraviticPunch ⟨0⟩) jsFodder ⟨0⟩) jsBigBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let giantId := (namedPermanent gGp0 "Hill Giant").id
  let gpGy := namedGraveyardCard gGp0 ⟨0⟩ "Gravitic Punch"
  let gpFod := (handCardNamed gGp0 ⟨0⟩ "Forest Fodder").id
  let gGp1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply (mustApply gGp0 ⟨0⟩ (.cast gpGy.id)) ⟨0⟩ (.target (.permanent giantId))) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ gpFod) 40
  let gMa0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsMaximizeAltitude ⟨0⟩) jsFodder ⟨0⟩) jsBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bearMa := (namedPermanent gMa0 "Grizzly Bears").id
  let maGy := namedGraveyardCard gMa0 ⟨0⟩ "Maximize Altitude"
  let maFod := (handCardNamed gMa0 ⟨0⟩ "Forest Fodder").id
  let gMa1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply gMa0 ⟨0⟩ (.cast maGy.id)) ⟨0⟩ (.target (.permanent bearMa))) ⟨0⟩ .pay) ⟨0⟩ maFod) 40
  let gMv0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsMaximizeVelocity ⟨0⟩) jsFodder ⟨0⟩) jsBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bearMv := (namedPermanent gMv0 "Grizzly Bears").id
  let mvGy := namedGraveyardCard gMv0 ⟨0⟩ "Maximize Velocity"
  let mvFod := (handCardNamed gMv0 ⟨0⟩ "Forest Fodder").id
  let gMv1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply gMv0 ⟨0⟩ (.cast mvGy.id)) ⟨0⟩ (.target (.permanent bearMv))) ⟨0⟩ .pay) ⟨0⟩ mvFod) 40
  let gQd0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsQuasiduplicate ⟨0⟩) jsFodder ⟨0⟩) jsBear ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let bearQd := (namedPermanent gQd0 "Grizzly Bears").id
  let qdGy := namedGraveyardCard gQd0 ⟨0⟩ "Quasiduplicate"
  let qdFod := (handCardNamed gQd0 ⟨0⟩ "Forest Fodder").id
  let gQd1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply gQd0 ⟨0⟩ (.cast qdGy.id)) ⟨0⟩ (.target (.permanent bearQd))) ⟨0⟩ .pay) ⟨0⟩ qdFod) 40
  let gCi0 := jsEveryColor (addToHand (addToGraveyard jsMain jsChemistersInsight ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let ciGy := namedGraveyardCard gCi0 ⟨0⟩ "Chemister's Insight"
  let ciFod := (handCardNamed gCi0 ⟨0⟩ "Forest Fodder").id
  let gCi1 := Idle.settle (jsPayDiscard (mustApply (mustApply gCi0 ⟨0⟩ (.cast ciGy.id)) ⟨0⟩ .pay) ⟨0⟩ ciFod) 40
  let gDc0 := jsEveryColor (addToHand (addToGraveyard jsMain jsDirectCurrent ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let dcGy := namedGraveyardCard gDc0 ⟨0⟩ "Direct Current"
  let dcFod := (handCardNamed gDc0 ⟨0⟩ "Forest Fodder").id
  let gDc1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply gDc0 ⟨0⟩ (.cast dcGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ dcFod) 40
  (gGp1.player ⟨1⟩).life == 17 && jsInExile gGp1 "Gravitic Punch" &&
    gMa1.power (gMa1.object! bearMa) == 3 && gMa1.hasFlying (gMa1.object! bearMa) && jsInExile gMa1 "Maximize Altitude" &&
    gMv1.power (gMv1.object! bearMv) == 3 && gMv1.hasHaste (gMv1.object! bearMv) && jsInExile gMv1 "Maximize Velocity" &&
    (gQd1.battlefield.filter (·.name == "Grizzly Bears")).size == 2 && jsInExile gQd1 "Quasiduplicate" &&
    (gCi1.handObjects ⟨0⟩).size == 2 && jsInExile gCi1 "Chemister's Insight" &&
    (gDc1.player ⟨1⟩).life == 18 && jsInExile gDc1 "Direct Current"

-- ============================================================================
-- Section 5: *Niv-Mizzet, Supreme* & *Filigree Racer*
-- ============================================================================

-- 5a. *Niv-Mizzet, Supreme*: exactly two colors in YOUR graveyard (includes 2-color instant,
-- 2-color sorcery, and 2-color split card *Fire // Ice* casting either half; excludes 0/1/3 colors,
-- Devoid, 2-color creature, and opponent's graveyard); still exiles if Niv-Mizzet dies mid-stack!
#guard
  let g0 := addPermanent jsMain jsNivMizzetSupreme ⟨0⟩ ⟨0⟩
  let g0 := addToHand (jsEveryColor (jsEveryColor g0 ⟨0⟩ 10) ⟨1⟩ 10) jsFodder ⟨0⟩
  let g0 := addToHand g0 jsMurder ⟨1⟩
  let g0 := addToGraveyard g0 jsTwoColorInstant ⟨0⟩
  let g0 := addToGraveyard g0 jsTwoColorSorcery ⟨0⟩
  let g0 := addToGraveyard g0 jsLightningBolt ⟨0⟩
  let g0 := addToGraveyard g0 jsZeroColorInstant ⟨0⟩
  let g0 := addToGraveyard g0 jsDevoidTwoPipInstant ⟨0⟩
  let g0 := addToGraveyard g0 jsThreeColorInstant ⟨0⟩
  let g0 := addToGraveyard g0 jsTwoColorCreature ⟨0⟩
  let g0 := addToGraveyard g0 jsFireIce ⟨0⟩
  let g0 := addToGraveyard g0 jsTwoColorInstant ⟨1⟩
  let ok2Inst := g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Izzet Spark")
  let ok2Sorc := g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Boros Blast")
  let no1Col := !g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Lightning Bolt")
  let no0Col := !g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Colorless Ping")
  let noDevoid := !g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Devoid Spark")
  let no3Col := !g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Jeskai Spark")
  let noCreat := !g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨0⟩ "Izzet Goblin")
  let noOppGy := !g0.canCast ⟨0⟩ (namedGraveyardCard g0 ⟨1⟩ "Izzet Spark")
  let fiObj := namedGraveyardCard g0 ⟨0⟩ "Fire"
  let okFire := g0.canCast ⟨0⟩ fiObj
  let okIce := g0.canCastSplitRight ⟨0⟩ fiObj
  let nivId := (namedPermanent g0 "Niv-Mizzet, Supreme").id
  let twoColorKill := fromOracle ["Terminate", "{B}{R}", "Instant", "Destroy target creature."]
  let g0 := addToHand g0 twoColorKill ⟨1⟩
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castSplitRight fiObj.id)) ⟨0⟩ (.target (.permanent nivId))) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let murderId := (handCardNamed g2 ⟨1⟩ "Murder").id
  let termId := (handCardNamed g2 ⟨1⟩ "Terminate").id
  let murderBlocked := jsIsErr (g2.apply ⟨1⟩ (.cast murderId))
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast termId)) ⟨1⟩ (.target (.permanent nivId))) ⟨1⟩ .pay) 40
  ok2Inst && ok2Sorc && no1Col && no0Col && noDevoid && no3Col && noCreat && noOppGy &&
    okFire && okIce && murderBlocked && !onBattlefield g3 "Niv-Mizzet, Supreme" &&
    jsInExile g3 "Fire" && !jsInGraveyard g3 ⟨0⟩ "Fire"

-- 5b. *Filigree Racer*: ETB {E}{E}{E}{E}, Crew 1, attack trigger pays {E}{E}, reflexive trigger
-- grants Jump-start until EOT to target instant/sorcery in your graveyard; castable + exiled,
-- and expires cleanly at cleanup (CR 514.2) if unused!
#guard
  let g0 := jsEveryColor (addToHand (addToHand (addToGraveyard (addPermanent jsMain jsBear ⟨0⟩ ⟨0⟩) jsLightningBolt ⟨0⟩) jsFiligreeRacer ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 10
  let frId := (handCardNamed g0 ⟨0⟩ "Filigree Racer").id
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast frId)) ⟨0⟩ .pay) 40
  let got4Energy := (g1.player ⟨0⟩).counterCount .energy == 4
  let g2 := jsEveryColor (jsAdvanceToMainOf g1 ⟨0⟩) ⟨0⟩ 10
  let racerId := (namedPermanent g2 "Filigree Racer").id
  let bearId := (namedPermanent g2 "Grizzly Bears").id
  let boltGy := namedGraveyardCard g2 ⟨0⟩ "Lightning Bolt"
  let beforeGrant := !g2.canCast ⟨0⟩ boltGy
  let g3 := mustApply g2 ⟨0⟩ (.activate racerId 0)
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[bearId])) 40
  let gAtk := skipToPending g4 .declareAttackers 40
  let g5 := mustApply gAtk ⟨0⟩ (.declareAttackers #[racerId] (some ⟨1⟩))
  let g6 := mustApply (mustApply g5 ⟨0⟩ .pass) ⟨1⟩ .pass
  let g7 := mustApply g6 ⟨0⟩ .accept
  let g8 := Idle.settle (mustApply g7 ⟨0⟩ (.target (.card boltGy.id))) 40
  let paid2Energy := (g8.player ⟨0⟩).counterCount .energy == 2
  let boltAfter := namedGraveyardCard g8 ⟨0⟩ "Lightning Bolt"
  let grantedJs := g8.hasJumpStart boltAfter && g8.canCast ⟨0⟩ boltAfter
  let g8Mana := jsEveryColor g8 ⟨0⟩ 6
  let fodderId := (handCardNamed g8Mana ⟨0⟩ "Forest Fodder").id
  let gCast := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply g8Mana ⟨0⟩ (.cast boltAfter.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ fodderId) 40
  let gNext := jsAdvanceToMainOf g8 ⟨1⟩
  let boltNext := namedGraveyardCard gNext ⟨0⟩ "Lightning Bolt"
  got4Energy && beforeGrant && paid2Energy && grantedJs &&
    jsInExile gCast "Lightning Bolt" && !jsInGraveyard gCast ⟨0⟩ "Lightning Bolt" &&
    !gNext.hasJumpStart boltNext

-- ============================================================================
-- Section 6: CR 702.133a Instant/Sorcery Resulting-Spell Gate & Multi-Face Cards
-- ============================================================================

-- 6a. Non-instant/non-sorcery cards (Creature, Artifact, Enchantment, Land) CANNOT be
-- jump-started even when granted Jump-start by a continuous effect
#guard
  let allGyJs := fromOracle [
    "All Jump-Start Granter", "{2}{U}", "Enchantment",
    "Cards in your graveyard have jump-start."
  ]
  let landCard := fromOracle ["Plain Land", "Land", "{T}: Add {W}."]
  let artCard := fromOracle ["Test Relic", "{1}", "Artifact"]
  let enchCard := fromOracle ["Test Aura", "{1}{W}", "Enchantment"]
  let g0 := jsEveryColor (addToHand (addPermanent jsMain allGyJs ⟨0⟩ ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 10
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g0 jsBear ⟨0⟩) artCard ⟨0⟩) enchCard ⟨0⟩) landCard ⟨0⟩
  let bGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let aGy := namedGraveyardCard g0 ⟨0⟩ "Test Relic"
  let eGy := namedGraveyardCard g0 ⟨0⟩ "Test Aura"
  let lGy := namedGraveyardCard g0 ⟨0⟩ "Plain Land"
  g0.hasJumpStart bGy && !g0.canCastWithJumpStart ⟨0⟩ bGy jsBear && !g0.canCast ⟨0⟩ bGy &&
    g0.hasJumpStart aGy && !g0.canCastWithJumpStart ⟨0⟩ aGy artCard && !g0.canCast ⟨0⟩ aGy &&
    g0.hasJumpStart eGy && !g0.canCastWithJumpStart ⟨0⟩ eGy enchCard && !g0.canCast ⟨0⟩ eGy &&
    g0.hasJumpStart lGy && !g0.mayPlayFromGraveyard ⟨0⟩ lGy

-- 6b. Adventurer card (CR 716): creature main face blocked; Instant Adventure face allowed!
-- Resolves onto Adventure exile (CR 716.3d), and exiles on Counterspell!
#guard
  let allGyJs := fromOracle [
    "All Jump-Start Granter", "{2}{U}", "Enchantment",
    "Cards in your graveyard have jump-start."
  ]
  let advCard := fromOracle [
    "Giant Knight", "{3}{R}", "Creature — Giant Knight", "4/3",
    "//ADV//",
    "Stomp Shot", "{1}{R}", "Instant — Adventure",
    "Stomp Shot deals 2 damage to any target."
  ]
  let g0 := jsEveryColor (jsEveryColor (addToHand (addToHand (addToGraveyard (addPermanent jsMain allGyJs ⟨0⟩ ⟨0⟩) advCard ⟨0⟩) jsFodder ⟨0⟩) jsCounterspell ⟨1⟩) ⟨0⟩ 10) ⟨1⟩ 10
  let advGy := namedGraveyardCard g0 ⟨0⟩ "Giant Knight"
  let mainBlocked := !g0.canCast ⟨0⟩ advGy
  let advAllowed := g0.canCastAdventure ⟨0⟩ advGy
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castAdventure advGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ fodderId
  let gRes := Idle.settle g1 40
  let exiledAdv := (gRes.zoneObjects .exile).find? (·.name == "Giant Knight")
  let spellId := g1.stack[0]!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let csId := (handCardNamed g2 ⟨1⟩ "Counterspell").id
  let gCnt := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast csId)) ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  mainBlocked && advAllowed &&
    (gRes.player ⟨1⟩).life == 18 && exiledAdv.isSome &&
    jsInExile gCnt "Giant Knight" && !jsInGraveyard gCnt ⟨0⟩ "Giant Knight"

-- 6c. Omen card (CR 721): creature main face blocked; Sorcery Omen face allowed, and
-- Jump-start replaces Omen's library shuffle on resolution with exile!
#guard
  let allGyJs := fromOracle [
    "All Jump-Start Granter", "{2}{U}", "Enchantment",
    "Cards in your graveyard have jump-start."
  ]
  let omenCard := fromOracle [
    "Omen Dragon", "{4}{R}", "Creature — Dragon", "4/4",
    "//OMEN//",
    "Fiery Omen", "{1}{R}", "Sorcery — Omen",
    "Fiery Omen deals 2 damage to any target."
  ]
  let g0 := jsEveryColor (addToHand (addToGraveyard (addPermanent jsMain allGyJs ⟨0⟩ ⟨0⟩) omenCard ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 10
  let omGy := namedGraveyardCard g0 ⟨0⟩ "Omen Dragon"
  let mainBlocked := !g0.canCast ⟨0⟩ omGy
  let omenAllowed := g0.canCastOmen ⟨0⟩ omGy
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castOmen omGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ fodderId) 40
  mainBlocked && omenAllowed && (g1.player ⟨1⟩).life == 18 &&
    jsInExile g1 "Omen Dragon" && !jsInLibrary g1 ⟨0⟩ "Omen Dragon"

-- 6d. Modal DFC (CR 712): creature front face blocked; instant back face allowed & exiled!
#guard
  let allGyJs := fromOracle [
    "All Jump-Start Granter", "{2}{U}", "Enchantment",
    "Cards in your graveyard have jump-start."
  ]
  let mdfcCard := fromOracle [
    "Front Soldier", "{2}{W}", "Creature — Soldier", "2/2",
    "//",
    "Back Spark", "{R}", "Instant",
    "Back Spark deals 2 damage to any target."
  ]
  let g0 := jsEveryColor (addToHand (addToGraveyard (addPermanent jsMain allGyJs ⟨0⟩ ⟨0⟩) mdfcCard ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 10
  let mdGy := namedGraveyardCard g0 ⟨0⟩ "Front Soldier"
  let frontBlocked := !g0.canCast ⟨0⟩ mdGy
  let backAllowed := g0.canCastBackFace ⟨0⟩ mdGy
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castBackFace mdGy.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ fodderId) 40
  frontBlocked && backAllowed && (g1.player ⟨1⟩).life == 18 &&
    jsInExile g1 "Front Soldier" && !jsInGraveyard g1 ⟨0⟩ "Front Soldier"

-- ============================================================================
-- Section 7: CR 118.9d Alternative Costs, Double Discard, Taxes, {X}, Madness & Reversal
-- ============================================================================

-- 7a. Alternative cost (static alt cost) + Jump-start (CR 118.9d):
-- still requires discarding a card and still exiles the spell when leaving the stack!
#guard
  let fistOfSuns := fromOracle [
    "Fist of Suns Pattern", "{3}", "Artifact",
    "You may pay {W}{U}{B}{R}{G} rather than pay the mana cost for instant and sorcery spells you cast."
  ]
  let bigJs := fromOracle [
    "Huge Insight", "{7}{U}", "Instant",
    "Draw two cards.",
    "Jump-start"
  ]
  -- Give P0 only {W}{U}{B}{R}{G} (5 mana, NOT enough for {7}{U}!) plus 1 card in hand to discard
  let g0 := jsEveryColor (addToHand (addToGraveyard (addPermanent jsMain fistOfSuns ⟨0⟩ ⟨0⟩) bigJs ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 1
  let gyObj := namedGraveyardCard g0 ⟨0⟩ "Huge Insight"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := mustApply g0 ⟨0⟩ (.cast gyObj.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := Idle.settle (jsPayDiscard g3 ⟨0⟩ fodderId) 40
  (g4.handObjects ⟨0⟩).size == 2 && jsInExile g4 "Huge Insight" && jsInGraveyard g4 ⟨0⟩ "Forest Fodder"

-- 7b. Overload + Jump-start (CR 118.9d): cast overloaded from graveyard via Jump-start,
-- still requires discarding a card and still exiles!
#guard
  let overloadJs := fromOracle [
    "Overloaded Destruction", "{1}{B}", "Sorcery",
    "Destroy target creature you don't control.",
    "Overload {3}{B}",
    "Jump-start"
  ]
  let g0 := jsEveryColor (addPermanent (addPermanent (addToHand (addToGraveyard jsMain overloadJs ⟨0⟩) jsFodder ⟨0⟩) jsBear ⟨1⟩ ⟨1⟩) jsBear ⟨1⟩ ⟨1⟩) ⟨0⟩ 8
  let gyObj := namedGraveyardCard g0 ⟨0⟩ "Overloaded Destruction"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := mustApply g0 ⟨0⟩ (.cast gyObj.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := Idle.settle (jsPayDiscard g3 ⟨0⟩ fodderId) 40
  (g4.battlefield.filter (·.name == "Grizzly Bears")).isEmpty && jsInExile g4 "Overloaded Destruction"

-- 7c. Spectacle + Jump-start (CR 118.9d): opponent lost life this turn unlocks Spectacle alt cost
-- alongside Jump-start (still requires discard & exiles)!
#guard
  let specJs := fromOracle [
    "Spectacle Insight", "{4}{U}", "Sorcery",
    "Draw two cards.",
    "Spectacle {1}{U}",
    "Jump-start"
  ]
  let g0 := addToHand (addToGraveyard jsMain specJs ⟨0⟩) jsFodder ⟨0⟩
  let g0 := withMana (g0.loseLife ⟨1⟩ 1) ⟨0⟩ .blue 2
  let gyObj := namedGraveyardCard g0 ⟨0⟩ "Spectacle Insight"
  let fodderId := (handCardNamed g0 ⟨0⟩ "Forest Fodder").id
  let g1 := mustApply g0 ⟨0⟩ (.cast gyObj.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := Idle.settle (jsPayDiscard g3 ⟨0⟩ fodderId) 40
  (g4.handObjects ⟨0⟩).size == 2 && jsInExile g4 "Spectacle Insight"

-- 7d. CR 118.6a no-mana-cost Suspend sorcery with Jump-start: blocked alone, castable via
-- Jump-start + *Fist of Suns* alternative cost (with discard & exile)!
#guard
  let noCostJs := fromOracle [
    "Ancestral Jump", "Sorcery",
    "Suspend 4—{U}",
    "Draw three cards.",
    "Jump-start"
  ]
  let fistOfSuns := fromOracle [
    "Fist of Suns Pattern", "{3}", "Artifact",
    "You may pay {W}{U}{B}{R}{G} rather than pay the mana cost for instant and sorcery spells you cast."
  ]
  let gNoAlt := jsEveryColor (addToHand (addToGraveyard jsMain noCostJs ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 4
  let gyBlocked := namedGraveyardCard gNoAlt ⟨0⟩ "Ancestral Jump"
  let blockedAlone := !gNoAlt.canCast ⟨0⟩ gyBlocked && jsIsErr (gNoAlt.castSpell ⟨0⟩ gyBlocked.id)
  let gWithAlt := addPermanent gNoAlt fistOfSuns ⟨0⟩ ⟨0⟩
  let gyAlt := namedGraveyardCard gWithAlt ⟨0⟩ "Ancestral Jump"
  let fodderId := (handCardNamed gWithAlt ⟨0⟩ "Forest Fodder").id
  let legalWithAlt := gWithAlt.canCast ⟨0⟩ gyAlt
  let g1 := mustApply gWithAlt ⟨0⟩ (.cast gyAlt.id)
  let g2 := mustApply g1 ⟨0⟩ (.announceAlternativeCast true)
  let g3 := mustApply g2 ⟨0⟩ .pay
  let g4 := Idle.settle (jsPayDiscard g3 ⟨0⟩ fodderId) 40
  blockedAlone && legalWithAlt && (g4.handObjects ⟨0⟩).size == 3 && jsInExile g4 "Ancestral Jump"

-- 7e. Simultaneous mandatory discard + Jump-start (*Tormenting Voice* with Jump-start):
-- blocked with 1 card in hand; legal with 2 cards in hand and discards BOTH cards!
#guard
  let tVoice := fromOracle [
    "Tormenting Voice", "{1}{R}", "Sorcery",
    "As an additional cost to cast this spell, discard a card.",
    "Draw two cards.",
    "Jump-start"
  ]
  let gOne := jsEveryColor (addToHand (addToGraveyard jsMain tVoice ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let tvOne := namedGraveyardCard gOne ⟨0⟩ "Tormenting Voice"
  let blockedWithOne := !gOne.canCast ⟨0⟩ tvOne && !gOne.canCastWithJumpStart ⟨0⟩ tvOne tVoice
  let gTwo := addToHand gOne jsBear ⟨0⟩
  let tvTwo := namedGraveyardCard gTwo ⟨0⟩ "Tormenting Voice"
  let fodderId := (handCardNamed gTwo ⟨0⟩ "Forest Fodder").id
  let bearId := (handCardNamed gTwo ⟨0⟩ "Grizzly Bears").id
  let legalWithTwo := gTwo.canCast ⟨0⟩ tvTwo
  let g1 := mustApply (mustApply gTwo ⟨0⟩ (.cast tvTwo.id)) ⟨0⟩ .pay
  let g2 := jsPayDiscard g1 ⟨0⟩ fodderId
  let secondPrompt := jsIsDiscardPrompt g2 ⟨0⟩
  let g3 := Idle.settle (jsPayDiscard g2 ⟨0⟩ bearId) 40
  blockedWithOne && legalWithTwo && secondPrompt &&
    jsInGraveyard g3 ⟨0⟩ "Forest Fodder" && jsInGraveyard g3 ⟨0⟩ "Grizzly Bears" &&
    jsInExile g3 "Tormenting Voice" && (g3.handObjects ⟨0⟩).size == 2

-- 7f. Alternative additional cost ("pay {2} or discard a card") + Jump-start:
-- choosing the {2} branch (`true`) STILL requires the Jump-start discard (works with 1 card in hand!);
-- choosing the discard branch (`false`) is blocked with only 1 card in hand!
#guard
  let altAddJs := fromOracle [
    "Choice Insight", "{1}{U}", "Instant",
    "As an additional cost to cast this spell, pay {2} or discard a card.",
    "Draw two cards.",
    "Jump-start"
  ]
  let gOne := jsEveryColor (addToHand (addToGraveyard jsMain altAddJs ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let cGy := namedGraveyardCard gOne ⟨0⟩ "Choice Insight"
  let fodderId := (handCardNamed gOne ⟨0⟩ "Forest Fodder").id
  let g1 := mustApply gOne ⟨0⟩ (.cast cGy.id)
  let discBranchBlocked := jsIsErr (g1.apply ⟨0⟩ (.chooseAdditionalCost false))
  let g2 := mustApply g1 ⟨0⟩ (.chooseAdditionalCost true)
  let g3 := mustApply g2 ⟨0⟩ .pay
  let stillPromptsJs := jsIsDiscardPrompt g3 ⟨0⟩
  let g4 := Idle.settle (jsPayDiscard g3 ⟨0⟩ fodderId) 40
  discBranchBlocked && stillPromptsJs &&
    jsInGraveyard g4 ⟨0⟩ "Forest Fodder" && jsInExile g4 "Choice Insight" &&
    (g4.handObjects ⟨0⟩).size == 2

-- 7g. Kicker + Jump-start, Thalia tax & Goblin Electromancer reduction, and {X} spell with Jump-start
#guard
  let kickJs := fromOracle [
    "Kicked Idea", "{U}", "Instant",
    "Kicker {1}{U}",
    "Draw a card. If this spell was kicked, draw two cards.",
    "Jump-start"
  ]
  let thalia := fromOracle [
    "Tax Soldier", "{1}{W}", "Legendary Creature — Human Soldier", "2/1",
    "First strike",
    "Noncreature spells your opponents cast cost {1} more to cast."
  ]
  let electro := fromOracle [
    "Goblin Electromancer", "{U}{R}", "Creature — Goblin Wizard", "2/2",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]
  let xJs := fromOracle [
    "Blaze Jump", "{X}{R}", "Sorcery",
    "Blaze Jump deals X damage to any target.",
    "Jump-start"
  ]
  let gK0 := withMana (addPermanent (addPermanent (addToHand (addToGraveyard jsMain kickJs ⟨0⟩) jsFodder ⟨0⟩) thalia ⟨1⟩ ⟨1⟩) electro ⟨0⟩ ⟨0⟩) ⟨0⟩ .blue 3
  let kGy := namedGraveyardCard gK0 ⟨0⟩ "Kicked Idea"
  let kFod := (handCardNamed gK0 ⟨0⟩ "Forest Fodder").id
  let gK1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply gK0 ⟨0⟩ (.cast kGy.id)) ⟨0⟩ (.announceKicker true)) ⟨0⟩ .pay) ⟨0⟩ kFod) 40
  let gX0 := withMana (addToHand (addToGraveyard jsMain xJs ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ .red 4
  let xGy := namedGraveyardCard gX0 ⟨0⟩ "Blaze Jump"
  let xFod := (handCardNamed gX0 ⟨0⟩ "Forest Fodder").id
  let gX1 := Idle.settle (jsPayDiscard (mustApply (mustApply (mustApply (mustApply gX0 ⟨0⟩ (.cast xGy.id)) ⟨0⟩ (.chooseX 3)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) ⟨0⟩ xFod) 40
  (gK1.handObjects ⟨0⟩).size == 3 && jsInExile gK1 "Kicked Idea" &&
    (gX1.player ⟨1⟩).life == 17 && jsInExile gX1 "Blaze Jump"

-- 7h. Discard trigger, Madness (CR 702.35a), and *Rest in Peace* on the card discarded for Jump-start
#guard
  let discWatcher := fromOracle [
    "Discard Watcher", "{1}{B}", "Enchantment",
    "Whenever you discard a card, each opponent loses 1 life."
  ]
  let madnessCard := fromOracle [
    "Fiery Temper", "{1}{R}{R}", "Instant",
    "Fiery Temper deals 3 damage to any target.",
    "Madness {R}"
  ]
  let restInPeace := fromOracle [
    "Rest in Peace", "{1}{W}", "Enchantment",
    "When Rest in Peace enters, exile all graveyards.",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]
  let gM0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) madnessCard ⟨0⟩) discWatcher ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let riGy := namedGraveyardCard gM0 ⟨0⟩ "Radical Idea"
  let ftId := (handCardNamed gM0 ⟨0⟩ "Fiery Temper").id
  let gM1 := jsPayDiscard (mustApply (mustApply gM0 ⟨0⟩ (.cast riGy.id)) ⟨0⟩ .pay) ⟨0⟩ ftId
  let ftExiledForMadness := jsInExile gM1 "Fiery Temper"
  let gM2 := Idle.settle gM1 40
  let watcherFired := (gM2.player ⟨1⟩).life == 19
  let gR0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) restInPeace ⟨1⟩ ⟨1⟩) ⟨0⟩ 6
  let riRip := namedGraveyardCard gR0 ⟨0⟩ "Radical Idea"
  let ripFod := (handCardNamed gR0 ⟨0⟩ "Forest Fodder").id
  let gR1 := Idle.settle (jsPayDiscard (mustApply (mustApply gR0 ⟨0⟩ (.cast riRip.id)) ⟨0⟩ .pay) ⟨0⟩ ripFod) 40
  ftExiledForMadness && watcherFired && jsInExile gM2 "Radical Idea" &&
    jsInExile gR1 "Forest Fodder" && jsInExile gR1 "Radical Idea"

-- 7i. CR 734.1 illegal-cast reversal restores hand and graveyard cleanly when mana is insufficient
#guard
  let g0 := withMana (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ .blue 1
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let g1 := mustApply g0 ⟨0⟩ (.cast riGy.id)
  let gRev := mustApply g1 ⟨0⟩ .pay
  gRev.pending == .none && gRev.proposedSpell.isNone && gRev.stack.isEmpty &&
    jsInGraveyard gRev ⟨0⟩ "Radical Idea" && jsInHand gRev ⟨0⟩ "Forest Fodder" &&
    !jsInExile gRev "Radical Idea" && (gRev.player ⟨0⟩).manaPool.blue == 1

-- ============================================================================
-- Section 8: Multiple Graveyard Permissions, Locks, Layers, Multiplayer & Replay
-- ============================================================================

-- 8a. Multiple graveyard cast permissions (static GY permission + Jump-start & Flashback + Jump-start)
#guard
  let gyPermEnch := fromOracle [
    "Graveyard Conduit", "{2}{U}", "Enchantment",
    "During your turn, you may play cards from your graveyard."
  ]
  let g0 := jsEveryColor (addPermanent (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) gyPermEnch ⟨0⟩ ⟨0⟩) ⟨0⟩ 6
  let riGy := namedGraveyardCard g0 ⟨0⟩ "Radical Idea"
  let g1 := mustApply g0 ⟨0⟩ (.cast riGy.id)
  let hasChoice := match g1.pending with
    | .resolutionChoice p (.chooseOption (.graveyardCastPermission opts)) =>
      p == ⟨0⟩ && opts.contains .normalStatic && opts.contains .jumpStart
    | _ => false
  let gNorm := Idle.settle (mustApply (jsPickGyOpt g1 ⟨0⟩ (· == .normalStatic)) ⟨0⟩ .pay) 40
  let fodderId := (handCardNamed g1 ⟨0⟩ "Forest Fodder").id
  let gJs := Idle.settle (jsPayDiscard (mustApply (jsPickGyOpt g1 ⟨0⟩ (· == .jumpStart)) ⟨0⟩ .pay) ⟨0⟩ fodderId) 40
  let fbJs := fromOracle [
    "Dual Cast", "{1}{U}", "Instant",
    "Draw a card.",
    "Flashback {3}{U}",
    "Jump-start"
  ]
  let gFb0 := jsEveryColor (addToHand (addToGraveyard jsMain fbJs ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 8
  let fbGy := namedGraveyardCard gFb0 ⟨0⟩ "Dual Cast"
  let gFb1 := mustApply gFb0 ⟨0⟩ (.cast fbGy.id)
  let hasFbChoice := match gFb1.pending with
    | .resolutionChoice p (.chooseOption (.graveyardCastPermission opts)) =>
      p == ⟨0⟩ && opts.contains .jumpStart && opts.any (fun | .flashback _ => true | _ => false)
    | _ => false
  hasChoice && hasFbChoice &&
    jsInHand gNorm ⟨0⟩ "Forest Fodder" && jsInGraveyard gNorm ⟨0⟩ "Radical Idea" && !jsInExile gNorm "Radical Idea" &&
    jsInGraveyard gJs ⟨0⟩ "Forest Fodder" && jsInExile gJs "Radical Idea"

-- 8b. Locks: Split Second, *Silence*, *Drannith Magistrate*, and `.cantCastOutsideZone .hand`
#guard
  let splitSec := fromOracle ["Krosan Trick", "{U}", "Instant", "Split second", "Draw a card."]
  let silence := fromOracle ["Silence", "{W}", "Instant", "Your opponents can't cast spells this turn."]
  let drannith := fromOracle ["Drannith Magistrate", "{1}{W}", "Creature — Human Wizard", "1/3", "Your opponents can't cast spells from anywhere other than their hands."]
  let gBase := jsEveryColor (jsEveryColor (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6) ⟨1⟩ 6
  let riBase := namedGraveyardCard gBase ⟨0⟩ "Radical Idea"
  let gSs0 := addToHand gBase splitSec ⟨0⟩
  let ssId := (handCardNamed gSs0 ⟨0⟩ "Krosan Trick").id
  let gSs1 := mustApply (mustApply gSs0 ⟨0⟩ (.cast ssId)) ⟨0⟩ .pay
  let blockedSplitSec := !gSs1.canCast ⟨0⟩ riBase
  let gSil0 := jsPassTo (addToHand gBase silence ⟨1⟩) ⟨1⟩
  let silId := (handCardNamed gSil0 ⟨1⟩ "Silence").id
  let gSil1 := jsPassTo (Idle.settle (mustApply (mustApply gSil0 ⟨1⟩ (.cast silId)) ⟨1⟩ .pay) 40) ⟨0⟩
  let blockedSilence := !gSil1.canCast ⟨0⟩ riBase
  let gDran := addPermanent gBase drannith ⟨1⟩ ⟨1⟩
  let blockedDran := !gDran.canCast ⟨0⟩ riBase
  let gZoneLock := gBase.createEffect (.playerRule ⟨0⟩ (.cantCastOutsideZone .hand) .untilEndOfTurn)
  let blockedZoneLock := !gZoneLock.canCast ⟨0⟩ riBase
  blockedSplitSec && blockedSilence && blockedDran && blockedZoneLock

-- 8c. Layers 3 & 6: `cantHaveKeywords` (battlefield CR 101.2), `loseKeywords` in graveyard,
-- and `Max speed —` (CR 702.178b graveyard zone scope)
#guard
  let jsPerm := fromOracle ["Jump-Start Bear", "{1}{G}", "Creature — Bear", "2/2", "Jump-start"]
  let gBf0 := addPermanent jsMain jsPerm ⟨0⟩ ⟨0⟩
  let gBfCant := gBf0.createEffect
    (.gameRule (.cantHaveKeywords ⟨1⟩ { zones := .battlefield, pred := .anyObject } #[Keyword.jumpStart]) .untilEndOfTurn)
  let cantBfOk := gBf0.hasJumpStart (namedPermanent gBf0 "Jump-Start Bear") &&
    !gBfCant.hasJumpStart (namedPermanent gBfCant "Jump-Start Bear")
  let g0 := jsEveryColor (addToHand (addToGraveyard jsMain jsRadicalIdea ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let gLose := addPermanent g0 jsLoseKwCard ⟨0⟩ ⟨0⟩
  let riLose := namedGraveyardCard gLose ⟨0⟩ "Radical Idea"
  let gSp0 := jsEveryColor (addToHand (addToGraveyard jsMain jsMaxSpeedCard ⟨0⟩) jsFodder ⟨0⟩) ⟨0⟩ 6
  let gSp3 := jsWithSpeed gSp0 ⟨0⟩ 3
  let gSp4 := jsWithSpeed gSp0 ⟨0⟩ 4
  let sp3Obj := namedGraveyardCard gSp3 ⟨0⟩ "Speedy Insight"
  let sp4Obj := namedGraveyardCard gSp4 ⟨0⟩ "Speedy Insight"
  cantBfOk &&
    !gLose.hasJumpStart riLose && !gLose.canCast ⟨0⟩ riLose &&
    !gSp3.hasJumpStart sp3Obj && !gSp3.canCast ⟨0⟩ sp3Obj &&
    gSp4.hasJumpStart sp4Obj && gSp4.canCast ⟨0⟩ sp4Obj

-- 8d. 3-player FFA: opponent graveyard isolation & CR 800.4a departure
#guard
  let gBase3 := skipTo miniThreePlayer .precombatMain 40
  let p0 := gBase3.activePlayer
  let others := gBase3.apnapOrder.filter (· != p0)
  let p1 := others[0]!
  let p2 := others[1]!
  let g0 := emptyHand (emptyHand (emptyHand gBase3 p0) p1) p2
  let g0 := jsEveryColor (addToHand (addToGraveyard (addToGraveyard g0 jsRadicalIdea p0) jsRadicalIdea p1) jsFodder p0) p0 6
  let p0Gy := namedGraveyardCard g0 p0 "Radical Idea"
  let p1Gy := namedGraveyardCard g0 p1 "Radical Idea"
  let ownAllowed := g0.canCast p0 p0Gy
  let oppBlocked := !g0.canCast p0 p1Gy
  let fodderId := (handCardNamed g0 p0 "Forest Fodder").id
  let g1 := jsPayDiscard (mustApply (mustApply g0 p0 (.cast p0Gy.id)) p0 .pay) p0 fodderId
  let g2 := Idle.settle (mustApply g1 p2 .concede) 40
  let replayed := g0.replayEvents (g2.events.extract g0.events.size g2.events.size)
  ownAllowed && oppBlocked && jsInExile g2 "Radical Idea" && (g2.handObjects p0).size == 1 &&
    jsInExile replayed "Radical Idea" && replayed.events.size == g2.events.size

-- 8e. Two-Headed Giant (CR 810.5): per-head graveyard & hand isolation
-- (Head 0 cannot jump-start teammate's graveyard card, and empty hand cannot discard from teammate's hand!)
#guard
  let g2hBase := skipTo miniTwoHeadedGiant .precombatMain 60
  let h0 := g2hBase.activePlayer
  let mate := (g2hBase.livingPlayers.find? fun pl => pl.id != h0 && g2hBase.areTeammates h0 pl.id).get!.id
  let g0 := emptyHand (emptyHand g2hBase h0) mate
  let g0 := jsEveryColor (addToHand (addToGraveyard (addToGraveyard g0 jsRadicalIdea h0) jsRadicalIdea mate) jsFodder mate) h0 6
  let h0Gy := namedGraveyardCard g0 h0 "Radical Idea"
  let mateGy := namedGraveyardCard g0 mate "Radical Idea"
  let h0BlockedEmptyHand := !g0.canCast h0 h0Gy
  let h0BlockedTeammateGy := !g0.canCast h0 mateGy
  let g1 := addToHand g0 jsFodder h0
  let h0CanOwn := g1.canCast h0 (namedGraveyardCard g1 h0 "Radical Idea")
  let h0StillBlockedTeammate := !g1.canCast h0 (namedGraveyardCard g1 mate "Radical Idea")
  h0BlockedEmptyHand && h0BlockedTeammateGy && h0CanOwn && h0StillBlockedTeammate

end Mtg.Engine.Tests.JumpStart
end
