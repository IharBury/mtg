import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Living Metal (CR 702.161)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.161 (`702.161a`):
- Parser, AST, `MechanicKeyword.livingMetal`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.hasLivingMetal`, `KeywordAbility.expand`, `KeywordAbility.livingMetalTypeMod`,
  `KeywordAbility.displayOrder`, `HasTextChange` identity (CR 612.1 / 612.2 / 207.2a / 702.1),
  CR 122.1b non-keyword-counter guard, negative parse guards, explicit CR 702.161a static
  wording equivalence (`"During your turn, this permanent is an artifact creature in addition to
  its other types."` and `"During your turn, this Vehicle is an artifact creature in addition to
  its other types."`), and `renderFullOracle` structural `BEq CardDef` round-trips across
  standalone, reminder-text, inline, duplicate, non-Vehicle, transforming DFC, Morph, static
  global/tribal/temporary/Equipment/Aura/token/mechanic-label (`Max speed —`, `Solved —`,
  `∞ —`)/Backup grants, keyword-predicate (`with` / `without living metal`), `loseKeywords`,
  and `cantHaveKeywords` Oracle forms
- CR 702.161a core turn-dependent Layer 4 semantics & combat lifecycle:
  - During controller's turn: `Artifact — Vehicle` with Living metal is an artifact creature in
    addition to its other types (`types = #[.artifact, .creature]`, `subtypes = #[.vehicle]`,
    using printed Vehicle P/T per CR 208.3 / 301.7b) without needing to be crewed
  - During opponent's turn: ceases to be a creature (`types = #[.artifact]`), cannot block
    unless animated (e.g. via Crew CR 702.122), and automatically becomes an artifact creature
    again on controller's next turn
  - Summoning sickness (CR 302.6): entering on controller's turn has summoning sickness (cannot
    attack or activate `{T}` without Haste CR 702.10b); entering on opponent's turn via Flash
    has no summoning sickness when controller's turn begins
  - Extra turns (CR 500.7), targeting (`Destroy target creature` vs. `Destroy target artifact`),
    anthems (`Creatures you control get +1/+1`), LKI dies triggers (`Whenever a creature dies`
    on your turn vs. opponent's turn), and exact runtime equivalence with explicit CR 702.161a
    static wording
- Non-Vehicle permanents, attachments, SBAs, and non-battlefield zones (CR 113.6):
  - Non-artifact permanent (`Enchantment` with Living metal) gains BOTH `.artifact` and
    `.creature` in addition to `.enchantment` during your turn, dies to CR 704.5f 0-toughness
    SBA with no printed P/T unless buffed, and survives as a plain Enchantment on opponent's turn
  - Existing `Artifact Creature` with Living metal deduplicates types (`mode := .add`)
  - Turn-transition SBAs: `Enchant creature` Aura falls off to graveyard (CR 704.5m) and
    attached Equipment unattaches (CR 704.5n) on opponent's turn; `Equipment` / `Aura` with
    Living metal unattaches as a creature (CR 301.5c / 303.4d / 704.5p) and the unattached Aura
    goes to graveyard (CR 704.5m) on controller's turn
  - Non-battlefield zones (hand, library, graveyard, exile, stack): Living metal does NOT make
    the card/spell a creature (CR 113.6) — cannot be countered by `Counter target creature spell`,
    can be countered by `Counter target noncreature spell`, triggers Prowess (noncreature spell),
    and cannot be targeted by graveyard creature-card spells
- Control changes (CR 613.1b → 613.1d / CR 506.4), ETB lookahead (CR 614.12), Copies (CR 707),
  Morph (CR 708), DFCs (CR 712), and Phasing (CR 702.26b):
  - Mid-turn control theft by opponent immediately turns it into a noncreature and removes an
    attacking Living metal Vehicle from combat (CR 506.4); opponent stealing it on their turn
    immediately animates it as an artifact creature under their control
  - CR 614.12 ETB lookahead: entering on controller's turn triggers `"Whenever a creature enters"`
    and receives `"Creatures you control enter with an additional +1/+1 counter"`, while entering
    on opponent's turn does neither; *Clone* (CR 616.1c before 616.1e) copying a Living metal
    Vehicle inherits Living metal and enters as an artifact creature on controller's turn
  - Face-down Morph masking (CR 708.2 / 708.8 / 116.2b): face-down 2/2 creature can
    block on opponent's turn and turning face up removes it from combat (CR 506.4) while leaving
    the attacker blocked (CR 509.1h); turning face up on controller's turn keeps it a creature
  - Transforming DFCs (CR 701.27a / 712.15): transforming between creature front face and
    Living metal Vehicle back face on controller's vs. opponent's turn
  - Phasing out (CR 702.26b) hides the permanent until phasing back in
- CR 613 Layers 1a, 3, 4, 6, 7 (timestamps, dependencies, CR 305.7, CR 613.6), multiplayer
  (3-player FFA & Two-Headed Giant CR 810.2 / 805.4a), and `Game.replayEvents` determinism:
  - Layer 1a copies (CR 707.2), Layer 3 text-change immunity (CR 612.2)
  - Layer 4 CR 613.8 dependency (earlier-timestamp `"Creatures you control are Dragons in
    addition to their other types"` applies after Living metal on controller's turn only),
    CR 613.7 timestamp ordering (later-timestamp type-setting overwrites Living metal; earlier
    type-setting is augmented by Living metal), CR 305.7 *Blood Moon* stripping Living metal on
    a nonbasic land, and *Song of the Dryads* turning a Living metal Vehicle into a Forest land
  - CR 613.1d / 613.1f / 613.6 Layer 4 vs. Layer 6 separation: removing Living metal in Layer 6
    (*Dress Down* / *Humility* / `loseAllAbilities` / `loseKeywords` / `cantHaveKeywords`) leaves
    the Vehicle an artifact creature during controller's turn while clearing `hasLivingMetal`, and
    granting Living metal in Layer 6 (static/Equipment/Aura/Emblem/temporary/`Max speed —` incl.
    CR 702.178b non-battlefield guard/`Solved —`/`∞ —`/Backup) grants `Keyword.livingMetal` in
    Layer 6 without retroactively applying Layer 4 animation
  - CR 113.2c redundancy, Layer 6 dependencies & keyword predicates (`with` / `without living metal`,
    battlefield & graveyard), 3-player FFA turn isolation, Two-Headed Giant shared team turn
    (CR 810.2 / 805.4a), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def lmMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def lmEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def lmRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

private def lmIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def lmIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

private def lmNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "lmNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def lmAttackIntoBlockers (g : Game) (attackerIds : Array ObjectId)
    (defender : PlayerId := ⟨1⟩) : Game :=
  let g1 := skipToPending g .declareAttackers 40
  let p := g1.activePlayer
  let g2 := mustApply g1 p (.declareAttackers attackerIds (defender := some defender))
  skipToPending (Idle.settle g2 20) .declareBlockers 40

private def lmFinishCombat (g : Game) (blocks : Array (ObjectId × ObjectId)) : Game :=
  let bp := g.currentBlockersPlayer
  let g1 := mustApply g bp (.declareBlockers blocks)
  skipTo g1 .postcombatMain 120

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip -/

private def lmTruck : CardDef :=
  fromOracle [
    "Autobot Truck Living Metal Test", "{3}", "Artifact — Vehicle", "4/3",
    "Living metal (During your turn, this Vehicle is an artifact creature in addition to its other types.)"
  ]

private def lmTruckBare : CardDef :=
  fromOracle [
    "Autobot Truck Bare Living Metal Test", "{3}", "Artifact — Vehicle", "4/3",
    "Living metal"
  ]

private def lmHasteVehicle : CardDef :=
  fromOracle [
    "Turbo Racer Living Metal Test", "{2}{R}", "Artifact — Vehicle", "3/2",
    "Living metal, haste"
  ]

private def lmFlashVehicle : CardDef :=
  fromOracle [
    "Ambush Jet Living Metal Test", "{2}{U}", "Artifact — Vehicle", "3/3",
    "Flash, living metal"
  ]

private def lmCrewVehicle : CardDef :=
  fromOracle [
    "Armored Rig Living Metal Test", "{3}", "Artifact — Vehicle", "4/4",
    "Living metal",
    "Crew 2"
  ]

private def lmTapAbilityVehicle : CardDef :=
  fromOracle [
    "Spark Generator Living Metal Test", "{2}", "Artifact — Vehicle", "2/2",
    "Living metal",
    "{T}: You gain 1 life."
  ]

private def lmDuplicate : CardDef :=
  fromOracle [
    "Twin Core Living Metal Test", "{3}", "Artifact — Vehicle", "3/3",
    "Living metal, living metal"
  ]

private def lmExplicitPerm : CardDef :=
  fromOracle [
    "Explicit Permanent Living Metal Test", "{3}", "Artifact — Vehicle", "4/3",
    "During your turn, this permanent is an artifact creature in addition to its other types."
  ]

private def lmExplicitVehicle : CardDef :=
  fromOracle [
    "Explicit Vehicle Living Metal Test", "{3}", "Artifact — Vehicle", "4/3",
    "During your turn, this Vehicle is an artifact creature in addition to its other types."
  ]

private def lmEnchantment : CardDef :=
  fromOracle [
    "Living Relic Living Metal Test", "{2}{W}", "Enchantment",
    "Living metal"
  ]

private def lmLand : CardDef :=
  fromOracle [
    "Cybertron Outpost Living Metal Test", "Land",
    "Living metal",
    "{T}: Add {C}."
  ]

private def lmArtifactCreature : CardDef :=
  fromOracle [
    "Living Automaton Living Metal Test", "{3}", "Artifact Creature — Construct", "2/2",
    "Living metal"
  ]

private def lmEquipmentWithLm : CardDef :=
  fromOracle [
    "Sentient Blade Living Metal Test", "{2}", "Artifact — Equipment", "2/2",
    "Living metal",
    "Equipped creature gets +1/+0.",
    "Equip {1}"
  ]

private def lmAuraWithLm : CardDef :=
  fromOracle [
    "Sentient Blessing Living Metal Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Living metal"
  ]

private def lmMorphVehicle : CardDef :=
  fromOracle [
    "Disguised Truck Living Metal Test", "{3}", "Artifact — Vehicle", "4/3",
    "Living metal",
    "Morph {1}"
  ]

private def lmDfcBot : CardDef :=
  fromOracle [
    "Heroic Bot DFC Living Metal Test", "{3}{W}", "Artifact Creature — Robot", "3/3",
    "Flying",
    "//",
    "Heroic Truck DFC Living Metal Test", "Artifact — Vehicle", "5/4",
    "Living metal"
  ]

private def lmPlainVehicle : CardDef :=
  fromOracle [
    "Plain Wagon Living Metal Test", "{2}", "Artifact — Vehicle", "3/3",
    "Crew 1"
  ]

private def lmVanilla22 : CardDef :=
  fromOracle [
    "Vanilla Bear Living Metal Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def lmVanilla33 : CardDef :=
  fromOracle [
    "Vanilla Centaur Living Metal Test", "{2}{G}", "Creature — Centaur", "3/3"
  ]

private def lmGlobalLord : CardDef :=
  fromOracle [
    "Spark Conduit Living Metal Test", "{3}", "Artifact",
    "Vehicles you control have living metal."
  ]

private def lmCreatureLord : CardDef :=
  fromOracle [
    "Allspark Banner Living Metal Test", "{3}", "Artifact",
    "Creatures you control have living metal."
  ]

private def lmEquipmentGrant : CardDef :=
  fromOracle [
    "Allspark Harness Living Metal Test", "{2}", "Artifact — Equipment",
    "Equipped creature has living metal.",
    "Equip {1}"
  ]

private def lmAuraGrant : CardDef :=
  fromOracle [
    "Allspark Infusion Living Metal Test", "{1}{U}", "Enchantment — Aura",
    "Enchant permanent",
    "Enchanted permanent has living metal."
  ]

private def lmTempGrant : CardDef :=
  fromOracle [
    "Spark Surge Living Metal Test", "{U}", "Instant",
    "Target artifact gains living metal until end of turn."
  ]

private def lmTokenMaker : CardDef :=
  fromOracle [
    "Assemble Bot Living Metal Test", "{2}{W}", "Sorcery",
    "Create a 2/2 colorless Construct artifact creature token with living metal."
  ]

private def lmMaxSpeedCard : CardDef :=
  fromOracle [
    "Overdrive Chassis Living Metal Test", "{2}", "Artifact — Vehicle", "3/3",
    "Max speed — Living metal"
  ]

private def lmSolvedCase : CardDef :=
  fromOracle [
    "Case of the Living Chassis Test", "{1}{U}", "Enchantment — Case",
    "To solve — You control two or more artifacts.",
    "Solved — Artifacts you control have living metal."
  ]

private def lmInfinityCard : CardDef :=
  fromOracle [
    "Matrix Core Living Metal Test", "{2}", "Artifact — Vehicle", "3/3",
    "∞ — Living metal"
  ]

private def lmBackupCard : CardDef :=
  fromOracle [
    "Spark Mentor Living Metal Test", "{2}{W}", "Creature — Robot", "2/2",
    "Backup 1",
    "Living metal"
  ]

private def lmPredicateBuff : CardDef :=
  fromOracle [
    "Cybertron Anthem Living Metal Test", "{2}{W}", "Enchantment",
    "Creatures with living metal get +1/+1."
  ]

private def lmPredicateDepFlying : CardDef :=
  fromOracle [
    "Jet Thruster Living Metal Test", "{2}{U}", "Enchantment",
    "Creatures with living metal have flying."
  ]

private def lmWithoutCantBlock : CardDef :=
  fromOracle [
    "Metal Ward Living Metal Test", "{2}{R}", "Enchantment",
    "Creatures without living metal can't block."
  ]

private def lmLoseLivingMetal : CardDef :=
  fromOracle [
    "Dampen Spark Living Metal Test", "{U}", "Instant",
    "Target permanent loses living metal until end of turn."
  ]

private def lmCantHaveLivingMetal : CardDef :=
  fromOracle [
    "Nullify Spark Living Metal Test", "{2}{W}", "Enchantment",
    "Permanents your opponents control can't have living metal."
  ]

private def lmDestroyCreature : CardDef :=
  fromOracle [
    "Murder Living Metal Test", "{1}{B}{B}", "Instant",
    "Destroy target creature."
  ]

private def lmDestroyArtifact : CardDef :=
  fromOracle [
    "Shatter Living Metal Test", "{1}{R}", "Instant",
    "Destroy target artifact."
  ]

private def lmCounterCreature : CardDef :=
  fromOracle [
    "Essence Scatter Living Metal Test", "{1}{U}", "Instant",
    "Counter target creature spell."
  ]

private def lmCounterNoncreature : CardDef :=
  fromOracle [
    "Negate Living Metal Test", "{1}{U}", "Instant",
    "Counter target noncreature spell."
  ]

private def lmRaiseDead : CardDef :=
  fromOracle [
    "Raise Dead Living Metal Test", "{B}", "Sorcery",
    "Return target creature card from your graveyard to your hand."
  ]

private def lmProwessMonk : CardDef :=
  fromOracle [
    "Prowess Monk Living Metal Test", "{1}{R}", "Creature — Human Monk", "1/2",
    "Prowess"
  ]

private def lmCastCreatureWatcher : CardDef :=
  fromOracle [
    "Beast Whisperer Living Metal Test", "{2}{G}", "Creature — Elf", "2/2",
    "Whenever you cast a creature spell, you gain 1 life."
  ]

private def lmCreatureAnthem : CardDef :=
  fromOracle [
    "Glorious Anthem Living Metal Test", "{1}{W}{W}", "Enchantment",
    "Creatures you control get +1/+1."
  ]

private def lmCreatureDiesWatcher : CardDef :=
  fromOracle [
    "Death Watcher Living Metal Test", "{1}{B}", "Enchantment",
    "Whenever a creature dies, you gain 2 life."
  ]

private def lmCreatureEtbWatcher : CardDef :=
  fromOracle [
    "Soul Warden Living Metal Test", "{W}", "Creature — Human Cleric", "1/1",
    "Whenever another creature enters, you gain 1 life."
  ]

private def lmEnchantmentEtbWatcher : CardDef :=
  fromOracle [
    "Welcome Shrine Living Metal Test", "{1}{W}", "Enchantment",
    "Whenever a creature enters, you gain 1 life."
  ]

private def lmCreatureEtbCounter : CardDef :=
  fromOracle [
    "Rhythm Forge Living Metal Test", "{2}{G}", "Enchantment",
    "Each other creature you control enters with an additional +1/+1 counter on it."
  ]

private def lmCreatureAura : CardDef :=
  fromOracle [
    "Holy Strength Living Metal Test", "{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+2."
  ]

private def lmPlainEquip : CardDef :=
  fromOracle [
    "Short Sword Living Metal Test", "{1}", "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def lmStealArtifactInstant : CardDef :=
  fromOracle [
    "Hijack Core Living Metal Test", "{2}{U}", "Instant",
    "Gain control of target artifact."
  ]

private def lmStealArtifactHaste : CardDef :=
  fromOracle [
    "Treason Core Living Metal Test", "{2}{R}", "Sorcery",
    "Gain control of target artifact until end of turn. Untap it. It gains haste until end of turn."
  ]

private def lmExtraTurnSpell : CardDef :=
  fromOracle [
    "Time Walk Living Metal Test", "{1}{U}", "Sorcery",
    "Take an extra turn after this one."
  ]

private def lmClone : CardDef :=
  fromOracle [
    "Chrome Clone Living Metal Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have Chrome Clone Living Metal Test enter as a copy of any artifact on the battlefield."
  ]

private def lmDressDown : CardDef :=
  fromOracle [
    "Dress Down Living Metal Test", "{1}{U}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def lmArtifactsLoseAll : CardDef :=
  fromOracle [
    "Rust Field Living Metal Test", "{2}{W}", "Enchantment",
    "Artifacts lose all abilities."
  ]

private def lmDragonsLord : CardDef :=
  fromOracle [
    "Dragon Form Living Metal Test", "{2}{R}", "Enchantment",
    "Creatures you control are Dragons in addition to their other types."
  ]

private def lmBloodMoon : CardDef :=
  fromOracle [
    "Blood Moon Living Metal Test", "{2}{R}", "Enchantment",
    "Nonbasic lands are Mountains."
  ]

private def lmSongOfDryads : CardDef :=
  fromOracle [
    "Song of the Dryads Living Metal Test", "{2}{G}", "Enchantment — Aura",
    "Enchant permanent",
    "Enchanted permanent is a colorless Forest land."
  ]

private def lmPhaseOutSpell : CardDef :=
  fromOracle [
    "Vanish Core Living Metal Test", "{U}", "Instant",
    "Target permanent phases out."
  ]

-- 1a. AST, MechanicKeyword, KeywordTag, expand, displayOrder, HasTextChange, CR 122.1b, negative parse guards
#guard
  let parsedOk :=
    SimpleKeyword.ofName? "living metal" == some (.mechanic .livingMetal) &&
    SimpleKeyword.ofName? "Living Metal" == some (.mechanic .livingMetal) &&
    SimpleKeyword.ofName? "LIVING METAL" == some (.mechanic .livingMetal) &&
    KeywordTag.ofOracle? "living metal" == some (.simple (.mechanic .livingMetal)) &&
    KeywordAbility.ofSimpleName? "living metal" == some Keyword.livingMetal &&
    Parser.parseKeywordAbility "Living metal (During your turn, this Vehicle is an artifact creature in addition to its other types.)" ==
      some Keyword.livingMetal &&
    Parser.parseKeywordAbility "Living metal" == some Keyword.livingMetal &&
    -- Negative parse guards: must not accept numbers, plurals, or fragments
    Parser.parseKeywordAbility "Living metal 2" == none &&
    Parser.parseKeywordAbility "Living" == none &&
    Parser.parseKeywordAbility "Metal" == none &&
    Parser.parseKeywordAbility "Living metals" == none
  let astOk :=
    Keyword.livingMetal.isCumulative == false &&
    KeywordAbility.hasLivingMetal lmTruck.keywords &&
    KeywordAbility.hasLivingMetal lmTruckBare.keywords &&
    lmTruck.keywords == #[Keyword.livingMetal] &&
    lmTruckBare.keywords == #[Keyword.livingMetal] &&
    lmHasteVehicle.keywords == #[Keyword.livingMetal, Keyword.haste] &&
    lmDuplicate.keywords == #[Keyword.livingMetal, Keyword.livingMetal] &&
    KeywordAbility.merge #[Keyword.livingMetal] #[Keyword.livingMetal] == #[Keyword.livingMetal] &&
    Keyword.livingMetal.matchesTag (.simple (.mechanic .livingMetal)) &&
    !Keyword.livingMetal.matchesTag (.simple .flying) &&
    Keyword.livingMetal.displayOrder == 35 + MechanicKeyword.livingMetal.displayOffset &&
    -- CR 122.1b: no keyword counter grants Living metal
    CounterKind.keywordCounters.all (fun (_, kw) => kw != Keyword.livingMetal) &&
    -- CR 612.2: text-changing effects leave Living metal unchanged
    HasTextChange.applyTextChanges
      #[.replaceCreatureType .goblin .elf, .replaceColorWord .red .blue] Keyword.livingMetal ==
        Keyword.livingMetal
  -- Explicit CR 702.161a wording equivalence: both "this permanent" and "this Vehicle" parse to
  -- the exact same StaticAbility produced by `KeywordAbility.expand Keyword.livingMetal`!
  let exp := KeywordAbility.expand Keyword.livingMetal
  let explicitOk :=
    exp.staticAbilities == #[
      .continuous (some .isYourTurn) StaticAbility.scopeSelf
        (.modifyTypes KeywordAbility.livingMetalTypeMod)] &&
    exp.triggeredAbilities.isEmpty &&
    exp.activatedAbilities.isEmpty &&
    exp.specialActions.isEmpty &&
    exp.additionalCosts.isEmpty &&
    exp.alternativeCosts.isEmpty &&
    exp.spellInstructions.isEmpty &&
    lmExplicitPerm.staticAbilities == exp.staticAbilities &&
    lmExplicitVehicle.staticAbilities == exp.staticAbilities
  parsedOk && astOk && explicitOk

-- 1b. Canonical `ToOracle` structural `BEq CardDef` round-trips across all fixture forms
#guard
  #[lmTruck, lmTruckBare, lmHasteVehicle, lmFlashVehicle, lmCrewVehicle, lmTapAbilityVehicle,
    lmDuplicate, lmExplicitPerm, lmExplicitVehicle, lmEnchantment, lmLand, lmArtifactCreature,
    lmEquipmentWithLm, lmAuraWithLm, lmMorphVehicle, lmDfcBot, lmPlainVehicle, lmGlobalLord,
    lmCreatureLord, lmEquipmentGrant, lmAuraGrant, lmTempGrant, lmTokenMaker, lmMaxSpeedCard,
    lmSolvedCase, lmInfinityCard, lmBackupCard, lmPredicateBuff, lmPredicateDepFlying,
    lmWithoutCantBlock, lmLoseLivingMetal, lmCantHaveLivingMetal].all lmRoundtripOk

/-! ### 2. CR 702.161a Core Turn-Dependent Type Semantics & Combat Lifecycle -/

-- 2a. Your turn vs. Opponent's turn vs. Your next turn + explicit CR 702.161a equivalence + extra turn
#guard
  -- Place both a Living metal Vehicle and an explicit-text Vehicle under P0's control on P0's turn
  let g0 := addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmExplicitPerm ⟨0⟩ ⟨0⟩
  let vId := (namedPermanent g0 "Autobot Truck Living Metal Test").id
  let eId := (namedPermanent g0 "Explicit Permanent Living Metal Test").id
  let v0 := g0.object! vId
  let e0 := g0.object! eId
  let p0TurnOk :=
    g0.activePlayer == ⟨0⟩ &&
    g0.isArtifact v0 && g0.isCreature v0 &&
    g0.types v0 == #[.artifact, .creature] &&
    g0.subtypes v0 == #[.vehicle] &&
    g0.power v0 == 4 && g0.toughness v0 == 3 &&
    g0.hasLivingMetal v0 &&
    -- Exact runtime equivalence with explicit CR 702.161a static text
    g0.types e0 == g0.types v0 &&
    g0.power e0 == 4 && g0.toughness e0 == 3
  -- Advance to P1's turn: neither is a creature anymore; both stay Artifact — Vehicle
  let g1 := lmNextMainOf g0 ⟨1⟩
  let v1 := g1.object! vId
  let e1 := g1.object! eId
  let p1TurnOk :=
    g1.activePlayer == ⟨1⟩ &&
    g1.isArtifact v1 && !g1.isCreature v1 &&
    g1.types v1 == #[.artifact] &&
    g1.subtypes v1 == #[.vehicle] &&
    g1.hasLivingMetal v1 &&
    g1.types e1 == g1.types v1
  -- Advance back to P0's next turn: automatically artifact creatures again without crewing!
  let g2 := lmNextMainOf g1 ⟨0⟩
  let v2 := g2.object! vId
  let e2 := g2.object! eId
  let backToP0Ok :=
    g2.activePlayer == ⟨0⟩ &&
    g2.isArtifact v2 && g2.isCreature v2 &&
    g2.types v2 == #[.artifact, .creature] &&
    g2.power v2 == 4 && g2.toughness v2 == 3 &&
    g2.types e2 == g2.types v2
  -- Extra turn (CR 500.7): P0 takes an extra turn -> still P0's turn -> remains an artifact creature!
  let gEx0 := addToHand (lmEveryColor g0 ⟨0⟩ 4) lmExtraTurnSpell ⟨0⟩
  let exSp := (handCardNamed gEx0 ⟨0⟩ "Time Walk Living Metal Test").id
  let gEx1 := Idle.settle (mustApply (mustApply gEx0 ⟨0⟩ (.cast exSp)) ⟨0⟩ .pay) 20
  let gExNext := lmNextMainOf gEx1 ⟨0⟩
  let extraTurnOk :=
    gExNext.activePlayer == ⟨0⟩ &&
    gExNext.turnNumber == g0.turnNumber + 1 &&
    gExNext.isCreature (gExNext.object! vId) &&
    gExNext.isArtifact (gExNext.object! vId)
  p0TurnOk && p1TurnOk && backToP0Ok && extraTurnOk

-- 2b. Combat lifecycle: attacking without crew on your turn, summoning sickness (CR 302.6),
-- Haste (CR 702.10b), entering on opponent's turn via Flash, blocking restriction on opponent's
-- turn, and Crewing (CR 702.122) to block on opponent's turn
#guard
  -- (i) Freshly cast/entered Living metal Vehicle on P0's turn HAS summoning sickness (CR 302.6):
  -- cannot attack or pay `{T}` cost; Haste Vehicle CAN attack immediately!
  let gSick0 := addToHand (addToHand (addToHand (lmEveryColor lmMain ⟨0⟩ 10) lmTruck ⟨0⟩) lmTapAbilityVehicle ⟨0⟩) lmHasteVehicle ⟨0⟩
  let spTruck := (handCardNamed gSick0 ⟨0⟩ "Autobot Truck Living Metal Test").id
  let spTap := (handCardNamed gSick0 ⟨0⟩ "Spark Generator Living Metal Test").id
  let spHaste := (handCardNamed gSick0 ⟨0⟩ "Turbo Racer Living Metal Test").id
  let gSick1 := Idle.settle (mustApply (mustApply gSick0 ⟨0⟩ (.cast spTruck)) ⟨0⟩ .pay) 20
  let gSick2 := Idle.settle (mustApply (mustApply gSick1 ⟨0⟩ (.cast spTap)) ⟨0⟩ .pay) 20
  let gSick3 := Idle.settle (mustApply (mustApply gSick2 ⟨0⟩ (.cast spHaste)) ⟨0⟩ .pay) 20
  let truckId := (namedPermanent gSick3 "Autobot Truck Living Metal Test").id
  let tapId := (namedPermanent gSick3 "Spark Generator Living Metal Test").id
  let hasteId := (namedPermanent gSick3 "Turbo Racer Living Metal Test").id
  let gSickAtk := skipToPending gSick3 .declareAttackers 40
  let sickOk :=
    gSick3.isCreature (gSick3.object! truckId) &&
    gSick3.hasSummoningSickness (gSick3.object! truckId) &&
    !gSickAtk.canAttack (gSickAtk.object! truckId) &&
    lmIsErr (gSick3.activateAbility ⟨0⟩ tapId 0) &&
    !gSick3.hasSummoningSickness (gSick3.object! hasteId) &&
    gSickAtk.canAttack (gSickAtk.object! hasteId)
  -- (ii) On P0's turn without summoning sickness: attacks uncrewed and deals 4 combat damage!
  let gAtk0 := addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩
  let aId := (namedPermanent gAtk0 "Autobot Truck Living Metal Test").id
  let gAtkBlk := lmAttackIntoBlockers gAtk0 #[aId]
  let gAtkDone := lmFinishCombat gAtkBlk #[]
  let attackUncrewedOk :=
    (gAtkDone.player ⟨1⟩).life == 16
  -- (iii) Flash Vehicle cast on P1's turn enters as a noncreature; on P0's immediately following
  -- turn it has NO summoning sickness (controlled continuously since start of P0's turn) and attacks!
  let gFl0 := lmEveryColor (lmNextMainOf (addToHand lmMain lmFlashVehicle ⟨0⟩) ⟨1⟩) ⟨0⟩ 6
  let gFlP0 := mustApply gFl0 ⟨1⟩ .pass
  let flSp := (handCardNamed gFlP0 ⟨0⟩ "Ambush Jet Living Metal Test").id
  let gFl1 := Idle.settle (mustApply (mustApply gFlP0 ⟨0⟩ (.cast flSp)) ⟨0⟩ .pay) 20
  let flId := (namedPermanent gFl1 "Ambush Jet Living Metal Test").id
  let gFlP0Turn := lmNextMainOf gFl1 ⟨0⟩
  let gFlAtk := skipToPending gFlP0Turn .declareAttackers 40
  let flashNoSickOk :=
    !gFl1.isCreature (gFl1.object! flId) &&
    gFlP0Turn.isCreature (gFlP0Turn.object! flId) &&
    !gFlP0Turn.hasSummoningSickness (gFlP0Turn.object! flId) &&
    gFlAtk.canAttack (gFlAtk.object! flId)
  -- (iv) On P1's turn: P0's Living metal Vehicle CANNOT block uncrewed, CAN block after Crew 2!
  let gBlk0 := lmNextMainOf
    (addPermanent (addPermanent (addPermanent lmMain lmCrewVehicle ⟨0⟩ ⟨0⟩) lmVanilla22 ⟨0⟩ ⟨0⟩) lmVanilla33 ⟨1⟩ ⟨1⟩)
    ⟨1⟩
  let crewVId := (namedPermanent gBlk0 "Armored Rig Living Metal Test").id
  let pilotId := (namedPermanent gBlk0 "Vanilla Bear Living Metal Test").id
  let p1AtkId := (namedPermanent gBlk0 "Vanilla Centaur Living Metal Test").id
  let gBlkStep := lmAttackIntoBlockers gBlk0 #[p1AtkId] (defender := ⟨0⟩)
  let uncrewedCantBlock :=
    !gBlkStep.isCreature (gBlkStep.object! crewVId) &&
    !gBlkStep.canBlock (gBlkStep.object! crewVId) (gBlkStep.object! p1AtkId) &&
    lmIsErr (gBlkStep.declareBlockers ⟨0⟩ #[(crewVId, p1AtkId)])
  -- Crew it in Declare Attackers priority before Declare Blockers -> becomes 4/4 creature and kills 3/3!
  let gDa := skipToPending gBlk0 .declareAttackers 40
  let gDa2 := mustApply gDa ⟨1⟩ (.declareAttackers #[p1AtkId] (defender := some ⟨0⟩))
  let gDaP0 := mustApply gDa2 ⟨1⟩ .pass
  let gCrewed := Idle.settle (mustApply (mustApply gDaP0 ⟨0⟩ (.activate crewVId 0)) ⟨0⟩ (.choosePermanents #[pilotId])) 20
  let gCrewedBlk := skipToPending gCrewed .declareBlockers 40
  let gCrewedDone := lmFinishCombat gCrewedBlk #[(crewVId, p1AtkId)]
  let crewedBlocksOk :=
    gCrewedBlk.isCreature (gCrewedBlk.object! crewVId) &&
    gCrewedBlk.canBlock (gCrewedBlk.object! crewVId) (gCrewedBlk.object! p1AtkId) &&
    onBattlefield gCrewedDone "Armored Rig Living Metal Test" &&
    !onBattlefield gCrewedDone "Vanilla Centaur Living Metal Test"
  sickOk && attackUncrewedOk && flashNoSickOk && uncrewedCantBlock && crewedBlocksOk

-- 2c. Targeting, Anthems, & LKI dies triggers on your turn vs. opponent's turn
#guard
  -- (i) Anthem buffs Living metal Vehicle to 5/4 on P0's turn; `Destroy target creature` legal on
  -- P0's turn and triggers `"Whenever a creature dies"` (LKI captures `.creature`)!
  let g0 := addToHand (addToHand (lmEveryColor
    (addPermanent (addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmCreatureAnthem ⟨0⟩ ⟨0⟩) lmCreatureDiesWatcher ⟨0⟩ ⟨0⟩)
    ⟨0⟩ 6) lmDestroyCreature ⟨0⟩) lmDestroyArtifact ⟨0⟩
  let vId := (namedPermanent g0 "Autobot Truck Living Metal Test").id
  let mSp := (handCardNamed g0 ⟨0⟩ "Murder Living Metal Test").id
  let anthemOk := g0.power (g0.object! vId) == 5 && g0.toughness (g0.object! vId) == 4
  let gKilledOwn := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mSp)) ⟨0⟩ (.target (.permanent vId))) ⟨0⟩ .pay) 20
  let murderOwnTurnOk :=
    !onBattlefield gKilledOwn "Autobot Truck Living Metal Test" &&
    (gKilledOwn.player ⟨0⟩).life == 22
  -- (ii) On P1's turn: `Destroy target creature` CANNOT target P0's Living metal Vehicle, while
  -- `Destroy target artifact` CAN destroy it and does NOT trigger `"Whenever a creature dies"`!
  let gP1Base := lmNextMainOf
    (addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmCreatureDiesWatcher ⟨0⟩ ⟨0⟩) ⟨1⟩
  let gP1 := addToHand (addToHand (lmEveryColor gP1Base ⟨1⟩ 6) lmDestroyCreature ⟨1⟩) lmDestroyArtifact ⟨1⟩
  let vP1Id := (namedPermanent gP1 "Autobot Truck Living Metal Test").id
  let mP1Sp := (handCardNamed gP1 ⟨1⟩ "Murder Living Metal Test").id
  let sP1Sp := (handCardNamed gP1 ⟨1⟩ "Shatter Living Metal Test").id
  -- With no other creature on the battlefield, Murder cannot even be cast (CR 601.2c);
  -- and even with another legal creature target present, the Vehicle cannot be targeted!
  let gP1WithBear := addPermanent gP1 lmVanilla22 ⟨0⟩ ⟨0⟩
  let gP1PropM := mustApply gP1WithBear ⟨1⟩ (.cast mP1Sp)
  let murderIllegalOppTurn :=
    lmIsErr (gP1.apply ⟨1⟩ (.cast mP1Sp)) &&
    lmIsErr (gP1PropM.apply ⟨1⟩ (.target (.permanent vP1Id)))
  let gShattered := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast sP1Sp)) ⟨1⟩ (.target (.permanent vP1Id))) ⟨1⟩ .pay) 20
  let shatterNoCreatureDiesOk :=
    !onBattlefield gShattered "Autobot Truck Living Metal Test" &&
    (gShattered.player ⟨0⟩).life == 20
  anthemOk && murderOwnTurnOk && murderIllegalOppTurn && shatterNoCreatureDiesOk

/-! ### 3. Non-Vehicle Permanents, Attachments, SBAs (CR 704.5f/m/n/p), & Non-Battlefield Zones (CR 113.6) -/

-- 3a. Non-artifact permanents (`Enchantment` with Living metal -> adds BOTH `.artifact` & `.creature`,
-- dies to CR 704.5f at 0/0 per CR 208.5 without buff, survives with anthem or on opponent's turn) and
-- deduplication on `Artifact Creature` with Living metal
#guard
  -- (i) Plain Enchantment with Living metal + Anthem on P0's turn -> Enchantment Artifact Creature (1/1)
  let gEn0 := addPermanent (addPermanent lmMain lmEnchantment ⟨0⟩ ⟨0⟩) lmCreatureAnthem ⟨0⟩ ⟨0⟩
  let enId := (namedPermanent gEn0 "Living Relic Living Metal Test").id
  let gEnP1 := lmNextMainOf gEn0 ⟨1⟩
  let enchTypesOk :=
    gEn0.isEnchantment (gEn0.object! enId) &&
    gEn0.isArtifact (gEn0.object! enId) &&
    gEn0.isCreature (gEn0.object! enId) &&
    gEn0.power (gEn0.object! enId) == 1 && gEn0.toughness (gEn0.object! enId) == 1 &&
    -- On P1's turn: reverts to plain Enchantment (neither artifact nor creature!)
    gEnP1.isEnchantment (gEnP1.object! enId) &&
    !gEnP1.isArtifact (gEnP1.object! enId) &&
    !gEnP1.isCreature (gEnP1.object! enId)
  -- (ii) Unbuffed Enchantment with Living metal has 0/0 P/T on P0's turn -> dies to CR 704.5f SBA!
  -- On P1's turn it is NOT a creature so it survives SBA checks until P0's turn begins!
  let gDie0 := addPermanent (lmNextMainOf lmMain ⟨1⟩) lmEnchantment ⟨0⟩ ⟨0⟩
  let gDieP1 := Idle.settle (gDie0.checkSBA) 10
  let gDieP0 := lmNextMainOf gDieP1 ⟨0⟩
  let zeroToughnessSbaOk :=
    onBattlefield gDieP1 "Living Relic Living Metal Test" &&
    !onBattlefield gDieP0 "Living Relic Living Metal Test"
  -- (iii) Already an `Artifact Creature` with Living metal -> `types` has no duplicate entries!
  let gAc := addPermanent lmMain lmArtifactCreature ⟨0⟩ ⟨0⟩
  let acId := (namedPermanent gAc "Living Automaton Living Metal Test").id
  let acTypes := gAc.types (gAc.object! acId)
  let dedupOk :=
    acTypes.size == 2 && acTypes.contains .artifact && acTypes.contains .creature
  enchTypesOk && zeroToughnessSbaOk && dedupOk

-- 3b. Attachment SBAs across turn boundaries (CR 704.5m / 704.5n / 704.5p / 301.5c / 303.4d)
#guard
  -- (i) `Enchant creature` Aura & Equipment attached to Living metal Vehicle on P0's turn:
  -- both stay attached during P0's turn, then on P1's turn (upkeep SBA check) the Aura goes to
  -- graveyard (CR 704.5m) and the Equipment becomes unattached (CR 704.5n)!
  let gAtt0 := addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmPlainEquip ⟨0⟩ ⟨0⟩
  let vId := (namedPermanent gAtt0 "Autobot Truck Living Metal Test").id
  let eqId := (namedPermanent gAtt0 "Short Sword Living Metal Test").id
  let gAtt1 := addAttachedAura gAtt0 lmCreatureAura (gAtt0.object! vId) ⟨0⟩ ⟨0⟩
  let gAtt2 := Idle.settle (mustApply (mustApply (mustApply (lmEveryColor gAtt1 ⟨0⟩ 4) ⟨0⟩ (.activate eqId 0)) ⟨0⟩ (.target (.permanent vId))) ⟨0⟩ .pay) 20
  let gAttSbaP0 := Idle.settle gAtt2.checkSBA 10
  let gAttP1 := lmNextMainOf gAttSbaP0 ⟨1⟩
  let hostSbaOk :=
    onBattlefield gAttSbaP0 "Holy Strength Living Metal Test" &&
    (gAttSbaP0.object! eqId).attachedTo == some vId &&
    gAttSbaP0.power (gAttSbaP0.object! vId) == 6 && gAttSbaP0.toughness (gAttSbaP0.object! vId) == 6 &&
    -- On P1's turn: Aura fell to graveyard, Equipment unattached!
    !onBattlefield gAttP1 "Holy Strength Living Metal Test" &&
    (gAttP1.object! eqId).attachedTo == none
  -- (ii) `Artifact — Equipment` with Living metal & `Enchantment — Aura` with Living metal
  -- attached to a creature on P1's turn: on P0's turn both become creatures, so Equipment
  -- unattaches (CR 301.5c / 704.5p) and Aura unattaches & goes to graveyard (CR 303.4d / 704.5p / 704.5m)!
  let gRev0 := addPermanent (addPermanent (addPermanent (lmNextMainOf lmMain ⟨1⟩) lmVanilla22 ⟨0⟩ ⟨0⟩) lmEquipmentWithLm ⟨0⟩ ⟨0⟩) lmCreatureAnthem ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent gRev0 "Vanilla Bear Living Metal Test").id
  let lmEqId := (namedPermanent gRev0 "Sentient Blade Living Metal Test").id
  let gRev1 :=
    let gA := addAttachedAura gRev0 lmAuraWithLm (gRev0.object! bearId) ⟨0⟩ ⟨0⟩
    gA.attachSourceTo (gA.object! lmEqId) (gA.object! bearId)
  let gRevP1 := Idle.settle gRev1.checkSBA 10
  let gRevP0 := lmNextMainOf gRevP1 ⟨0⟩
  let attSelfLmSbaOk :=
    onBattlefield gRevP1 "Sentient Blessing Living Metal Test" &&
    (gRevP1.object! lmEqId).attachedTo == some bearId &&
    -- On P0's turn: Sentient Blade is now an artifact creature -> unattached (stays on battlefield);
    -- Sentient Blessing is now an artifact enchantment creature -> unattached & sent to graveyard!
    onBattlefield gRevP0 "Sentient Blade Living Metal Test" &&
    gRevP0.isCreature (gRevP0.object! lmEqId) &&
    (gRevP0.object! lmEqId).attachedTo == none &&
    !onBattlefield gRevP0 "Sentient Blessing Living Metal Test"
  hostSbaOk && attSelfLmSbaOk

-- 3c. Non-battlefield zones (CR 113.6): hand, library, graveyard, exile, and stack
#guard
  let gZ0 :=
    insertObject
      (insertObject
        (insertObject
          (addToHand lmMain lmTruck ⟨0⟩)
          lmTruck ⟨0⟩ (.library ⟨0⟩))
        lmTruck ⟨0⟩ (.graveyard ⟨0⟩))
      lmTruck ⟨0⟩ .exile
  let hObj := (gZ0.handObjects ⟨0⟩).find? (·.name == "Autobot Truck Living Metal Test") |>.get!
  let lObj := (gZ0.zoneObjects .library).find? (fun o => o.owner == ⟨0⟩ && o.name == "Autobot Truck Living Metal Test") |>.get!
  let gyObj := (gZ0.zoneObjects .graveyard).find? (fun o => o.owner == ⟨0⟩ && o.name == "Autobot Truck Living Metal Test") |>.get!
  let exObj := (gZ0.zoneObjects .exile).find? (·.name == "Autobot Truck Living Metal Test") |>.get!
  let offBfTypesOk :=
    gZ0.activePlayer == ⟨0⟩ &&
    !gZ0.isCreature hObj && gZ0.isArtifact hObj &&
    !gZ0.isCreature lObj && gZ0.isArtifact lObj &&
    !gZ0.isCreature gyObj && gZ0.isArtifact gyObj &&
    !gZ0.isCreature exObj && gZ0.isArtifact exObj
  -- On the stack during P0's turn: NOT a creature spell -> Prowess triggers, Beast Whisperer does
  -- NOT trigger, Essence Scatter CANNOT target it, Negate CAN target and counter it!
  let gStk0 := addToHand (addToHand (addToHand
    (lmEveryColor (lmEveryColor
      (addPermanent (addPermanent lmMain lmProwessMonk ⟨0⟩ ⟨0⟩) lmCastCreatureWatcher ⟨0⟩ ⟨0⟩)
      ⟨0⟩ 6) ⟨1⟩ 6)
    lmTruck ⟨0⟩) lmCounterCreature ⟨1⟩) lmCounterNoncreature ⟨1⟩
  let monkId := (namedPermanent gStk0 "Prowess Monk Living Metal Test").id
  let truckHId := (handCardNamed gStk0 ⟨0⟩ "Autobot Truck Living Metal Test").id
  let gStkCast := mustApply (mustApply gStk0 ⟨0⟩ (.cast truckHId)) ⟨0⟩ .pay
  -- Drain Prowess trigger to stack, pass priority to P1 with truck still on stack
  let gStkOnStack := mustApply gStkCast ⟨0⟩ .pass
  let stackTruckId := (gStkOnStack.stack.find? fun e => (gStkOnStack.object! e.objectId).name == "Autobot Truck Living Metal Test").get!.objectId
  let esSp := (handCardNamed gStkOnStack ⟨1⟩ "Essence Scatter Living Metal Test").id
  let negSp := (handCardNamed gStkOnStack ⟨1⟩ "Negate Living Metal Test").id
  let gNegDone := Idle.settle (mustApply (mustApply (mustApply gStkOnStack ⟨1⟩ (.cast negSp)) ⟨1⟩ (.target (.card stackTruckId))) ⟨1⟩ .pay) 30
  let stackOk :=
    !gStkOnStack.isCreature (gStkOnStack.object! stackTruckId) &&
    gStkOnStack.isArtifact (gStkOnStack.object! stackTruckId) &&
    -- Essence Scatter cannot even be cast (no creature spell on the stack, CR 601.2c)!
    lmIsErr (gStkOnStack.apply ⟨1⟩ (.cast esSp)) &&
    -- Negate countered it; Prowess triggered (+1/+1 -> 2/3) while Beast Whisperer did NOT (life stays 20)!
    !onBattlefield gNegDone "Autobot Truck Living Metal Test" &&
    gNegDone.power (gNegDone.object! monkId) == 2 &&
    (gNegDone.player ⟨0⟩).life == 20
  -- Graveyard: Raise Dead ("Return target creature card from your graveyard to your hand") CANNOT
  -- target it (neither alone nor alongside another creature card in the graveyard)!
  let gGy0 := addToHand (lmEveryColor gZ0 ⟨0⟩ 4) lmRaiseDead ⟨0⟩
  let rdSp := (handCardNamed gGy0 ⟨0⟩ "Raise Dead Living Metal Test").id
  let gGyWithBear := insertObject gGy0 lmVanilla22 ⟨0⟩ (.graveyard ⟨0⟩)
  let gyTargetIllegal :=
    lmIsErr (gGy0.apply ⟨0⟩ (.cast rdSp)) &&
    lmIsErr ((mustApply gGyWithBear ⟨0⟩ (.cast rdSp)).apply ⟨0⟩ (.target (.card gyObj.id)))
  offBfTypesOk && stackOk && gyTargetIllegal

/-! ### 4. Control Changes, CR 614.12 ETB Lookahead, Clones, Morph, DFCs, & Phasing -/

-- 4a. Mid-turn control changes (CR 613.1b → 613.1d / CR 506.4)
#guard
  -- (i) P0's turn: P0 attacks with Living metal Vehicle -> P1 steals it at instant speed ->
  -- immediately ceases to be a creature (it's not P1's turn!) and is removed from combat (CR 506.4)!
  let g0 := addToHand (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmStealArtifactInstant ⟨1⟩
  let vId := (namedPermanent g0 "Autobot Truck Living Metal Test").id
  let gDa := skipToPending g0 .declareAttackers 40
  let gAtk := mustApply gDa ⟨0⟩ (.declareAttackers #[vId] (defender := some ⟨1⟩))
  let gP1Prio := lmEveryColor (mustApply gAtk ⟨0⟩ .pass) ⟨1⟩ 6
  let stealSp := (handCardNamed gP1Prio ⟨1⟩ "Hijack Core Living Metal Test").id
  let gStolen := Idle.settle (mustApply (mustApply (mustApply gP1Prio ⟨1⟩ (.cast stealSp)) ⟨1⟩ (.target (.permanent vId))) ⟨1⟩ .pay) 20
  let stolenOnP0TurnOk :=
    gStolen.controlledBy (gStolen.object! vId) ⟨1⟩ &&
    !gStolen.isCreature (gStolen.object! vId) &&
    !(gStolen.object! vId).status.attacking
  -- (ii) P1's turn: P0's Living metal Vehicle is NOT a creature -> P1 steals it with Haste ->
  -- immediately becomes a 4/3 artifact creature under P1's control and attacks P0 for 4!
  let gP1Base := lmNextMainOf (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) ⟨1⟩
  let gP1 := addToHand (lmEveryColor gP1Base ⟨1⟩ 6) lmStealArtifactHaste ⟨1⟩
  let vP1Id := (namedPermanent gP1 "Autobot Truck Living Metal Test").id
  let trSp := (handCardNamed gP1 ⟨1⟩ "Treason Core Living Metal Test").id
  let gP1Stolen := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast trSp)) ⟨1⟩ (.target (.permanent vP1Id))) ⟨1⟩ .pay) 20
  let gP1Combat := lmFinishCombat (lmAttackIntoBlockers gP1Stolen #[vP1Id] (defender := ⟨0⟩)) #[]
  let stolenOnP1TurnOk :=
    !gP1.isCreature (gP1.object! vP1Id) &&
    gP1Stolen.controlledBy (gP1Stolen.object! vP1Id) ⟨1⟩ &&
    gP1Stolen.isCreature (gP1Stolen.object! vP1Id) &&
    (gP1Combat.player ⟨0⟩).life == 16
  stolenOnP0TurnOk && stolenOnP1TurnOk

-- 4b. CR 614.12 ETB lookahead & CR 616.1c Clone copying a Living metal Vehicle
#guard
  -- (i) Entering during P0's turn: sees Living metal -> enters as an artifact creature -> gets
  -- `+1/+1` counter from Rhythm Forge AND triggers Soul Warden (+1 life)!
  let gEtbP0 := addToHand (lmEveryColor
    (addPermanent (addPermanent lmMain lmCreatureEtbCounter ⟨0⟩ ⟨0⟩) lmCreatureEtbWatcher ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
    lmTruck ⟨0⟩
  let spP0 := (handCardNamed gEtbP0 ⟨0⟩ "Autobot Truck Living Metal Test").id
  let gEtbP0Done := Idle.settle (mustApply (mustApply gEtbP0 ⟨0⟩ (.cast spP0)) ⟨0⟩ .pay) 30
  let vP0Id := (namedPermanent gEtbP0Done "Autobot Truck Living Metal Test").id
  let etbP0Ok :=
    gEtbP0Done.isCreature (gEtbP0Done.object! vP0Id) &&
    (gEtbP0Done.object! vP0Id).status.counterCount .plusOnePlusOne == 1 &&
    (gEtbP0Done.player ⟨0⟩).life == 21
  -- (ii) Entering during P1's turn (via Flash): NOT a creature as it enters -> 0 `+1/+1` counters
  -- and Soul Warden does NOT trigger!
  let gEtbP1Base := lmEveryColor (lmNextMainOf
    (addToHand
      (addPermanent (addPermanent lmMain lmCreatureEtbCounter ⟨0⟩ ⟨0⟩) lmCreatureEtbWatcher ⟨0⟩ ⟨0⟩)
      lmFlashVehicle ⟨0⟩) ⟨1⟩) ⟨0⟩ 6
  let gEtbP1P0 := mustApply gEtbP1Base ⟨1⟩ .pass
  let spP1 := (handCardNamed gEtbP1P0 ⟨0⟩ "Ambush Jet Living Metal Test").id
  let gEtbP1Done := Idle.settle (mustApply (mustApply gEtbP1P0 ⟨0⟩ (.cast spP1)) ⟨0⟩ .pay) 30
  let vP1Id := (namedPermanent gEtbP1Done "Ambush Jet Living Metal Test").id
  let etbP1Ok :=
    !gEtbP1Done.isCreature (gEtbP1Done.object! vP1Id) &&
    (gEtbP1Done.object! vP1Id).status.counterCount .plusOnePlusOne == 0 &&
    (gEtbP1Done.player ⟨0⟩).life == 20
  -- (iii) CR 614.12 + Dress Down: entering on P0's turn while Dress Down ("Creatures lose all
  -- abilities") is on the battlefield STILL enters as an artifact creature (Layer 4 runs before
  -- Layer 6 per CR 613.1d/f/6), getting Rhythm Forge's `+1/+1` counter and triggering an
  -- Enchantment ETB watcher (while Dress Down removes `hasLivingMetal` in Layer 6)!
  let gDdEtb0 := addToHand (lmEveryColor
    (addPermanent (addPermanent (addPermanent lmMain lmDressDown ⟨1⟩ ⟨1⟩) lmCreatureEtbCounter ⟨0⟩ ⟨0⟩) lmEnchantmentEtbWatcher ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
    lmTruck ⟨0⟩
  let spDdEtb := (handCardNamed gDdEtb0 ⟨0⟩ "Autobot Truck Living Metal Test").id
  let gDdEtbDone := Idle.settle (mustApply (mustApply gDdEtb0 ⟨0⟩ (.cast spDdEtb)) ⟨0⟩ .pay) 30
  let vDdEtbId := (namedPermanent gDdEtbDone "Autobot Truck Living Metal Test").id
  let etbDressDownOk :=
    gDdEtbDone.isCreature (gDdEtbDone.object! vDdEtbId) &&
    !gDdEtbDone.hasLivingMetal (gDdEtbDone.object! vDdEtbId) &&
    (gDdEtbDone.object! vDdEtbId).status.counterCount .plusOnePlusOne == 1 &&
    (gDdEtbDone.player ⟨0⟩).life == 21
  -- (iv) Clone (CR 616.1c before 616.1e) copying a Living metal Vehicle during P0's turn:
  -- inherits Living metal -> enters as an artifact creature with `+1/+1` counter, then ceases to
  -- be a creature on P1's turn!
  let gCl0 := addToHand (lmEveryColor
    (addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmCreatureEtbCounter ⟨0⟩ ⟨0⟩) ⟨0⟩ 6)
    lmClone ⟨0⟩
  let origId := (namedPermanent gCl0 "Autobot Truck Living Metal Test").id
  let clSp := (handCardNamed gCl0 ⟨0⟩ "Chrome Clone Living Metal Test").id
  let gClCast := mustApply (mustApply gCl0 ⟨0⟩ (.cast clSp)) ⟨0⟩ .pay
  let gClPass := mustApply (mustApply gClCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gClChosen :=
    match gClPass.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origId) with
      | some rid => Idle.settle (mustApply gClPass p (.chooseReplacement rid)) 30
      | none => Idle.settle gClPass 30
    | _ => Idle.settle gClPass 30
  let cloneObj? := gClChosen.battlefield.find? fun o => o.id != origId && gClChosen.name o == "Autobot Truck Living Metal Test"
  let gClP1 := lmNextMainOf gClChosen ⟨1⟩
  let cloneOk :=
    match cloneObj? with
    | some cl =>
      gClChosen.isCreature cl &&
      gClChosen.hasLivingMetal cl &&
      cl.status.counterCount .plusOnePlusOne == 1 &&
      !gClP1.isCreature (gClP1.object! cl.id) &&
      gClP1.isArtifact (gClP1.object! cl.id)
    | none => false
  etbP0Ok && etbP1Ok && etbDressDownOk && cloneOk

-- 4c. Face-down Morph masking (CR 708.2 / 708.8 / 116.2b / 506.4 / 509.1h),
-- Transforming DFCs (CR 701.27a / 712.15), and Phasing out (CR 702.26b)
#guard
  -- (i) Face-down Morph on P1's turn: 2/2 colorless creature without Living metal -> CAN block!
  -- Turning face up via CR 116.2b during Declare Blockers on P1's turn turns it into a noncreature
  -- Artifact — Vehicle -> CR 506.4 removes it from combat while attacker stays blocked (CR 509.1h)!
  let gM0 := lmNextMainOf (addPermanent (addPermanent lmMain lmMorphVehicle ⟨0⟩ ⟨0⟩) lmVanilla33 ⟨1⟩ ⟨1⟩) ⟨1⟩
  let mId := (namedPermanent gM0 "Disguised Truck Living Metal Test").id
  let atkId := (namedPermanent gM0 "Vanilla Centaur Living Metal Test").id
  let gMFd := setFaceDown gM0 mId true
  let gMBlk := lmAttackIntoBlockers gMFd #[atkId] (defender := ⟨0⟩)
  let gMBlocked := mustApply gMBlk ⟨0⟩ (.declareBlockers #[(mId, atkId)])
  let gMP0Prio := lmEveryColor (mustApply gMBlocked ⟨1⟩ .pass) ⟨0⟩ 6
  let gMTurnedOpp := Idle.settle (mustApply (mustApply gMP0Prio ⟨0⟩ (.activate mId 0)) ⟨0⟩ .pay) 20
  let gMDone := skipTo gMTurnedOpp .postcombatMain 60
  let morphOppTurnOk :=
    gMFd.isCreature (gMFd.object! mId) &&
    !gMFd.hasLivingMetal (gMFd.object! mId) &&
    !(gMTurnedOpp.object! mId).status.faceDown &&
    !gMTurnedOpp.isCreature (gMTurnedOpp.object! mId) &&
    (gMTurnedOpp.object! mId).status.blocking.isEmpty &&
    -- Attacker stayed blocked (CR 509.1h) so P0 took 0 combat damage and Vehicle survived!
    (gMDone.player ⟨0⟩).life == 20 &&
    onBattlefield gMDone "Disguised Truck Living Metal Test"
  -- (ii) Face-down Morph turned face up during P0's turn -> stays an artifact creature (4/3)!
  let gMP0Base := addPermanent lmMain lmMorphVehicle ⟨0⟩ ⟨0⟩
  let mP0Id := (namedPermanent gMP0Base "Disguised Truck Living Metal Test").id
  let gMP00 := lmEveryColor (setFaceDown gMP0Base mP0Id true) ⟨0⟩ 6
  let gMP0Up := Idle.settle (mustApply (mustApply gMP00 ⟨0⟩ (.activate mP0Id 0)) ⟨0⟩ .pay) 20
  let morphOwnTurnOk :=
    !(gMP0Up.object! mP0Id).status.faceDown &&
    gMP0Up.isCreature (gMP0Up.object! mP0Id) &&
    gMP0Up.isArtifact (gMP0Up.object! mP0Id) &&
    gMP0Up.power (gMP0Up.object! mP0Id) == 4 && gMP0Up.toughness (gMP0Up.object! mP0Id) == 3
  -- (iii) Transforming DFC (CR 701.27a / 712.15):
  -- Front face (Robot 3/3 creature) -> creature on both turns;
  -- Back face (Vehicle 5/4 with Living metal) -> artifact creature on P0's turn, noncreature on P1's turn!
  let gDfc0 := addPermanent lmMain lmDfcBot ⟨0⟩ ⟨0⟩
  let dfcId := (namedPermanent gDfc0 "Heroic Bot DFC Living Metal Test").id
  let gDfcBackP0 := gDfc0.transformPermanent ⟨0⟩ (some dfcId)
  let gDfcBackP1 := lmNextMainOf gDfcBackP0 ⟨1⟩
  let gDfcFrontP1 := gDfcBackP1.transformPermanent ⟨0⟩ (some dfcId)
  let dfcOk :=
    gDfc0.isCreature (gDfc0.object! dfcId) && !gDfc0.hasLivingMetal (gDfc0.object! dfcId) &&
    gDfcBackP0.isCreature (gDfcBackP0.object! dfcId) &&
    gDfcBackP0.hasLivingMetal (gDfcBackP0.object! dfcId) &&
    gDfcBackP0.power (gDfcBackP0.object! dfcId) == 5 &&
    !gDfcBackP1.isCreature (gDfcBackP1.object! dfcId) &&
    gDfcFrontP1.isCreature (gDfcFrontP1.object! dfcId) &&
    gDfcFrontP1.power (gDfcFrontP1.object! dfcId) == 3
  -- (iv) Phasing out (CR 702.26b): phased-out Living metal Vehicle is treated as though it doesn't exist!
  let gPh0 := addToHand (lmEveryColor (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) lmPhaseOutSpell ⟨0⟩
  let phVId := (namedPermanent gPh0 "Autobot Truck Living Metal Test").id
  let phSp := (handCardNamed gPh0 ⟨0⟩ "Vanish Core Living Metal Test").id
  let gPh1 := Idle.settle (mustApply (mustApply (mustApply gPh0 ⟨0⟩ (.cast phSp)) ⟨0⟩ (.target (.permanent phVId))) ⟨0⟩ .pay) 20
  let phasingOk :=
    (gPh1.object! phVId).status.phasedOut &&
    !onBattlefield gPh1 "Autobot Truck Living Metal Test"
  morphOppTurnOk && morphOwnTurnOk && dfcOk && phasingOk

/-! ### 5. CR 613 Layers 1a/3/4/6/7, CR 305.7, CR 613.6, Multiplayer, & `replayEvents` -/

-- 5a. Layer 1a copy, Layer 3 text-change immunity, Layer 4 CR 613.8 dependencies, CR 613.7
-- timestamps, and CR 305.7 (*Blood Moon* & *Song of the Dryads*)
#guard
  -- (i) Layer 1a continuous copy effect (`LayerEffect.copy`):
  -- copying Living metal Vehicle -> applies Living metal in Layer 4 on P0's turn, noncreature on P1's turn;
  -- conversely, a Living metal Vehicle copying a plain Vehicle loses Living metal in Layer 1a -> noncreature on P0's turn!
  let gCp0 := addPermanent (addPermanent lmMain lmPlainVehicle ⟨0⟩ ⟨0⟩) lmTruck ⟨0⟩ ⟨0⟩
  let cpId := (namedPermanent gCp0 "Plain Wagon Living Metal Test").id
  let cpLoseId := (namedPermanent gCp0 "Autobot Truck Living Metal Test").id
  let gCp1 := (gCp0.createEffect (.layered (.objects #[cpId]) (.copy lmTruck) .indefinite)).createEffect
    (.layered (.objects #[cpLoseId]) (.copy lmPlainVehicle) .indefinite)
  let gCpP1 := lmNextMainOf gCp1 ⟨1⟩
  let copyL1Ok :=
    gCp1.isCreature (gCp1.object! cpId) && gCp1.hasLivingMetal (gCp1.object! cpId) &&
    !gCpP1.isCreature (gCpP1.object! cpId) && gCpP1.isArtifact (gCpP1.object! cpId) &&
    !gCp1.isCreature (gCp1.object! cpLoseId) && !gCp1.hasLivingMetal (gCp1.object! cpLoseId)
  -- (ii) Layer 3 text-change immunity (CR 612.2)
  let gTc0 := addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩
  let tcId := (namedPermanent gTc0 "Autobot Truck Living Metal Test").id
  let gTc1 := (gTc0.createEffect (.layered (.objects #[tcId]) (.text (.replaceColorWord .red .blue)) .untilEndOfTurn)).createEffect
    (.layered (.objects #[tcId]) (.text (.replaceCreatureType .goblin .elf)) .untilEndOfTurn)
  let textChangeOk :=
    gTc1.isCreature (gTc1.object! tcId) && gTc1.hasLivingMetal (gTc1.object! tcId)
  -- (iii) Layer 4 CR 613.8 dependency: earlier-timestamp `"Creatures you control are Dragons in
  -- addition to their other types"` depends on Living metal -> applies AFTER Living metal ->
  -- Vehicle is a Dragon on P0's turn and NOT a Dragon on P1's turn!
  let gDep0 := addPermanent (addPermanent lmMain lmDragonsLord ⟨0⟩ ⟨0⟩) lmTruck ⟨0⟩ ⟨0⟩
  let depVId := (namedPermanent gDep0 "Autobot Truck Living Metal Test").id
  let gDepP1 := lmNextMainOf gDep0 ⟨1⟩
  let depL4Ok :=
    gDep0.isCreature (gDep0.object! depVId) &&
    gDep0.hasSubtype (gDep0.object! depVId) .dragon &&
    gDep0.hasSubtype (gDep0.object! depVId) .vehicle &&
    !gDepP1.isCreature (gDepP1.object! depVId) &&
    !gDepP1.hasSubtype (gDepP1.object! depVId) .dragon
  -- (iv) Layer 4 CR 613.7 timestamp ordering:
  -- Later-timestamp `.types .set #[.artifact]` overwrites Living metal -> NOT a creature!
  let gTs0 := addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩
  let tsId := (namedPermanent gTs0 "Autobot Truck Living Metal Test").id
  let gTsLater := gTs0.createEffect
    (.layered (.objects #[tsId]) (.types .set #[.artifact] #[.treasure] #[] #[] #[] #[] false) .untilEndOfTurn)
  -- Earlier-timestamp `.types .set #[.enchantment]` before Living metal enters -> Living metal's
  -- later entry timestamp adds `.artifact` & `.creature` on top during P0's turn!
  let gTsEar0 := lmMain.createEffect
    (.layered (.permanentsOfSubtype ⟨0⟩ .vehicle) (.types .set #[.enchantment] #[] #[] #[] #[] #[] false) .indefinite)
  let gTsEar1 := addPermanent gTsEar0 lmTruck ⟨0⟩ ⟨0⟩
  let tsEarId := (namedPermanent gTsEar1 "Autobot Truck Living Metal Test").id
  let tsL4Ok :=
    !gTsLater.isCreature (gTsLater.object! tsId) &&
    gTsLater.isArtifact (gTsLater.object! tsId) &&
    gTsEar1.isEnchantment (gTsEar1.object! tsEarId) &&
    gTsEar1.isArtifact (gTsEar1.object! tsEarId) &&
    gTsEar1.isCreature (gTsEar1.object! tsEarId)
  -- (v) CR 305.7 *Blood Moon* + Nonbasic Land with Living metal -> strips printed abilities in
  -- Layer 4 -> Mountain, NOT an artifact creature even on P0's turn!
  let gBm0 := addPermanent (addPermanent lmMain lmBloodMoon ⟨1⟩ ⟨1⟩) lmLand ⟨0⟩ ⟨0⟩
  let bmLId := (namedPermanent gBm0 "Cybertron Outpost Living Metal Test").id
  -- (vi) CR 305.7 *Song of the Dryads* enchanting Living metal Vehicle (T2 > T1) -> colorless
  -- Forest land, NOT an artifact creature, and loses Living metal in Layer 6!
  let gSd0 := addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩
  let sdVId := (namedPermanent gSd0 "Autobot Truck Living Metal Test").id
  let gSd1 := addAttachedAura gSd0 lmSongOfDryads (gSd0.object! sdVId) ⟨1⟩ ⟨1⟩
  let cr3057Ok :=
    gBm0.isLand (gBm0.object! bmLId) &&
    gBm0.hasSubtype (gBm0.object! bmLId) .mountain &&
    !gBm0.isCreature (gBm0.object! bmLId) &&
    !gBm0.isArtifact (gBm0.object! bmLId) &&
    !gBm0.hasLivingMetal (gBm0.object! bmLId) &&
    gSd1.isLand (gSd1.object! sdVId) &&
    gSd1.hasSubtype (gSd1.object! sdVId) .forest &&
    !gSd1.isCreature (gSd1.object! sdVId) &&
    !gSd1.isArtifact (gSd1.object! sdVId) &&
    !gSd1.hasLivingMetal (gSd1.object! sdVId)
  copyL1Ok && textChangeOk && depL4Ok && tsL4Ok && cr3057Ok

-- 5b-i. CR 613.1d / 613.1f / 613.6 Layer 6 removal (*Dress Down* / `loseAllAbilities` /
-- `loseKeywords` / `cantHaveKeywords`): removes `hasLivingMetal` in Layer 6 while Living metal's
-- Layer 4 effect STILL keeps the Vehicle an artifact creature during controller's turn!
#guard
  let gDd0 := addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmDressDown ⟨1⟩ ⟨1⟩
  let ddVId := (namedPermanent gDd0 "Autobot Truck Living Metal Test").id
  let gDdP1 := lmNextMainOf gDd0 ⟨1⟩
  let gLk0 := addToHand (lmEveryColor (addPermanent lmMain lmHasteVehicle ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) lmLoseLivingMetal ⟨0⟩
  let lkVId := (namedPermanent gLk0 "Turbo Racer Living Metal Test").id
  let lkSp := (handCardNamed gLk0 ⟨0⟩ "Dampen Spark Living Metal Test").id
  let gLk1 := Idle.settle (mustApply (mustApply (mustApply gLk0 ⟨0⟩ (.cast lkSp)) ⟨0⟩ (.target (.permanent lkVId))) ⟨0⟩ .pay) 20
  let gCh0 := addPermanent (addPermanent lmMain lmDuplicate ⟨0⟩ ⟨0⟩) lmCantHaveLivingMetal ⟨1⟩ ⟨1⟩
  let chVId := (namedPermanent gCh0 "Twin Core Living Metal Test").id
  let gArtLossP1 := lmNextMainOf (addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmArtifactsLoseAll ⟨1⟩ ⟨1⟩) ⟨1⟩
  let artLossVId := (namedPermanent gArtLossP1 "Autobot Truck Living Metal Test").id
  let ddOk :=
    gDd0.isCreature (gDd0.object! ddVId) &&
    gDd0.isArtifact (gDd0.object! ddVId) &&
    !gDd0.hasLivingMetal (gDd0.object! ddVId) &&
    !gDdP1.isCreature (gDdP1.object! ddVId) &&
    gDdP1.hasLivingMetal (gDdP1.object! ddVId)
  let lkOk :=
    gLk1.isCreature (gLk1.object! lkVId) &&
    gLk1.hasHaste (gLk1.object! lkVId) &&
    !gLk1.hasLivingMetal (gLk1.object! lkVId)
  let chOk :=
    gCh0.isCreature (gCh0.object! chVId) &&
    !gCh0.hasLivingMetal (gCh0.object! chVId)
  let artLossOk :=
    !gArtLossP1.isCreature (gArtLossP1.object! artLossVId) &&
    !gArtLossP1.hasLivingMetal (gArtLossP1.object! artLossVId)
  ddOk && lkOk && chOk && artLossOk

-- 5b-ii. CR 613.1d / 613.1f / 613.6 Layer 6 grants (global, Aura, Equipment, Emblem, temporary,
-- `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup CR 702.165):
-- grant `Keyword.livingMetal` in Layer 6 WITHOUT retroactively applying in Layer 4!
#guard
  let gGl := addPermanent (addPermanent lmMain lmGlobalLord ⟨0⟩ ⟨0⟩) lmPlainVehicle ⟨0⟩ ⟨0⟩
  let glVId := (namedPermanent gGl "Plain Wagon Living Metal Test").id
  let gAu0 := addPermanent lmMain lmPlainVehicle ⟨0⟩ ⟨0⟩
  let auVId := (namedPermanent gAu0 "Plain Wagon Living Metal Test").id
  let gAu1 := addAttachedAura gAu0 lmAuraGrant (gAu0.object! auVId) ⟨0⟩ ⟨0⟩
  let gEq0 := addPermanent (addPermanent lmMain lmVanilla22 ⟨0⟩ ⟨0⟩) lmEquipmentGrant ⟨0⟩ ⟨0⟩
  let eqBearId := (namedPermanent gEq0 "Vanilla Bear Living Metal Test").id
  let eqHId := (namedPermanent gEq0 "Allspark Harness Living Metal Test").id
  let gEq1 := gEq0.attachSourceTo (gEq0.object! eqHId) (gEq0.object! eqBearId)
  let lmEmblem : CardDef :=
    { name := "Living Metal Emblem"
      staticAbilities := #[.continuous none
        { zones := .battlefield, pred := .all #[.hasType .artifact, .controlledBy .you] }
        (.grantKeywords #[Keyword.livingMetal])] }
  let gEmb0 := insertObject (addPermanent lmMain lmPlainVehicle ⟨0⟩ ⟨0⟩) lmEmblem ⟨0⟩ .command (some ⟨0⟩)
  let embVId := (namedPermanent gEmb0 "Plain Wagon Living Metal Test").id
  let gTmp0 := addToHand (lmEveryColor (addPermanent lmMain lmPlainVehicle ⟨0⟩ ⟨0⟩) ⟨0⟩ 4) lmTempGrant ⟨0⟩
  let tmpVId := (namedPermanent gTmp0 "Plain Wagon Living Metal Test").id
  let tmpSp := (handCardNamed gTmp0 ⟨0⟩ "Spark Surge Living Metal Test").id
  let gTmp1 := Idle.settle (mustApply (mustApply (mustApply gTmp0 ⟨0⟩ (.cast tmpSp)) ⟨0⟩ (.target (.permanent tmpVId))) ⟨0⟩ .pay) 20
  let gMsBase := addToHand (addPermanent lmMain lmMaxSpeedCard ⟨0⟩ ⟨0⟩) lmMaxSpeedCard ⟨0⟩
  let gMs3 := gMsBase.record (GameEvent.speedSet gMsBase.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gMs0 := gMsBase.record (GameEvent.speedSet gMsBase.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let msBfId := (namedPermanent gMs0 "Overdrive Chassis Living Metal Test").id
  let msHandId := (handCardNamed gMs0 ⟨0⟩ "Overdrive Chassis Living Metal Test").id
  let gSol0 := addPermanent (addPermanent lmMain lmSolvedCase ⟨0⟩ ⟨0⟩) lmPlainVehicle ⟨0⟩ ⟨0⟩
  let solCaseId := (namedPermanent gSol0 "Case of the Living Chassis Test").id
  let solVId := (namedPermanent gSol0 "Plain Wagon Living Metal Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let gInf0 := addPermanent lmMain lmInfinityCard ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Matrix Core Living Metal Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let gBk0 := addToHand (lmEveryColor (addPermanent lmMain lmVanilla22 ⟨0⟩ ⟨0⟩) ⟨0⟩ 6) lmBackupCard ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Living Metal Test").id
  let bkSp := (handCardNamed gBk0 ⟨0⟩ "Spark Mentor Living Metal Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkSp)) ⟨0⟩ .pay
  let gBkEtb := mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkDone :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkEtb 20
  gGl.hasLivingMetal (gGl.object! glVId) && !gGl.isCreature (gGl.object! glVId) &&
  gAu1.hasLivingMetal (gAu1.object! auVId) && !gAu1.isCreature (gAu1.object! auVId) &&
  gEq1.hasLivingMetal (gEq1.object! eqBearId) &&
  gEmb0.hasLivingMetal (gEmb0.object! embVId) && !gEmb0.isCreature (gEmb0.object! embVId) &&
  gTmp1.hasLivingMetal (gTmp1.object! tmpVId) && !gTmp1.isCreature (gTmp1.object! tmpVId) &&
  !gMs3.hasLivingMetal (gMs3.object! msBfId) &&
  gMs0.hasLivingMetal (gMs0.object! msBfId) &&
  !gMs0.hasLivingMetal (gMs0.object! msHandId) &&
  !gSol0.hasLivingMetal (gSol0.object! solVId) &&
  gSol1.hasLivingMetal (gSol1.object! solVId) &&
  !gInf0.hasLivingMetal (gInf0.object! infId) &&
  gInf1.hasLivingMetal (gInf1.object! infId) &&
  gBkDone.hasLivingMetal (gBkDone.object! bkBearId)

-- 5b-iii. CR 113.2c redundancy, CR 613.8 Layer 6 dependency, & keyword predicates (battlefield & graveyard)
#guard
  let gSingle := addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩
  let sId := (namedPermanent gSingle "Autobot Truck Living Metal Test").id
  let gMerged := gSingle.createEffect
    (.layered (.objects #[sId]) (.abilities { keywords := #[Keyword.livingMetal] } .none) .untilEndOfTurn)
  let gDup := addPermanent lmMain lmDuplicate ⟨0⟩ ⟨0⟩
  let dupId := (namedPermanent gDup "Twin Core Living Metal Test").id
  let gDupLost := gDup.createEffect
    (.layered (.objects #[dupId]) (.abilities {} (.loseKeywords #[Keyword.livingMetal])) .untilEndOfTurn)
  let dedupCard := lmTruck.withKeyword Keyword.livingMetal
  let gDepA := addPermanent (addPermanent (addPermanent lmMain lmPredicateDepFlying ⟨0⟩ ⟨0⟩) lmVanilla22 ⟨0⟩ ⟨0⟩) lmCreatureLord ⟨0⟩ ⟨0⟩
  let depBearA := (namedPermanent gDepA "Vanilla Bear Living Metal Test").id
  let gDepB := addPermanent (addPermanent (addPermanent lmMain lmCreatureLord ⟨0⟩ ⟨0⟩) lmVanilla22 ⟨0⟩ ⟨0⟩) lmPredicateDepFlying ⟨0⟩ ⟨0⟩
  let depBearB := (namedPermanent gDepB "Vanilla Bear Living Metal Test").id
  let gPr0 := insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent lmMain lmPredicateBuff ⟨0⟩ ⟨0⟩) lmWithoutCantBlock ⟨0⟩ ⟨0⟩) lmTruck ⟨0⟩ ⟨0⟩) lmVanilla22 ⟨1⟩ ⟨1⟩) lmArtifactCreature ⟨1⟩ ⟨1⟩)
    lmTruck ⟨0⟩ (.graveyard ⟨0⟩)
  let prAtk := (namedPermanent gPr0 "Autobot Truck Living Metal Test").id
  let prVan := (namedPermanent gPr0 "Vanilla Bear Living Metal Test").id
  let prLmBlk := (namedPermanent gPr0 "Living Automaton Living Metal Test").id
  let gPrBlk := lmAttackIntoBlockers gPr0 #[prAtk]
  let gyLmMatches :=
    EvalExpr.evalObjects gPr0 { controller := ⟨0⟩ }
      (.inZones .yourGraveyard (.hasKeyword (.simple (.mechanic .livingMetal))))
  KeywordAbility.countSimple (gMerged.currentKeywords (gMerged.object! sId)) (.mechanic .livingMetal) == 1 &&
  !gDupLost.hasLivingMetal (gDupLost.object! dupId) &&
  KeywordAbility.countSimple dedupCard.keywords (.mechanic .livingMetal) == 1 &&
  gDepA.hasFlying (gDepA.object! depBearA) &&
  gDepB.hasFlying (gDepB.object! depBearB) &&
  gPr0.power (gPr0.object! prAtk) == 5 && gPr0.toughness (gPr0.object! prAtk) == 4 &&
  !gPrBlk.canBlock (gPrBlk.object! prVan) (gPrBlk.object! prAtk) &&
  gPrBlk.canBlock (gPrBlk.object! prLmBlk) (gPrBlk.object! prAtk) &&
  gyLmMatches.size == 1

-- 5c. 3-player FFA turn isolation, Two-Headed Giant shared team turn (CR 810.2 / 805.4a),
-- and `Game.replayEvents` determinism
#guard
  -- (i) 3-player FFA: P0's Living metal Vehicle is a creature ONLY on P0's turn, NOT on P1's or P2's!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let p3A := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents p3A
  let p3B := opps3[0]!.id
  let p3C := opps3[1]!.id
  let g3WithV := addPermanent g3p0 lmTruck p3A p3A
  let v3Id := (namedPermanent g3WithV "Autobot Truck Living Metal Test").id
  let g3TurnB := lmNextMainOf g3WithV p3B
  let g3TurnC := lmNextMainOf g3TurnB p3C
  let g3TurnA2 := lmNextMainOf g3TurnC p3A
  let ffaOk :=
    g3WithV.isCreature (g3WithV.object! v3Id) &&
    !g3TurnB.isCreature (g3TurnB.object! v3Id) &&
    !g3TurnC.isCreature (g3TurnC.object! v3Id) &&
    g3TurnA2.isCreature (g3TurnA2.object! v3Id)
  -- (ii) Two-Headed Giant (CR 810.2 / 805.4a): a team shares a turn, so during Team A's turn
  -- BOTH teammates' Living metal Vehicles are artifact creatures while Team B's are NOT, and
  -- during Team B's turn BOTH Team B teammates' Living metal Vehicles are artifact creatures
  -- while NEITHER Team A teammate's Vehicle is a creature!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let a0 := g2h0.activePlayer
  let a1 := (g2h0.livingPlayers.find? fun pl => pl.id != a0 && g2h0.areTeammates a0 pl.id).get!.id
  let teamB := g2h0.livingPlayers.filter fun pl => pl.id != a0 && !g2h0.areTeammates a0 pl.id
  let b0 := teamB[0]!.id
  let b1 := teamB[1]!.id
  let g2hA :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent g2h0 lmTruck a0 a0)
          lmTruckBare a1 a1)
        lmHasteVehicle b0 b0)
      lmFlashVehicle b1 b1
  let va0 := (namedPermanent g2hA "Autobot Truck Living Metal Test").id
  let va1 := (namedPermanent g2hA "Autobot Truck Bare Living Metal Test").id
  let vb0 := (namedPermanent g2hA "Turbo Racer Living Metal Test").id
  let vb1 := (namedPermanent g2hA "Ambush Jet Living Metal Test").id
  let g2hB := lmNextMainOf g2hA b0
  let twoHgOk :=
    -- Team A's turn: both Team A Vehicles are artifact creatures; neither Team B Vehicle is a creature!
    g2hA.isCreature (g2hA.object! va0) &&
    g2hA.isCreature (g2hA.object! va1) &&
    !g2hA.isCreature (g2hA.object! vb0) &&
    !g2hA.isCreature (g2hA.object! vb1) &&
    -- Team B's turn: both Team B Vehicles are artifact creatures; neither Team A Vehicle is a creature!
    !g2hB.isCreature (g2hB.object! va0) &&
    !g2hB.isCreature (g2hB.object! va1) &&
    g2hB.isCreature (g2hB.object! vb0) &&
    g2hB.isCreature (g2hB.object! vb1)
  -- (iii) `Game.replayEvents` determinism across attack, turn transition, and Crew block
  let gRep0 := addPermanent (addPermanent (addPermanent (addPermanent lmMain lmTruck ⟨0⟩ ⟨0⟩) lmCrewVehicle ⟨0⟩ ⟨0⟩) lmVanilla22 ⟨0⟩ ⟨0⟩) lmVanilla33 ⟨1⟩ ⟨1⟩
  let rAtkId := (namedPermanent gRep0 "Autobot Truck Living Metal Test").id
  let rCrewVId := (namedPermanent gRep0 "Armored Rig Living Metal Test").id
  let rPilot := (namedPermanent gRep0 "Vanilla Bear Living Metal Test").id
  let rOppAtk := (namedPermanent gRep0 "Vanilla Centaur Living Metal Test").id
  let gRep1 := lmFinishCombat (lmAttackIntoBlockers gRep0 #[rAtkId]) #[]
  let gRep2 := lmNextMainOf gRep1 ⟨1⟩
  let gRepDa := mustApply (skipToPending gRep2 .declareAttackers 40) ⟨1⟩ (.declareAttackers #[rOppAtk] (defender := some ⟨0⟩))
  let gRepCrewed := Idle.settle (mustApply (mustApply (mustApply gRepDa ⟨1⟩ .pass) ⟨0⟩ (.activate rCrewVId 0)) ⟨0⟩ (.choosePermanents #[rPilot])) 20
  let gRepEnd := lmFinishCombat (skipToPending gRepCrewed .declareBlockers 40) #[(rCrewVId, rOppAtk)]
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    (replayed.player ⟨1⟩).life == 16 &&
    onBattlefield replayed "Armored Rig Living Metal Test" &&
    !onBattlefield replayed "Vanilla Centaur Living Metal Test"
  ffaOk && twoHgOk && replayOk

end Mtg.Engine.Tests
