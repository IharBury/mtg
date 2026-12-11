import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Job Select (CR 702.182)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.182 (`702.182a`):
- Parser, AST, `MechanicKeyword.jobSelect`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.hasJobSelect`, `KeywordAbility.expand`, `KeywordAbility.displayOrder`,
  `TokenSpec.jobSelectHero`, `HasTextChange` identity, negative invalid/parameterized parse
  guards, and `renderFullOracle` structural `BEq CardDef` round-trips across standalone,
  inline, duplicate, static/tribal/temporary/mass grant, Equipment/Aura, token, mechanic-label
  (`Max speed —`, `Solved —`, `∞ —`), Backup, keyword-predicate (`with` / `without job select`),
  `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.182a core ETB trigger semantics: casting and direct-to-battlefield entry trigger
  onto the stack with a priority window before token creation, creating an exact `1/1`
  colorless Hero creature token (`isToken = true`, `name = "Hero"`, `types = #[.creature]`,
  `subtypes = #[.hero]`, `colors = ColorSet.empty`, `manaValue = 0`, untapped, summoning sick)
  and immediately attaching the Equipment to it; Equipment static buffs/subtypes/haste apply
  immediately; re-equipping leaves the `1/1` Hero alive; mid-resolution CR 704.3 SBA safety
  under static `-1 / -1` when the Equipment grants toughness vs. CR 704.5f death without toughness;
  CR 115.10a non-targeting bypasses Shroud/Hexproof; CR 702.16d / 701.3b protection blocks
  attachment while still creating the Hero token; non-battlefield cast-countered/discard/mill
  events do NOT trigger Job select
- Mid-stack resolution & CR 113.7a / 301.5c–d / 400.7 / 609.3 / 700.7 / 701.3b / 702.26b edge
  cases: Equipment destroyed/bounced/exiled before resolution still creates the Hero token;
  blinked Equipment creates a new object (CR 400.7) so the old trigger creates a Hero without
  attaching while the new trigger attaches to its own Hero; phased-out Equipment (CR 702.26b);
  ability loss mid-stack (CR 113.7a); opponent stealing Equipment mid-stack (CR 301.5d / 701.3a:
  original controller creates the Hero and the opponent-controlled Equipment still attaches);
  animated creature-Equipment (CR 301.5c) and non-Equipment permanents (CR 700.7) still create
  the Hero without attaching; losing Equipment subtype mid-stack; re-attaching from an existing
  creature when a second trigger resolves
- CR 113.2c cumulative multiple instances: printed duplicate `Job select`, printed + static
  grant, dual static grants, *Stifle* countering one trigger while the other resolves, and
  token/creature ETB watcher counts
- CR 616.1 token-creation replacements & CR 301.5c / 701.3a–b legal-host attachment pool
  filtering: token doubler (*Anointed Procession*) creates two Heroes and prompts interactive
  `Pending.chooseObjects` selection; extra noncreature Food token replacement (*Peregrin Took*
  wording) filters out the illegal Food and attaches directly to the Hero with zero spurious
  prompt; token doubler with an animated creature-Equipment or protection-from-artifacts Heroes
  produces zero spurious prompt; token-type replacement (*Divine Visitation*-style) attaches to
  the replaced creature token; non-commuting CR 616.1 doubler + extra-Food replacement pauses
  for ordering and then offers ONLY the legal Hero creatures for attachment
- CR 613 Layers 1a, 3, and 6 & face-down masking (CR 708.2a / 708.8): clones/copies (CR 707.2),
  Layer 3 text-change immunity (CR 612.2), Layer 6 grants (static Equipment grant, Aura, Emblem,
  `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup), Layer 6
  removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps, CR 101.2
  `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, `"with"`/`"without job select"` predicates
  (battlefield & graveyard), and Morph/Manifest face-down masking
- CR 603.2d trigger doubling (artifact/permanent ETB doubler doubles Job select; attack-trigger-only
  doubler does not; artifact-and-creature ETB suppressor suppresses it), 3-player FFA multiplayer
  (incl. CR 800.4a controller departure), Two-Headed Giant per-head control isolation (CR 810.5),
  and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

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

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def jsStackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Cast a non-targeted spell from `caster`'s hand, pay its cost, and resolve the spell onto the
battlefield, stopping with any resulting ETB triggers sitting on the stack. -/
private def jsCastToEtbStack (g : Game) (caster : PlayerId) (cardId : ObjectId) : Game :=
  let g1 := mustApply (mustApply g caster (.cast cardId)) caster .pay
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass
  jsStackWaitingTriggers g2

/-- Put `c` directly onto the battlefield under `ctrl` via a resolution move (without casting),
stopping with any ETB triggers sitting on the stack. -/
private def jsPutToBattlefieldEtbStack (g : Game) (c : CardDef) (ctrl : PlayerId) : Game × ObjectId :=
  let g0 := addToHand g c ctrl
  let cid := (handCardNamed g0 ctrl c.name).id
  let g1 := g0.applyAbilityEffect ctrl
    { body := .moveZone (.inZones .yourHand (.sameAs .this)) (.battlefield .controller) .put {} }
    #[] (some cid)
  let g2 := jsStackWaitingTriggers (g1.receivePriority g1.activePlayer)
  let pid := (g2.battlefield.filter (fun o => g2.name o == c.name && g2.controlledBy o ctrl)).back?.map (·.id)
    |>.getD cid
  (g2, pid)

/-- All live Hero creature tokens on the battlefield controlled by `p`. -/
private def jsHeroTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .hero

/-- All live Food tokens on the battlefield controlled by `p`. -/
private def jsFoodTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .food

/-- All live Treasure tokens on the battlefield controlled by `p`. -/
private def jsTreasureTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .treasure

/-- All live Angel tokens on the battlefield controlled by `p`. -/
private def jsAngelTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .angel

private def jsIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def jsIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.182a) -/

private def jsWarriorsSword : CardDef :=
  fromOracle [
    "Warrior's Sword Test", "{3}{R}", "Artifact — Equipment",
    "Job select (When this Equipment enters, create a 1/1 colorless Hero creature token, then attach this Equipment to it.)",
    "Equipped creature gets +3/+2 and is a Warrior in addition to its other types.",
    "Equip {5}"
  ]

private def jsWhiteMagesStaff : CardDef :=
  fromOracle [
    "White Mage's Staff Test", "{1}{W}", "Artifact — Equipment",
    "Job select",
    "Equipped creature gets +1/+1, has \"Whenever this creature attacks, you gain 1 life,\" and is a Cleric in addition to its other types.",
    "Equip {3}"
  ]

private def jsPlainJobEquipment : CardDef :=
  fromOracle [
    "Heroic Blade Test", "{2}", "Artifact — Equipment",
    "Job select",
    "Equipped creature gets +2/+2.",
    "Equip {2}"
  ]

private def jsZeroBuffEquipment : CardDef :=
  fromOracle [
    "Ceremonial Emblem Test", "{1}", "Artifact — Equipment",
    "Job select",
    "Equip {1}"
  ]

private def jsHasteEquipment : CardDef :=
  fromOracle [
    "Swift Boots Test", "{2}", "Artifact — Equipment",
    "Job select",
    "Equipped creature has haste.",
    "Equip {1}"
  ]

private def jsInlineFlash : CardDef :=
  fromOracle [
    "Ambush Gear Test", "{2}", "Artifact — Equipment",
    "Flash, job select",
    "Equipped creature gets +1/+0.",
    "Equip {2}"
  ]

private def jsDoublePrinted : CardDef :=
  fromOracle [
    "Twin Job Gear Test", "{3}", "Artifact — Equipment",
    "Job select",
    "Job select",
    "Equipped creature gets +1/+1.",
    "Equip {2}"
  ]

private def jsDoubleInline : CardDef :=
  fromOracle [
    "Twin Inline Gear Test", "{3}", "Artifact — Equipment",
    "Job select, job select",
    "Equip {2}"
  ]

private def jsNonEquipmentArtifact : CardDef :=
  fromOracle [
    "Relic of Heroes Test", "{2}", "Artifact",
    "Job select"
  ]

private def jsNonEquipmentCreature : CardDef :=
  fromOracle [
    "Recruiter Automaton Test", "{2}", "Artifact Creature — Construct", "2/2",
    "Job select"
  ]

private def jsPlainEquipment : CardDef :=
  fromOracle [
    "Plain Short Sword Test", "{1}", "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def jsVanillaBear : CardDef :=
  fromOracle [
    "Vanilla Bear Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def jsStaticEquipmentGrant : CardDef :=
  fromOracle [
    "Job Armory Test", "{2}{W}", "Enchantment",
    "Equipment you control have job select."
  ]

private def jsStaticArtifactGrant : CardDef :=
  fromOracle [
    "Guild Hall Test", "{3}{W}", "Enchantment",
    "Artifacts you control have job select."
  ]

private def jsTempGrantSpell : CardDef :=
  fromOracle [
    "Assign Job Test", "{W}", "Instant",
    "Target artifact gains job select until end of turn."
  ]

private def jsEquipGrant : CardDef :=
  fromOracle [
    "Mentor's Mantle Test", "{2}", "Artifact — Equipment",
    "Equipped creature has job select.",
    "Equip {1}"
  ]

private def jsAuraGrant : CardDef :=
  fromOracle [
    "Job Blessing Test", "{1}{W}", "Enchantment — Aura",
    "Enchant permanent",
    "Enchanted permanent has job select."
  ]

private def jsTokenWithJobSelect : CardDef :=
  fromOracle [
    "Forge Job Blade Test", "{2}{W}", "Sorcery",
    "Create a colorless Equipment artifact token with job select."
  ]

private def jsMaxSpeedEquip : CardDef :=
  fromOracle [
    "Speed Blade Test", "{2}", "Artifact — Equipment",
    "Max speed — Job select",
    "Equipped creature gets +2/+1.",
    "Equip {2}"
  ]

private def jsSolvedCase : CardDef :=
  fromOracle [
    "Case of the Guild Jobs Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more artifacts.",
    "Solved — Equipment you control have job select."
  ]

private def jsInfinityEquip : CardDef :=
  fromOracle [
    "Harnessed Blade Test", "{2}", "Artifact — Equipment",
    "{1}: Harness Harnessed Blade Test.",
    "∞ — Job select",
    "Equip {1}"
  ]

private def jsBackupCreature : CardDef :=
  fromOracle [
    "Job Trainer Test", "{3}{W}", "Creature — Human Advisor", "2/2",
    "Backup 1",
    "Job select"
  ]

private def jsPredBuff : CardDef :=
  fromOracle [
    "Heroic Forge Test", "{2}{W}", "Enchantment",
    "Creatures with job select get +1/+1."
  ]

private def jsPredDepIndestructible : CardDef :=
  fromOracle [
    "Guild Protection Test", "{2}{W}", "Enchantment",
    "Artifacts with job select have indestructible."
  ]

private def jsWithoutCantBlock : CardDef :=
  fromOracle [
    "Job Barrier Test", "{2}{W}", "Enchantment",
    "Creatures without job select can't block."
  ]

private def jsLoseJobSelectSpell : CardDef :=
  fromOracle [
    "Strip Job Test", "{U}", "Instant",
    "Target permanent loses job select until end of turn."
  ]

private def jsStaticLoseAllArtifacts : CardDef :=
  fromOracle [
    "Nullify Artifacts Test", "{2}{U}", "Enchantment",
    "Artifacts lose all abilities."
  ]

private def jsStaticLoseJobSelect : CardDef :=
  fromOracle [
    "Ban Jobs Test", "{2}{W}", "Enchantment",
    "Equipment lose job select."
  ]

private def jsCantHaveJobSelect : CardDef :=
  fromOracle [
    "Job Embargo Test", "{2}{W}", "Enchantment",
    "Artifacts your opponents control can't have job select."
  ]

private def jsNightOfSouls : CardDef :=
  fromOracle [
    "Cursed Miasma Test", "{2}{B}{B}", "Enchantment",
    "All creatures get -1/-1."
  ]

private def jsShroudEnchantment : CardDef :=
  fromOracle [
    "Veil of Heroes Test", "{2}{U}", "Enchantment",
    "Creatures you control have shroud."
  ]

private def jsHexproofEnchantment : CardDef :=
  fromOracle [
    "Aegis of Heroes Test", "{2}{G}", "Enchantment",
    "Creatures you control have hexproof."
  ]

private def jsHeroProtArtifacts : CardDef :=
  fromOracle [
    "Artifact Ward Test", "{2}{W}", "Enchantment",
    "Hero creatures have protection from artifacts."
  ]

private def jsHeroProtRed : CardDef :=
  fromOracle [
    "Crimson Ward Test", "{2}{W}", "Enchantment",
    "Colorless creatures have protection from red."
  ]

private def jsAnimateArtifact : CardDef :=
  fromOracle [
    "Animate Gear Test", "{1}{U}", "Instant",
    "Target artifact becomes a 4/4 artifact creature until end of turn."
  ]

private def jsShatter : CardDef :=
  fromOracle [
    "Shatter Test", "{1}{R}", "Instant",
    "Destroy target artifact."
  ]

private def jsUnsummonArtifact : CardDef :=
  fromOracle [
    "Bounce Artifact Test", "{U}", "Instant",
    "Return target artifact to its owner's hand."
  ]

private def jsBlinkArtifact : CardDef :=
  fromOracle [
    "Blink Artifact Test", "{W}", "Instant",
    "Exile target artifact you control, then return it to the battlefield under its owner's control."
  ]

private def jsPhaseOutArtifact : CardDef :=
  fromOracle [
    "Phase Artifact Test", "{U}", "Instant",
    "Target artifact phases out."
  ]

private def jsStealArtifact : CardDef :=
  fromOracle [
    "Gain Control Gear Test", "{2}{U}", "Instant",
    "Gain control of target artifact."
  ]

private def jsStifle : CardDef :=
  fromOracle [
    "Stifle Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def jsCounterspell : CardDef :=
  fromOracle [
    "Counterspell Test", "{U}{U}", "Instant",
    "Counter target spell."
  ]

private def jsMorphJobEquipment : CardDef :=
  fromOracle [
    "Hidden Blade Test", "{2}", "Artifact — Equipment",
    "Job select",
    "Equipped creature gets +2/+2.",
    "Equip {2}",
    "Morph {1}"
  ]

private def jsSculptingSteel : CardDef :=
  fromOracle [
    "Sculpting Steel Test", "{3}", "Artifact",
    "You may have Sculpting Steel Test enter as a copy of any artifact on the battlefield."
  ]

private def jsTokenDoubler : CardDef :=
  fromOracle [
    "Anointed Procession Test", "{3}{W}", "Enchantment",
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead."
  ]

private def jsExtraFoodRepl : CardDef :=
  fromOracle [
    "Extra Food Token Test", "{2}{G}", "Enchantment",
    "If you would create one or more tokens, instead create those tokens plus an additional Food token."
  ]

private def jsAngelRepl : CardDef :=
  fromOracle [
    "Divine Mirror Test", "{3}{W}{W}", "Enchantment",
    "If one or more tokens would be created under your control, that many 4/4 white Angel creature tokens with flying and vigilance are created instead."
  ]

private def jsAllToTreasureRepl : CardDef :=
  fromOracle [
    "Gilded Mirror Test", "{3}{R}", "Enchantment",
    "If one or more tokens would be created under your control, that many Treasure tokens are created instead."
  ]

private def jsHeroWatcher : CardDef :=
  fromOracle [
    "Hero Welcome Test", "{1}{W}", "Enchantment",
    "Whenever a Hero you control enters, you gain 1 life."
  ]

private def jsPanharmonicon : CardDef :=
  fromOracle [
    "Panharmonicon Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def jsAttackDoubler : CardDef :=
  fromOracle [
    "Attack Doubler Test", "{3}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def jsEtbSuppressor : CardDef :=
  fromOracle [
    "Hush Orb Test", "{2}", "Artifact",
    "Artifacts and creatures entering the battlefield don't cause abilities to trigger."
  ]

-- 1a. AST identity, parsing, tag round-trip, cumulative (CR 113.2c / 702.182a),
-- displayOrder, TokenSpec.jobSelectHero, KeywordAbility.expand, HasTextChange, and negative guards
#guard
  let tag := KeywordTag.simple (.mechanic .jobSelect)
  MechanicKeyword.ofName? "job select" == some .jobSelect &&
  MechanicKeyword.jobSelect.oracleName == "job select" &&
  MechanicKeyword.jobSelect.isCumulative &&
  MechanicKeyword.jobSelect.displayOffset == 25 &&
  SimpleKeyword.ofName? "job select" == some (.mechanic .jobSelect) &&
  SimpleKeyword.ofName? "JOB SELECT" == some (.mechanic .jobSelect) &&
  KeywordAbility.ofSimpleName? "job select" == some Keyword.jobSelect &&
  KeywordTag.ofOracle? "job select" == some tag &&
  KeywordTag.ofOracle? "Job Select" == some tag &&
  Keyword.jobSelect.isCumulative &&
  KeywordAbility.hasJobSelect #[Keyword.jobSelect] &&
  !KeywordAbility.hasJobSelect #[Keyword.flying] &&
  Keyword.jobSelect.matchesTag tag &&
  !Keyword.jobSelect.matchesTag (.simple .flying) &&
  Keyword.jobSelect.displayOrder == 132 &&
  Keyword.jobSelect.displayOrder > (KeywordAbility.companion .noDuplicateManaSymbols).displayOrder &&
  -- HasTextChange identity (CR 612.2)
  HasTextChange.applyTextChanges #[.replaceColorWord .white .blue] Keyword.jobSelect == Keyword.jobSelect &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .hero .goblin] Keyword.jobSelect == Keyword.jobSelect &&
  -- Pure CR 702.182a expansion check
  (let exp := KeywordAbility.expand Keyword.jobSelect
   exp.triggeredAbilities.size == 1 &&
   exp.staticAbilities.isEmpty &&
   exp.activatedAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.additionalCosts.isEmpty &&
   exp.alternativeCosts.isEmpty) &&
  -- Exact TokenSpec.jobSelectHero characteristics (1/1 colorless Hero creature token)
  (match TokenSpec.jobSelectHero with
   | .custom s =>
     s.name?.isNone &&
     s.supertypes.isEmpty &&
     s.types == #[.creature] &&
     s.subtypes == #[.hero] &&
     s.colors == ColorSet.empty &&
     s.power? == some (.const 1) &&
     s.toughness? == some (.const 1) &&
     s.keywords.isEmpty &&
     s.abilities.isEmpty
   | _ => false) &&
  -- Negative parse guards: parameterized or malformed strings must NOT parse as Job select
  Parser.parseKeywordAbility "job select 1" == none &&
  Parser.parseKeywordAbility "job select {1}" == none &&
  Parser.parseKeywordAbility "job" == none &&
  Parser.parseKeywordAbility "job selection" == none &&
  jsIsErr (parseOracleCard "Bad Job Test\n{2}\nArtifact — Equipment\nJob select 2")

-- 1b. Canonical `ToOracle` structural `BEq CardDef` round-trips across all Oracle forms
#guard
  jsWarriorsSword.hasSimpleKeyword (.mechanic .jobSelect) &&
  jsWhiteMagesStaff.hasSimpleKeyword (.mechanic .jobSelect) &&
  jsInlineFlash.hasSimpleKeyword .flash &&
  jsInlineFlash.hasSimpleKeyword (.mechanic .jobSelect) &&
  KeywordAbility.countSimple jsDoublePrinted.keywords (.mechanic .jobSelect) == 2 &&
  KeywordAbility.countSimple jsDoubleInline.keywords (.mechanic .jobSelect) == 2 &&
  jsRoundtripOk jsWarriorsSword &&
  jsRoundtripOk jsWhiteMagesStaff &&
  jsRoundtripOk jsPlainJobEquipment &&
  jsRoundtripOk jsZeroBuffEquipment &&
  jsRoundtripOk jsHasteEquipment &&
  jsRoundtripOk jsInlineFlash &&
  jsRoundtripOk jsDoublePrinted &&
  jsRoundtripOk jsDoubleInline &&
  jsRoundtripOk jsNonEquipmentArtifact &&
  jsRoundtripOk jsNonEquipmentCreature &&
  jsRoundtripOk jsStaticEquipmentGrant &&
  jsRoundtripOk jsStaticArtifactGrant &&
  jsRoundtripOk jsTempGrantSpell &&
  jsRoundtripOk jsEquipGrant &&
  jsRoundtripOk jsAuraGrant &&
  jsRoundtripOk jsTokenWithJobSelect &&
  jsRoundtripOk jsMaxSpeedEquip &&
  jsRoundtripOk jsSolvedCase &&
  jsRoundtripOk jsInfinityEquip &&
  jsRoundtripOk jsBackupCreature &&
  jsRoundtripOk jsPredBuff &&
  jsRoundtripOk jsPredDepIndestructible &&
  jsRoundtripOk jsWithoutCantBlock &&
  jsRoundtripOk jsLoseJobSelectSpell &&
  jsRoundtripOk jsStaticLoseJobSelect &&
  jsRoundtripOk jsCantHaveJobSelect &&
  jsIsOk (parseOracleCard jsWarriorsSword.renderFullOracle)

/-! ### 2. CR 702.182a Core ETB Semantics, Token Characteristics, Re-Equip & SBA/Protection -/

-- 2a. Casting Warrior's Sword: enters unattached with Job select on the stack (priority window),
-- resolves to create a 1/1 colorless Hero creature token and immediately attach Warrior's Sword
-- (making the Hero a 4/3 colorless Hero Warrior); re-equipping later leaves the 1/1 Hero alive!
#guard
  let g0 := addToHand (addPermanent (jsEveryColor jsMain ⟨0⟩ 10) jsVanillaBear ⟨0⟩ ⟨0⟩) jsWarriorsSword ⟨0⟩
  let swordCardId := (handCardNamed g0 ⟨0⟩ "Warrior's Sword Test").id
  let bearId := (namedPermanent g0 "Vanilla Bear Test").id
  let gStack := jsCastToEtbStack g0 ⟨0⟩ swordCardId
  let swordPerm := namedPermanent gStack "Warrior's Sword Test"
  let beforeResOk :=
    gStack.stack.size == 1 &&
    (jsHeroTokensOf gStack ⟨0⟩).isEmpty &&
    swordPerm.attachedTo.isNone
  let gDone := Idle.settle gStack 20
  let heroes := jsHeroTokensOf gDone ⟨0⟩
  let swordAfter := namedPermanent gDone "Warrior's Sword Test"
  let afterResOk :=
    match heroes[0]? with
    | some hero =>
      heroes.size == 1 &&
      hero.printed.isToken &&
      hero.name == "Hero" &&
      gDone.types hero == #[.creature] &&
      gDone.hasSubtype hero .hero &&
      gDone.hasSubtype hero .warrior &&
      gDone.colors hero == ColorSet.empty &&
      gDone.objectManaValue hero == 0 &&
      !hero.status.tapped &&
      hero.status.summoningSick &&
      gDone.power hero == 4 &&
      gDone.toughness hero == 3 &&
      swordAfter.attachedTo == some hero.id
    | none => false
  -- Re-equip Warrior's Sword to Vanilla Bear -> Hero remains alive as a 1/1 colorless Hero (not Warrior)!
  let gReEquip := Idle.settle
    (mustApply (mustApply (mustApply gDone ⟨0⟩ (.activate swordAfter.id 0)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) 20
  let reEquipOk :=
    match (jsHeroTokensOf gReEquip ⟨0⟩)[0]? with
    | some hero =>
      let swordMoved := namedPermanent gReEquip "Warrior's Sword Test"
      let bear := namedPermanent gReEquip "Vanilla Bear Test"
      swordMoved.attachedTo == some bearId &&
      gReEquip.power bear == 5 &&
      gReEquip.toughness bear == 4 &&
      gReEquip.power hero == 1 &&
      gReEquip.toughness hero == 1 &&
      gReEquip.hasSubtype hero .hero &&
      !gReEquip.hasSubtype hero .warrior
    | none => false
  beforeResOk && afterResOk && reEquipOk

-- 2b. White Mage's Staff (grants +1/+1, Cleric subtype, and attack life-gain trigger),
-- direct put-onto-battlefield entry (without casting, CR 603.6a), and Haste Equipment enabling
-- immediate attack on the entering turn!
#guard
  let (gStaffStack, staffId) := jsPutToBattlefieldEtbStack (jsEveryColor jsMain ⟨0⟩ 6) jsWhiteMagesStaff ⟨0⟩
  let gStaffDone := Idle.settle gStaffStack 20
  let directPutOk :=
    gStaffStack.stack.size == 1 &&
    match (jsHeroTokensOf gStaffDone ⟨0⟩)[0]? with
    | some hero =>
      (gStaffDone.object! staffId).attachedTo == some hero.id &&
      gStaffDone.power hero == 2 &&
      gStaffDone.toughness hero == 2 &&
      gStaffDone.hasSubtype hero .hero &&
      gStaffDone.hasSubtype hero .cleric &&
      gStaffDone.colors hero == ColorSet.empty &&
      !gStaffDone.canAttack hero
    | none => false
  -- Swift Boots grants haste -> Hero token can attack immediately despite entering this turn!
  let (gHasteStack, hasteEqId) := jsPutToBattlefieldEtbStack jsMain jsHasteEquipment ⟨0⟩
  let gHasteDone := Idle.settle gHasteStack 20
  let hasteOk :=
    match (jsHeroTokensOf gHasteDone ⟨0⟩)[0]? with
    | some hero =>
      (gHasteDone.object! hasteEqId).attachedTo == some hero.id &&
      gHasteDone.hasHaste hero &&
      gHasteDone.canAttack hero
    | none => false
  directPutOk && hasteOk

-- 2c. CR 704.3 mid-resolution SBA safety under static -1/-1:
-- (i) Heroic Blade (+2/+2) attaches BEFORE SBAs check -> 1/1 - 1/1 + 2/2 = 2/2 Hero SURVIVES!
-- (ii) Ceremonial Emblem (+0/+0) leaves Hero at 0/0 when SBAs run -> Hero dies to CR 704.5f!
#guard
  let gMiasma := addPermanent jsMain jsNightOfSouls ⟨1⟩ ⟨1⟩
  let (gSurvStack, survEqId) := jsPutToBattlefieldEtbStack gMiasma jsPlainJobEquipment ⟨0⟩
  let gSurvDone := Idle.settle gSurvStack 20
  let survivesWithBuffOk :=
    match (jsHeroTokensOf gSurvDone ⟨0⟩)[0]? with
    | some hero =>
      (gSurvDone.object! survEqId).attachedTo == some hero.id &&
      gSurvDone.power hero == 2 &&
      gSurvDone.toughness hero == 2
    | none => false
  let (gDieStack, dieEqId) := jsPutToBattlefieldEtbStack gMiasma jsZeroBuffEquipment ⟨0⟩
  let gDieDone := Idle.settle gDieStack 20
  let diesWithoutBuffOk :=
    (jsHeroTokensOf gDieDone ⟨0⟩).isEmpty &&
    (gDieDone.object! dieEqId).attachedTo.isNone
  survivesWithBuffOk && diesWithoutBuffOk

-- 2d. Non-targeting (CR 115.10a) bypasses Shroud & Hexproof, whereas Protection from artifacts
-- or from the Equipment's color (CR 702.16d / 701.3b) blocks attachment while still creating
-- the 1/1 colorless Hero token!
#guard
  -- Shroud does NOT block Job select attachment
  let gShr0 := addPermanent jsMain jsShroudEnchantment ⟨0⟩ ⟨0⟩
  let (gShrStack, shrEqId) := jsPutToBattlefieldEtbStack gShr0 jsPlainJobEquipment ⟨0⟩
  let gShrDone := Idle.settle gShrStack 20
  let shroudOk :=
    match (jsHeroTokensOf gShrDone ⟨0⟩)[0]? with
    | some hero => gShrDone.hasShroud hero && (gShrDone.object! shrEqId).attachedTo == some hero.id
    | none => false
  -- Hexproof does NOT block Job select attachment
  let gHex0 := addPermanent jsMain jsHexproofEnchantment ⟨0⟩ ⟨0⟩
  let (gHexStack, hexEqId) := jsPutToBattlefieldEtbStack gHex0 jsPlainJobEquipment ⟨0⟩
  let gHexDone := Idle.settle gHexStack 20
  let hexproofOk :=
    match (jsHeroTokensOf gHexDone ⟨0⟩)[0]? with
    | some hero => gHexDone.hasHexproof hero && (gHexDone.object! hexEqId).attachedTo == some hero.id
    | none => false
  -- Protection from artifacts DOES block attachment (Hero still created, Equipment stays unattached)
  let gProtArt0 := addPermanent jsMain jsHeroProtArtifacts ⟨0⟩ ⟨0⟩
  let (gProtArtStack, protArtEqId) := jsPutToBattlefieldEtbStack gProtArt0 jsPlainJobEquipment ⟨0⟩
  let gProtArtDone := Idle.settle gProtArtStack 20
  let protArtOk :=
    match (jsHeroTokensOf gProtArtDone ⟨0⟩)[0]? with
    | some hero =>
      (jsHeroTokensOf gProtArtDone ⟨0⟩).size == 1 &&
      (gProtArtDone.object! protArtEqId).attachedTo.isNone &&
      gProtArtDone.power hero == 1 &&
      gProtArtDone.toughness hero == 1
    | none => false
  -- Protection from red blocks red Warrior's Sword from attaching to colorless Hero!
  let gProtRed0 := addPermanent jsMain jsHeroProtRed ⟨0⟩ ⟨0⟩
  let (gProtRedStack, protRedEqId) := jsPutToBattlefieldEtbStack gProtRed0 jsWarriorsSword ⟨0⟩
  let gProtRedDone := Idle.settle gProtRedStack 20
  let protRedOk :=
    match (jsHeroTokensOf gProtRedDone ⟨0⟩)[0]? with
    | some hero =>
      (jsHeroTokensOf gProtRedDone ⟨0⟩).size == 1 &&
      (gProtRedDone.object! protRedEqId).attachedTo.isNone &&
      gProtRedDone.power hero == 1 &&
      gProtRedDone.toughness hero == 1
    | none => false
  shroudOk && hexproofOk && protArtOk && protRedOk

-- 2e. Non-battlefield guards: countered Equipment spell, discarded Equipment, and milled Equipment
-- never enter the battlefield and never trigger Job select (CR 603.6a).
#guard
  -- Countered spell on the stack
  let gCnt0 := addToHand (addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsPlainJobEquipment ⟨0⟩) jsCounterspell ⟨1⟩
  let eqCardId := (handCardNamed gCnt0 ⟨0⟩ "Heroic Blade Test").id
  let csCardId := (handCardNamed gCnt0 ⟨1⟩ "Counterspell Test").id
  let gCast := mustApply (mustApply gCnt0 ⟨0⟩ (.cast eqCardId)) ⟨0⟩ .pay
  let gPass0 := mustApply gCast ⟨0⟩ .pass
  let eqStackId := gPass0.stack.back!.objectId
  let gCountered := Idle.settle (mustApply (proposeTargeted gPass0 ⟨1⟩ csCardId (.card eqStackId)) ⟨1⟩ .pay) 20
  let counteredNoTrig :=
    (jsHeroTokensOf gCountered ⟨0⟩).isEmpty &&
    gCountered.battlefield.all (fun o => gCountered.name o != "Heroic Blade Test")
  -- Discarded from hand
  let gDisc0 := addToHand jsMain jsPlainJobEquipment ⟨0⟩
  let discCardId := (handCardNamed gDisc0 ⟨0⟩ "Heroic Blade Test").id
  let gDisc := Idle.settle (gDisc0.applyAbilityEffect ⟨0⟩ { body := .moveZone (.inZones .yourHand (.sameAs .this)) .graveyard .discard {} } #[] (some discCardId)) 20
  let discardNoTrig := (jsHeroTokensOf gDisc ⟨0⟩).isEmpty
  -- Milled from library
  let gMill0 := addToLibraryTop jsMain jsPlainJobEquipment ⟨0⟩
  let gMill := Idle.settle (gMill0.applyAbilityEffect ⟨0⟩ { body := .moveZone (.topOfLibrary .you (.const 1)) .graveyard .mill {} } #[] none) 20
  let millNoTrig := (jsHeroTokensOf gMill ⟨0⟩).isEmpty
  counteredNoTrig && discardNoTrig && millNoTrig

/-! ### 3. Mid-Stack Resolution & Non-Equipment / Zone-Change / Control-Change Edge Cases -/

-- 3a. Equipment destroyed, bounced, phased out, or loses all abilities while Job select is on stack:
-- in every case the 1/1 colorless Hero token IS STILL created (CR 113.7a / 609.3 / 702.26b);
-- attachment happens ONLY when the Equipment is still a phased-in noncreature Equipment on the battlefield!
#guard
  -- (i) Destroyed in response (Shatter) -> Hero still created, Equipment in graveyard
  let gDes0 := addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsShatter ⟨1⟩
  let (gDesStack, desEqId) := jsPutToBattlefieldEtbStack gDes0 jsPlainJobEquipment ⟨0⟩
  let shatId := (handCardNamed gDesStack ⟨1⟩ "Shatter Test").id
  let gDesPass := mustApply gDesStack ⟨0⟩ .pass
  let gDesDone := Idle.settle (mustApply (proposeTargeted gDesPass ⟨1⟩ shatId (.permanent desEqId)) ⟨1⟩ .pay) 20
  let destroyedOk :=
    (jsHeroTokensOf gDesDone ⟨0⟩).size == 1 &&
    (gDesDone.findObject? desEqId).isNone &&
    (gDesDone.player ⟨0⟩).graveyard.any (fun id => (gDesDone.object! id).name == "Heroic Blade Test")
  -- (ii) Bounced in response -> Hero still created, Equipment in hand
  let gBnc0 := addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsUnsummonArtifact ⟨1⟩
  let (gBncStack, bncEqId) := jsPutToBattlefieldEtbStack gBnc0 jsPlainJobEquipment ⟨0⟩
  let bncSpellId := (handCardNamed gBncStack ⟨1⟩ "Bounce Artifact Test").id
  let gBncPass := mustApply gBncStack ⟨0⟩ .pass
  let gBncDone := Idle.settle (mustApply (proposeTargeted gBncPass ⟨1⟩ bncSpellId (.permanent bncEqId)) ⟨1⟩ .pay) 20
  let bouncedOk :=
    (jsHeroTokensOf gBncDone ⟨0⟩).size == 1 &&
    (gBncDone.findObject? bncEqId).isNone &&
    (gBncDone.player ⟨0⟩).hand.any (fun id => (gBncDone.object! id).name == "Heroic Blade Test")
  -- (iii) Phased out in response (CR 702.26b) -> Hero still created, Equipment stays phased out & unattached
  let gPh0 := addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsPhaseOutArtifact ⟨1⟩
  let (gPhStack, phEqId) := jsPutToBattlefieldEtbStack gPh0 jsPlainJobEquipment ⟨0⟩
  let phSpellId := (handCardNamed gPhStack ⟨1⟩ "Phase Artifact Test").id
  let gPhPass := mustApply gPhStack ⟨0⟩ .pass
  let gPhDone := Idle.settle (mustApply (proposeTargeted gPhPass ⟨1⟩ phSpellId (.permanent phEqId)) ⟨1⟩ .pay) 20
  let phasedOutOk :=
    (jsHeroTokensOf gPhDone ⟨0⟩).size == 1 &&
    (gPhDone.object! phEqId).status.phasedOut &&
    (gPhDone.object! phEqId).attachedTo.isNone
  -- (iv) Equipment loses all abilities mid-stack (CR 113.7a) -> trigger still creates Hero & attaches!
  let (gLoseStack, loseEqId) := jsPutToBattlefieldEtbStack jsMain jsPlainJobEquipment ⟨0⟩
  let gLoseMid := gLoseStack.createEffect (.layered (.objects #[loseEqId]) (.abilities {} .all) .untilEndOfTurn)
  let gLoseDone := Idle.settle gLoseMid 20
  let loseAbMidStackOk :=
    match (jsHeroTokensOf gLoseDone ⟨0⟩)[0]? with
    | some hero => (gLoseDone.object! loseEqId).attachedTo == some hero.id
    | none => false
  destroyedOk && bouncedOk && phasedOutOk && loseAbMidStackOk

-- 3b. CR 400.7 blinked Equipment, CR 301.5d stolen Equipment, CR 301.5c animated Equipment,
-- and CR 700.7 non-Equipment permanents with Job select!
#guard
  -- (i) Blinked in response (CR 400.7): returning Equipment has a new ObjectId and triggers a new
  -- Job select (which resolves first, creating Hero #1 and attaching the new Equipment to Hero #1);
  -- then the ORIGINAL trigger resolves, creating Hero #2, and does NOT move the new Equipment off Hero #1!
  let gBlk0 := addToHand (jsEveryColor jsMain ⟨0⟩ 6) jsBlinkArtifact ⟨0⟩
  let (gBlkStack, oldEqId) := jsPutToBattlefieldEtbStack gBlk0 jsPlainJobEquipment ⟨0⟩
  let blkSpellId := (handCardNamed gBlkStack ⟨0⟩ "Blink Artifact Test").id
  let gBlkCast := mustApply (proposeTargeted gBlkStack ⟨0⟩ blkSpellId (.permanent oldEqId)) ⟨0⟩ .pay
  let gBlkDone := Idle.settle gBlkCast 30
  let newEq := namedPermanent gBlkDone "Heroic Blade Test"
  let blkHeroes := jsHeroTokensOf gBlkDone ⟨0⟩
  let blinkedOk :=
    newEq.id != oldEqId &&
    blkHeroes.size == 2 &&
    -- Attached to the first-created Hero (from the new trigger), NOT moved by the original trigger!
    newEq.attachedTo == some blkHeroes[0]!.id
  -- (ii) Opponent steals the Equipment while Job select is on the stack (CR 301.5d / 701.3a):
  -- Trigger controller (P0) still creates the 1/1 Hero under P0's control, and the Equipment
  -- (now controlled by P1) STILL attaches to P0's Hero while remaining controlled by P1!
  let gStl0 := addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsStealArtifact ⟨1⟩
  let (gStlStack, stlEqId) := jsPutToBattlefieldEtbStack gStl0 jsPlainJobEquipment ⟨0⟩
  let stlSpellId := (handCardNamed gStlStack ⟨1⟩ "Gain Control Gear Test").id
  let gStlPass := mustApply gStlStack ⟨0⟩ .pass
  let gStlDone := Idle.settle (mustApply (proposeTargeted gStlPass ⟨1⟩ stlSpellId (.permanent stlEqId)) ⟨1⟩ .pay) 20
  let stolenOk :=
    match (jsHeroTokensOf gStlDone ⟨0⟩)[0]? with
    | some hero =>
      let eq := gStlDone.object! stlEqId
      (jsHeroTokensOf gStlDone ⟨1⟩).isEmpty &&
      gStlDone.controlledBy eq ⟨1⟩ &&
      gStlDone.controlledBy hero ⟨0⟩ &&
      eq.attachedTo == some hero.id &&
      gStlDone.power hero == 3 &&
      gStlDone.toughness hero == 3
    | none => false
  -- (iii) Animated into a creature mid-stack (CR 301.5c / 701.3b): Hero still created,
  -- creature-Equipment CANNOT attach and stays unattached!
  let gAni0 := addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsAnimateArtifact ⟨1⟩
  let (gAniStack, aniEqId) := jsPutToBattlefieldEtbStack gAni0 jsPlainJobEquipment ⟨0⟩
  let aniSpellId := (handCardNamed gAniStack ⟨1⟩ "Animate Gear Test").id
  let gAniPass := mustApply gAniStack ⟨0⟩ .pass
  let gAniDone := Idle.settle (mustApply (proposeTargeted gAniPass ⟨1⟩ aniSpellId (.permanent aniEqId)) ⟨1⟩ .pay) 20
  let animatedNoAttachOk :=
    (jsHeroTokensOf gAniDone ⟨0⟩).size == 1 &&
    gAniDone.isCreature (gAniDone.object! aniEqId) &&
    (gAniDone.object! aniEqId).attachedTo.isNone
  -- (iv) Non-Equipment artifact & creature with Job select (CR 700.7 / 701.3b):
  -- both still trigger on ETB and create the 1/1 Hero token, without attaching!
  let (gNonEqArtStack, nonEqArtId) := jsPutToBattlefieldEtbStack jsMain jsNonEquipmentArtifact ⟨0⟩
  let gNonEqArtDone := Idle.settle gNonEqArtStack 20
  let (gNonEqCrStack, nonEqCrId) := jsPutToBattlefieldEtbStack jsMain jsNonEquipmentCreature ⟨0⟩
  let gNonEqCrDone := Idle.settle gNonEqCrStack 20
  let nonEquipmentOk :=
    gNonEqArtStack.stack.size == 1 &&
    (jsHeroTokensOf gNonEqArtDone ⟨0⟩).size == 1 &&
    (gNonEqArtDone.object! nonEqArtId).attachedTo.isNone &&
    gNonEqCrStack.stack.size == 1 &&
    (jsHeroTokensOf gNonEqCrDone ⟨0⟩).size == 1 &&
    (gNonEqCrDone.object! nonEqCrId).attachedTo.isNone
  -- (v) Equipment loses Equipment subtype mid-stack (CR 301.5c / 701.3b): Hero created, stays unattached!
  let (gNoSubStack, noSubEqId) := jsPutToBattlefieldEtbStack jsMain jsPlainJobEquipment ⟨0⟩
  let gNoSubMid := gNoSubStack.createEffect
    (.layered (.objects #[noSubEqId]) (.types .add #[] #[] #[] (removeSubtypes := #[.equipment])) .untilEndOfTurn)
  let gNoSubDone := Idle.settle gNoSubMid 20
  let lostSubtypeOk :=
    (jsHeroTokensOf gNoSubDone ⟨0⟩).size == 1 &&
    !gNoSubDone.isEquipment (gNoSubDone.object! noSubEqId) &&
    (gNoSubDone.object! noSubEqId).attachedTo.isNone
  blinkedOk && stolenOk && animatedNoAttachOk && nonEquipmentOk && lostSubtypeOk

/-! ### 4. CR 113.2c Cumulative Multiple Instances & *Stifle* -/

#guard
  -- (i) Printed duplicate `Job select` + `Job select` -> 2 triggers, 2 Hero tokens created in sequence;
  -- first trigger attaches to Hero #1, second trigger moves the Equipment onto Hero #2 while Hero #1 remains!
  let gDup0 := addPermanent jsMain jsHeroWatcher ⟨0⟩ ⟨0⟩
  let lifeBefore := (gDup0.player ⟨0⟩).life
  let (gDupStack, dupEqId) := jsPutToBattlefieldEtbStack gDup0 jsDoublePrinted ⟨0⟩
  let gDupDone := Idle.settle gDupStack 30
  let dupHeroes := jsHeroTokensOf gDupDone ⟨0⟩
  let dupPrintedOk :=
    gDupStack.stack.size == 2 &&
    dupHeroes.size == 2 &&
    (gDupDone.object! dupEqId).attachedTo == some dupHeroes[1]!.id &&
    gDupDone.power dupHeroes[0]! == 1 &&
    gDupDone.power dupHeroes[1]! == 2 &&
    (gDupDone.player ⟨0⟩).life == lifeBefore + 2
  -- (ii) Printed Job select + static `Equipment you control have job select` -> 2 triggers -> 2 Heroes!
  let gStat0 := addPermanent jsMain jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gStatStack, statEqId) := jsPutToBattlefieldEtbStack gStat0 jsPlainJobEquipment ⟨0⟩
  let gStatDone := Idle.settle gStatStack 30
  let printedPlusStaticOk :=
    gStatStack.stack.size == 2 &&
    (jsHeroTokensOf gStatDone ⟨0⟩).size == 2 &&
    (gStatDone.object! statEqId).attachedTo == some (jsHeroTokensOf gStatDone ⟨0⟩)[1]!.id
  -- (iii) Two static `Equipment you control have job select` on plain Equipment -> 2 triggers -> 2 Heroes!
  let gTwoStat0 := addPermanent (addPermanent jsMain jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩) jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gTwoStatStack, _) := jsPutToBattlefieldEtbStack gTwoStat0 jsPlainEquipment ⟨0⟩
  let gTwoStatDone := Idle.settle gTwoStatStack 30
  let twoStaticsOk :=
    gTwoStatStack.stack.size == 2 &&
    (jsHeroTokensOf gTwoStatDone ⟨0⟩).size == 2
  -- (iv) Stifle counters one of two Job select triggers -> exactly 1 Hero created & Equipment attached!
  let gStf0 := addToHand (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsStifle ⟨1⟩
  let (gStfStack, stfEqId) := jsPutToBattlefieldEtbStack gStf0 jsDoublePrinted ⟨0⟩
  let topTrigId := gStfStack.stack.back!.objectId
  let stifleId := (handCardNamed gStfStack ⟨1⟩ "Stifle Test").id
  let gStfPass := mustApply gStfStack ⟨0⟩ .pass
  let gStfDone := Idle.settle (mustApply (proposeTargeted gStfPass ⟨1⟩ stifleId (.card topTrigId)) ⟨1⟩ .pay) 30
  let stifleOneOk :=
    (jsHeroTokensOf gStfDone ⟨0⟩).size == 1 &&
    (gStfDone.object! stfEqId).attachedTo == some (jsHeroTokensOf gStfDone ⟨0⟩)[0]!.id
  dupPrintedOk && printedPlusStaticOk && twoStaticsOk && stifleOneOk

/-! ### 5. CR 616.1 Token-Creation Replacements & CR 301.5c / 701.3a–b Legal-Host Filtering -/

-- 5a. Token doubler (Anointed Procession) creates 2 Heroes and prompts interactive choice
-- (`Pending.resolutionChoice` / `.chooseObjects`) to choose which Hero to attach to; both choices
-- work cleanly! Also verify CR 301.5c: when the opponent steals the Equipment mid-stack while P0
-- controls the doubler, P0 creates 2 Heroes and the Equipment's controller (P1) chooses which Hero
-- the Equipment attaches to!
#guard
  let gDbl0 := addPermanent jsMain jsTokenDoubler ⟨0⟩ ⟨0⟩
  let (gDblStack, dblEqId) := jsPutToBattlefieldEtbStack gDbl0 jsPlainJobEquipment ⟨0⟩
  let gDblPaused := mustApply (mustApply gDblStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let normalDoublerOk :=
    match gDblPaused.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      let heroes := jsHeroTokensOf gDblPaused ⟨0⟩
      p == ⟨0⟩ &&
      heroes.size == 2 &&
      spec.candidates.size == 2 &&
      spec.candidates.contains heroes[0]!.id &&
      spec.candidates.contains heroes[1]!.id &&
      -- Pick Hero #1 (index 0)
      (let gPick0 := Idle.settle (mustApply gDblPaused ⟨0⟩ (.choosePermanents #[heroes[0]!.id])) 20
       (gPick0.object! dblEqId).attachedTo == some heroes[0]!.id &&
       gPick0.power heroes[0]! == 3 && gPick0.power heroes[1]! == 1) &&
      -- Pick Hero #2 (index 1)
      (let gPick1 := Idle.settle (mustApply gDblPaused ⟨0⟩ (.choosePermanents #[heroes[1]!.id])) 20
       (gPick1.object! dblEqId).attachedTo == some heroes[1]!.id &&
       gPick1.power heroes[0]! == 1 && gPick1.power heroes[1]! == 3)
    | _ => false
  -- CR 301.5c: P1 steals the Equipment mid-stack while P0 controls the token doubler ->
  -- P0 creates 2 Heroes, and P1 (Equipment's controller!) receives the attach choice!
  let gStlDbl0 := addToHand (addPermanent (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsTokenDoubler ⟨0⟩ ⟨0⟩) jsStealArtifact ⟨1⟩
  let (gStlDblStack, stlDblEqId) := jsPutToBattlefieldEtbStack gStlDbl0 jsPlainJobEquipment ⟨0⟩
  let stlSpId := (handCardNamed gStlDblStack ⟨1⟩ "Gain Control Gear Test").id
  let gStlDblPass := mustApply gStlDblStack ⟨0⟩ .pass
  let gStlDblCast := mustApply (proposeTargeted gStlDblPass ⟨1⟩ stlSpId (.permanent stlDblEqId)) ⟨1⟩ .pay
  let gStlDblResSteal := mustApply (mustApply gStlDblCast ⟨1⟩ .pass) ⟨0⟩ .pass
  let gStlDblPaused := mustApply (mustApply gStlDblResSteal ⟨0⟩ .pass) ⟨1⟩ .pass
  let stolenDoublerControllerChoosesOk :=
    match gStlDblPaused.pending with
    | .resolutionChoice chooser (.chooseObjects spec) =>
      let heroes := jsHeroTokensOf gStlDblPaused ⟨0⟩
      chooser == ⟨1⟩ &&
      heroes.size == 2 &&
      spec.candidates.size == 2 &&
      (let gFin := Idle.settle (mustApply gStlDblPaused ⟨1⟩ (.choosePermanents #[heroes[1]!.id])) 20
       gFin.controlledBy (gFin.object! stlDblEqId) ⟨1⟩ &&
       (gFin.object! stlDblEqId).attachedTo == some heroes[1]!.id &&
       gFin.power heroes[0]! == 1 &&
       gFin.power heroes[1]! == 3)
    | _ => false
  normalDoublerOk && stolenDoublerControllerChoosesOk

-- 5b. Extra noncreature Food token replacement (Peregrin Took wording) creates 1 Hero + 1 Food;
-- legal-host filtering excludes the noncreature Food (CR 301.5c / 701.3b) so the Equipment
-- attaches directly to the Hero with ZERO spurious choice prompt!
-- Also verify: doubler + animated creature-Equipment and doubler + protection-from-artifacts
-- produce ZERO spurious choice prompt when no created token is a legal attachment host!
#guard
  -- (i) Extra Food + Job select -> 1 Hero + 1 Food, NO prompt, directly attached to Hero!
  let gFd0 := addPermanent jsMain jsExtraFoodRepl ⟨0⟩ ⟨0⟩
  let (gFdStack, fdEqId) := jsPutToBattlefieldEtbStack gFd0 jsPlainJobEquipment ⟨0⟩
  let gFdAfterPass := mustApply (mustApply gFdStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let extraFoodNoPromptOk :=
    gFdAfterPass.pending == .none &&
    (jsHeroTokensOf gFdAfterPass ⟨0⟩).size == 1 &&
    (jsFoodTokensOf gFdAfterPass ⟨0⟩).size == 1 &&
    (gFdAfterPass.object! fdEqId).attachedTo == some (jsHeroTokensOf gFdAfterPass ⟨0⟩)[0]!.id
  -- (ii) Token doubler + animated Equipment -> 2 Heroes, NO prompt, Equipment unattached!
  let gAniDbl0 := addToHand (addPermanent (jsEveryColor (jsEveryColor jsMain ⟨0⟩ 6) ⟨1⟩ 6) jsTokenDoubler ⟨0⟩ ⟨0⟩) jsAnimateArtifact ⟨1⟩
  let (gAniDblStack, aniDblEqId) := jsPutToBattlefieldEtbStack gAniDbl0 jsPlainJobEquipment ⟨0⟩
  let aniSpId := (handCardNamed gAniDblStack ⟨1⟩ "Animate Gear Test").id
  let gAniDblPass := mustApply gAniDblStack ⟨0⟩ .pass
  let gAniDblCast := mustApply (proposeTargeted gAniDblPass ⟨1⟩ aniSpId (.permanent aniDblEqId)) ⟨1⟩ .pay
  -- Resolve Animate Gear (P1 retains priority after casting per CR 117.3c), then resolve Job select
  -- without pausing for any object choice
  let gAniDblResAni := mustApply (mustApply gAniDblCast ⟨1⟩ .pass) ⟨0⟩ .pass
  let gAniDblResJs := mustApply (mustApply gAniDblResAni ⟨0⟩ .pass) ⟨1⟩ .pass
  let animatedDoublerNoPromptOk :=
    gAniDblResJs.pending == .none &&
    (jsHeroTokensOf gAniDblResJs ⟨0⟩).size == 2 &&
    (gAniDblResJs.object! aniDblEqId).attachedTo.isNone
  -- (iii) Token doubler + Hero protection from artifacts -> 2 Heroes, NO prompt, Equipment unattached!
  let gProtDbl0 := addPermanent (addPermanent jsMain jsTokenDoubler ⟨0⟩ ⟨0⟩) jsHeroProtArtifacts ⟨0⟩ ⟨0⟩
  let (gProtDblStack, protDblEqId) := jsPutToBattlefieldEtbStack gProtDbl0 jsPlainJobEquipment ⟨0⟩
  let gProtDblRes := mustApply (mustApply gProtDblStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let protDoublerNoPromptOk :=
    gProtDblRes.pending == .none &&
    (jsHeroTokensOf gProtDblRes ⟨0⟩).size == 2 &&
    (gProtDblRes.object! protDblEqId).attachedTo.isNone
  extraFoodNoPromptOk && animatedDoublerNoPromptOk && protDoublerNoPromptOk

-- 5c. Token-type replacement (Divine Visitation -> 4/4 Angel gets equipped; Gilded Mirror ->
-- noncreature Treasure is created and stays unequipped), plus non-commuting CR 616.1 doubler +
-- extra Food replacement pausing for ordering and then offering ONLY the 2 legal Heroes (not Foods)!
#guard
  -- (i) Divine Visitation-style replacement -> 4/4 white Angel token created and equipped (+2/+2 -> 6/6)!
  let gAng0 := addPermanent jsMain jsAngelRepl ⟨0⟩ ⟨0⟩
  let (gAngStack, angEqId) := jsPutToBattlefieldEtbStack gAng0 jsPlainJobEquipment ⟨0⟩
  let gAngDone := Idle.settle gAngStack 20
  let angelReplOk :=
    (jsHeroTokensOf gAngDone ⟨0⟩).isEmpty &&
    match (jsAngelTokensOf gAngDone ⟨0⟩)[0]? with
    | some ang =>
      (jsAngelTokensOf gAngDone ⟨0⟩).size == 1 &&
      (gAngDone.object! angEqId).attachedTo == some ang.id &&
      gAngDone.power ang == 6 &&
      gAngDone.toughness ang == 6
    | none => false
  -- (ii) All tokens become Treasure (noncreature) -> Treasure created, Equipment stays unattached!
  let gTr0 := addPermanent jsMain jsAllToTreasureRepl ⟨0⟩ ⟨0⟩
  let (gTrStack, trEqId) := jsPutToBattlefieldEtbStack gTr0 jsPlainJobEquipment ⟨0⟩
  let gTrDone := Idle.settle gTrStack 20
  let treasureReplOk :=
    (jsHeroTokensOf gTrDone ⟨0⟩).isEmpty &&
    (jsTreasureTokensOf gTrDone ⟨0⟩).size == 1 &&
    (gTrDone.object! trEqId).attachedTo.isNone
  -- (iii) Non-commuting Doubler + Extra Food:
  --   Extra Food first -> (1 Hero + 1 Food) × 2 = 2 Heroes + 2 Foods, attach prompt lists ONLY the 2 Heroes!
  --   Doubler first -> (1 Hero × 2) + 1 Food = 2 Heroes + 1 Food, attach prompt lists ONLY the 2 Heroes!
  let gNc0 := addPermanent (addPermanent jsMain jsTokenDoubler ⟨0⟩ ⟨0⟩) jsExtraFoodRepl ⟨0⟩ ⟨0⟩
  let (gNcStack, ncEqId) := jsPutToBattlefieldEtbStack gNc0 jsPlainJobEquipment ⟨0⟩
  let gNcPaused := mustApply (mustApply gNcStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let nonCommutingOk :=
    match gNcPaused.pending with
    | .chooseReplacement p choices =>
      let dblId? := choices.find? (fun c : ReplacementId => c.kind == .tokenDoubling)
      let exId? := choices.find? (fun c : ReplacementId => c.kind == .foodAlsoCreatesTreasure)
      match exId?, dblId? with
      | some exId, some dbId =>
        let gExFirst := mustApply gNcPaused p (.chooseReplacement exId)
        let gDbFirst := mustApply gNcPaused p (.chooseReplacement dbId)
        let checkAttachChoice (gStep : Game) (expectedFoods : Nat) : Bool :=
          match gStep.pending with
          | .resolutionChoice _ (.chooseObjects spec) =>
            let hs := jsHeroTokensOf gStep ⟨0⟩
            let fs := jsFoodTokensOf gStep ⟨0⟩
            hs.size == 2 &&
            fs.size == expectedFoods &&
            spec.candidates.size == 2 &&
            spec.candidates.all (fun cid => hs.any (·.id == cid)) &&
            (let gFin := Idle.settle (mustApply gStep ⟨0⟩ (.choosePermanents #[hs[1]!.id])) 20
             (gFin.object! ncEqId).attachedTo == some hs[1]!.id)
          | _ => false
        checkAttachChoice gExFirst 2 && checkAttachChoice gDbFirst 1
      | _, _ => false
    | _ => false
  angelReplOk && treasureReplOk && nonCommutingOk

/-! ### 6. CR 613 Layers 1a, 3, and 6 & Face-Down Masking (CR 708.2a / 708.8) -/

-- 6a. Layer 1a copy (Sculpting Steel copying a Job select Equipment triggers Job select on ETB!)
-- and Layer 3 text-change immunity (CR 612.2: changing Hero -> Goblin still creates a Hero token!).
#guard
  -- (i) Sculpting Steel entering as a copy of Heroic Blade triggers Job select and attaches to its Hero!
  let gCp0 := addToHand (addPermanent (jsEveryColor jsMain ⟨0⟩ 6) jsPlainJobEquipment ⟨0⟩ ⟨0⟩) jsSculptingSteel ⟨0⟩
  let origEqId := (namedPermanent gCp0 "Heroic Blade Test").id
  let steelCardId := (handCardNamed gCp0 ⟨0⟩ "Sculpting Steel Test").id
  let gCpCast := mustApply (mustApply gCp0 ⟨0⟩ (.cast steelCardId)) ⟨0⟩ .pay
  let gCpPrompt := mustApply (mustApply gCpCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpDone : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origEqId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 30
      | none => Idle.settle gCpPrompt 30
    | _ => Idle.settle gCpPrompt 30
  let copyEq? := gCpDone.battlefield.find? fun o => o.id != origEqId && gCpDone.name o == "Heroic Blade Test"
  let copyOk :=
    match copyEq?, (jsHeroTokensOf gCpDone ⟨0⟩)[0]? with
    | some cpEq, some hero =>
      (jsHeroTokensOf gCpDone ⟨0⟩).size == 1 &&
      cpEq.attachedTo == some hero.id &&
      gCpDone.power hero == 3 &&
      gCpDone.toughness hero == 3
    | _, _ => false
  -- (ii) Token copy of a Job select Equipment (CR 707.2) also triggers Job select on ETB!
  let gTokCp0 := addPermanent jsMain jsPlainJobEquipment ⟨0⟩ ⟨0⟩
  let tokSrcId := (namedPermanent gTokCp0 "Heroic Blade Test").id
  let gTokCp1 := gTokCp0.applyAbilityEffect ⟨0⟩
    { body := .create (.tokens .you (.const 1) (.copyOf (.inZones .battlefield (.sameAs .this)) #[]) {}) }
    #[] (some tokSrcId)
  let gTokCpDone := Idle.settle (jsStackWaitingTriggers (gTokCp1.receivePriority gTokCp1.activePlayer)) 30
  let tokCopyEq? := gTokCpDone.battlefield.find? fun o => o.id != tokSrcId && o.printed.isToken && gTokCpDone.name o == "Heroic Blade Test"
  let tokenCopyOk :=
    match tokCopyEq?, (jsHeroTokensOf gTokCpDone ⟨0⟩)[0]? with
    | some tEq, some hero =>
      (jsHeroTokensOf gTokCpDone ⟨0⟩).size == 1 &&
      tEq.attachedTo == some hero.id &&
      gTokCpDone.power hero == 3 &&
      gTokCpDone.toughness hero == 3
    | _, _ => false
  -- (iii) Layer 3 Text-Change immunity (CR 612.1 / 612.2): replacing Hero -> Goblin does NOT alter Job select's Hero token!
  let (gTcStack, tcEqId) := jsPutToBattlefieldEtbStack jsMain jsPlainJobEquipment ⟨0⟩
  let gTcMid := gTcStack.createEffect (.layered (.objects #[tcEqId]) (.text (.replaceCreatureType .hero .goblin)) .untilEndOfTurn)
  let gTcDone := Idle.settle gTcMid 20
  let textChangeOk :=
    match (jsHeroTokensOf gTcDone ⟨0⟩)[0]? with
    | some hero =>
      gTcDone.hasSubtype hero .hero &&
      !gTcDone.hasSubtype hero .goblin &&
      (gTcDone.object! tcEqId).attachedTo == some hero.id
    | none => false
  copyOk && tokenCopyOk && textChangeOk

-- 6b. Layer 6 grants: static Equipment grant, Emblem grant, Max speed (incl. CR 702.178b
-- non-battlefield guard), Solved Case granting Job select to Equipment, ∞ (Infinity) harness,
-- and Backup granting the Job select keyword!
#guard
  -- (i) Emblem granting `Equipment you control have job select` triggers on plain Equipment ETB
  let emblemDef : CardDef := {
    name := "Job Select Emblem"
    types := #[]
    staticAbilities := jsStaticEquipmentGrant.staticAbilities
  }
  let gEmb0 := jsMain.createCommandObject ⟨0⟩ emblemDef
  let (gEmbStack, embEqId) := jsPutToBattlefieldEtbStack gEmb0 jsPlainEquipment ⟨0⟩
  let gEmbDone := Idle.settle gEmbStack 20
  let emblemOk :=
    gEmbStack.stack.size == 1 &&
    match (jsHeroTokensOf gEmbDone ⟨0⟩)[0]? with
    | some hero => (gEmbDone.object! embEqId).attachedTo == some hero.id
    | none => false
  -- (ii) `Max speed — Job select`: does NOT trigger at speed 3, DOES trigger at speed 4,
  -- and does NOT grant Job select while in hand (CR 702.178b)!
  let gSp3 := jsMain.record (GameEvent.speedSet jsMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gSp4 := jsMain.record (GameEvent.speedSet jsMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let (gMs3Stack, _) := jsPutToBattlefieldEtbStack gSp3 jsMaxSpeedEquip ⟨0⟩
  let (gMs4Stack, ms4EqId) := jsPutToBattlefieldEtbStack gSp4 jsMaxSpeedEquip ⟨0⟩
  let gMs4Done := Idle.settle gMs4Stack 20
  let gMsHand := addToHand gSp4 jsMaxSpeedEquip ⟨0⟩
  let msHandObj := handCardNamed gMsHand ⟨0⟩ "Speed Blade Test"
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    gMs4Stack.stack.size == 1 &&
    match (jsHeroTokensOf gMs4Done ⟨0⟩)[0]? with
    | some hero =>
      (gMs4Done.object! ms4EqId).attachedTo == some hero.id &&
      !gMsHand.hasSimpleKeyword msHandObj (.mechanic .jobSelect)
    | none => false
  -- (iii) `Solved — Equipment you control have job select`: inactive before solved, active once solved!
  let gSol0 := addPermanent jsMain jsSolvedCase ⟨0⟩ ⟨0⟩
  let solCaseId := (namedPermanent gSol0 "Case of the Guild Jobs Test").id
  let (gSolUnsolvedStack, _) := jsPutToBattlefieldEtbStack gSol0 jsPlainEquipment ⟨0⟩
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let (gSolSolvedStack, solEqId) := jsPutToBattlefieldEtbStack gSol1 jsPlainEquipment ⟨0⟩
  let gSolSolvedDone := Idle.settle gSolSolvedStack 20
  let solvedOk :=
    gSolUnsolvedStack.stack.isEmpty &&
    gSolSolvedStack.stack.size == 1 &&
    match (jsHeroTokensOf gSolSolvedDone ⟨0⟩)[0]? with
    | some hero => (gSolSolvedDone.object! solEqId).attachedTo == some hero.id
    | none => false
  -- (iv) `∞ — Job select`: unharnessed lacks keyword, harnessed has keyword
  let gInf0 := addPermanent jsMain jsInfinityEquip ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Blade Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    !gInf0.hasSimpleKeyword (gInf0.object! infId) (.mechanic .jobSelect) &&
    gInf1.hasSimpleKeyword (gInf1.object! infId) (.mechanic .jobSelect)
  -- (v) Backup 1 grants `Job select` keyword to target creature until end of turn
  let gBk0 := addPermanent (addToHand (jsEveryColor jsMain ⟨0⟩ 6) jsBackupCreature ⟨0⟩) jsVanillaBear ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Vanilla Bear Test").id
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Job Trainer Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let gBkEtb := jsStackWaitingTriggers (mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass)
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 30
    | _ => Idle.settle gBkEtb 30
  let backupOk :=
    gBkResolved.hasSimpleKeyword (gBkResolved.object! bkBearId) (.mechanic .jobSelect) &&
    -- Job Trainer itself also had Job select -> created 1 Hero token on ETB!
    (jsHeroTokensOf gBkResolved ⟨0⟩).size == 1
  emblemOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 6c. Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps,
-- CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies, and `with` / `without job select` predicates
-- (battlefield & graveyard)!
#guard
  -- (i) Entering under `Artifacts lose all abilities` or `Equipment lose job select` suppresses ETB trigger!
  let gNoAll0 := addPermanent jsMain jsStaticLoseAllArtifacts ⟨0⟩ ⟨0⟩
  let (gNoAllStack, _) := jsPutToBattlefieldEtbStack gNoAll0 jsPlainJobEquipment ⟨0⟩
  let gNoJs0 := addPermanent jsMain jsStaticLoseJobSelect ⟨0⟩ ⟨0⟩
  let (gNoJsStack, _) := jsPutToBattlefieldEtbStack gNoJs0 jsPlainJobEquipment ⟨0⟩
  let removalsSuppressOk := gNoAllStack.stack.isEmpty && gNoJsStack.stack.isEmpty
  -- (ii) CR 613.7a timestamps: lose job select THEN grant job select -> triggers; grant THEN lose -> does NOT!
  let gTsA := addPermanent (addPermanent jsMain jsStaticLoseJobSelect ⟨0⟩ ⟨0⟩) jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gTsAStack, _) := jsPutToBattlefieldEtbStack gTsA jsPlainEquipment ⟨0⟩
  let gTsB := addPermanent (addPermanent jsMain jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩) jsStaticLoseJobSelect ⟨0⟩ ⟨0⟩
  let (gTsBStack, _) := jsPutToBattlefieldEtbStack gTsB jsPlainEquipment ⟨0⟩
  let timestampsOk := gTsAStack.stack.size == 1 && gTsBStack.stack.isEmpty
  -- (iii) CR 101.2 `cantHaveKeywords`: suppresses both printed and later-granted Job select!
  let gCh0 := addPermanent (addPermanent jsMain jsCantHaveJobSelect ⟨1⟩ ⟨1⟩) jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gChStack, _) := jsPutToBattlefieldEtbStack gCh0 jsPlainJobEquipment ⟨0⟩
  let cantHaveOk := gChStack.stack.isEmpty
  -- (iv) CR 613.8 Layer 6 dependency: `Artifacts with job select have indestructible` sees
  -- `Equipment you control have job select` regardless of entry order!
  let gDepA := addPermanent (addPermanent (addPermanent jsMain jsPredDepIndestructible ⟨0⟩ ⟨0⟩)
    jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩) jsPlainEquipment ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent jsMain jsStaticEquipmentGrant ⟨0⟩ ⟨0⟩)
    jsPredDepIndestructible ⟨0⟩ ⟨0⟩) jsPlainEquipment ⟨0⟩ ⟨0⟩
  let depOk :=
    gDepA.hasIndestructible (namedPermanent gDepA "Plain Short Sword Test") &&
    gDepB.hasIndestructible (namedPermanent gDepB "Plain Short Sword Test")
  -- (v) `with job select` / `without job select` predicates + selective `loseKeywords` spell
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent (jsEveryColor jsMain ⟨0⟩ 6)
    jsPredBuff ⟨0⟩ ⟨0⟩) jsWithoutCantBlock ⟨0⟩ ⟨0⟩) jsNonEquipmentCreature ⟨1⟩ ⟨1⟩) jsVanillaBear ⟨1⟩ ⟨1⟩
  let predCr := namedPermanent gPred0 "Recruiter Automaton Test"
  let predBear := namedPermanent gPred0 "Vanilla Bear Test"
  let predBeforeOk :=
    gPred0.power predCr == 3 &&
    gPred0.power predBear == 2 &&
    gPred0.mayDeclareAsBlocker predCr &&
    !gPred0.mayDeclareAsBlocker predBear
  -- Cast `Strip Job Test` on Recruiter Automaton -> loses job select until EOT!
  let gPredHand := addToHand gPred0 jsLoseJobSelectSpell ⟨0⟩
  let stripId := (handCardNamed gPredHand ⟨0⟩ "Strip Job Test").id
  let gPredAfter := Idle.settle (mustApply (proposeTargeted gPredHand ⟨0⟩ stripId (.permanent predCr.id)) ⟨0⟩ .pay) 20
  let predAfterOk :=
    gPredAfter.power (gPredAfter.object! predCr.id) == 2 &&
    !gPredAfter.mayDeclareAsBlocker (gPredAfter.object! predCr.id)
  -- Graveyard `hasKeyword` check
  let gGy := addToGraveyard jsMain jsPlainJobEquipment ⟨0⟩
  let gyObj := gGy.object! (gGy.player ⟨0⟩).graveyard[0]!
  let gyPredOk := gGy.hasSimpleKeyword gyObj (.mechanic .jobSelect)
  removalsSuppressOk && timestampsOk && cantHaveOk && depOk && predBeforeOk && predAfterOk && gyPredOk

-- 6d. Face-down Morph masking (CR 708.2a / 708.8):
-- Casting Hidden Blade face down for {3} does NOT trigger Job select; turning it face up for {1}
-- does NOT trigger Job select either (it didn't enter the battlefield)!
#guard
  let gM0 := addToHand (jsEveryColor jsMain ⟨0⟩ 8) jsMorphJobEquipment ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Hidden Blade Test").id
  let gMCast := mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gMRes := jsStackWaitingTriggers (mustApply (mustApply gMCast ⟨0⟩ .pass) ⟨1⟩ .pass)
  let mPerm := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let faceDownNoTrig :=
    gMRes.stack.isEmpty &&
    (jsHeroTokensOf gMRes ⟨0⟩).isEmpty &&
    mPerm.isSome
  let faceUpNoTrig :=
    match mPerm with
    | some mp =>
      let gTurnUp := Idle.settle (mustApply (mustApply gMRes ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
      !(gTurnUp.object! mp.id).status.faceDown &&
      gTurnUp.hasSimpleKeyword (gTurnUp.object! mp.id) (.mechanic .jobSelect) &&
      (jsHeroTokensOf gTurnUp ⟨0⟩).isEmpty
    | none => false
  faceDownNoTrig && faceUpNoTrig

/-! ### 7. CR 603.2d Trigger Doubling, Multiplayer (3-Player FFA & 2HG), & Replay Determinism -/

#guard
  -- (i) Panharmonicon doubles Job select ETB trigger (2 triggers -> 2 Heroes, attached to Hero #2)!
  let gPan0 := addPermanent jsMain jsPanharmonicon ⟨0⟩ ⟨0⟩
  let (gPanStack, panEqId) := jsPutToBattlefieldEtbStack gPan0 jsPlainJobEquipment ⟨0⟩
  let gPanDone := Idle.settle gPanStack 30
  let panharmoniconOk :=
    gPanStack.stack.size == 2 &&
    (jsHeroTokensOf gPanDone ⟨0⟩).size == 2 &&
    (gPanDone.object! panEqId).attachedTo == some (jsHeroTokensOf gPanDone ⟨0⟩)[1]!.id
  -- (ii) Attack-trigger-only doubler does NOT double Job select (1 trigger -> 1 Hero)!
  let gAtk0 := addPermanent jsMain jsAttackDoubler ⟨0⟩ ⟨0⟩
  let (gAtkStack, _) := jsPutToBattlefieldEtbStack gAtk0 jsPlainJobEquipment ⟨0⟩
  let gAtkDone := Idle.settle gAtkStack 20
  let attackDoublerNoDoubleOk :=
    gAtkStack.stack.size == 1 &&
    (jsHeroTokensOf gAtkDone ⟨0⟩).size == 1
  -- (iii) Artifact-and-creature ETB suppressor suppresses Job select (0 triggers -> 0 Heroes)!
  let gSup0 := addPermanent jsMain jsEtbSuppressor ⟨1⟩ ⟨1⟩
  let (gSupStack, _) := jsPutToBattlefieldEtbStack gSup0 jsPlainJobEquipment ⟨0⟩
  let etbSuppressOk := gSupStack.stack.isEmpty
  -- (iv) 3-player FFA: Equipment entering under nonactive player P1 creates Hero under P1
  -- and attaches to P1's Hero; if P1 concedes while trigger is on stack (CR 800.4a), trigger
  -- is removed and no Hero is created!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let (g3pStack, eq3Id) := jsPutToBattlefieldEtbStack g3p0 jsPlainJobEquipment opp3A
  let g3pDone := Idle.settle g3pStack 20
  let threePlayerOk :=
    (jsHeroTokensOf g3pDone ap3).isEmpty &&
    match (jsHeroTokensOf g3pDone opp3A)[0]? with
    | some hero =>
      (jsHeroTokensOf g3pDone opp3A).size == 1 &&
      (g3pDone.object! eq3Id).attachedTo == some hero.id
    | none => false
  let g3pConcede := Idle.settle (mustApply g3pStack opp3A .concede) 20
  let threePlayerDepartedOk :=
    !g3pConcede.over &&
    !g3pConcede.stillInGame opp3A &&
    (jsHeroTokensOf g3pConcede opp3A).isEmpty &&
    (jsHeroTokensOf g3pConcede ap3).isEmpty
  -- (v) Two-Headed Giant (CR 810.5): Equipment entering under teammate P0 creates the 1/1 Hero
  -- strictly under P0's control (NOT teammate's control) and attaches P0's Equipment to P0's Hero!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let (g2hStack, eq2hId) := jsPutToBattlefieldEtbStack g2h0 jsPlainJobEquipment p0
  let g2hDone := Idle.settle g2hStack 20
  let twoHgOk :=
    (jsHeroTokensOf g2hDone mate).isEmpty &&
    match (jsHeroTokensOf g2hDone p0)[0]? with
    | some hero =>
      (jsHeroTokensOf g2hDone p0).size == 1 &&
      (g2hDone.object! eq2hId).attachedTo == some hero.id
    | none => false
  -- (vi) `Game.replayEvents` determinism across cast + Job select + interactive Doubling Season choice
  let gRep0 := addToHand (addPermanent (jsEveryColor jsMain ⟨0⟩ 6) jsTokenDoubler ⟨0⟩ ⟨0⟩) jsWarriorsSword ⟨0⟩
  let repCardId := (handCardNamed gRep0 ⟨0⟩ "Warrior's Sword Test").id
  let gRepStack := jsCastToEtbStack gRep0 ⟨0⟩ repCardId
  let gRepPaused := mustApply (mustApply gRepStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let repHeroes := jsHeroTokensOf gRepPaused ⟨0⟩
  let gRepEnd := Idle.settle (mustApply gRepPaused ⟨0⟩ (.choosePermanents #[repHeroes[1]!.id])) 20
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    (jsHeroTokensOf replayed ⟨0⟩).size == 2 &&
    (namedPermanent replayed "Warrior's Sword Test").attachedTo == some repHeroes[1]!.id
  panharmoniconOk && attackDoublerNoDoubleOk && etbSuppressOk &&
    threePlayerOk && threePlayerDepartedOk && twoHgOk && replayOk

end Mtg.Engine.Tests
