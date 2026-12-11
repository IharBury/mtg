import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# For Mirrodin! (CR 702.163)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.163 (`702.163a`):
- Parser, AST, `MechanicKeyword.forMirrodin`, `KeywordTag`, `KeywordAbility.isCumulative`,
  `KeywordAbility.hasForMirrodin`, `KeywordAbility.expand`, `KeywordAbility.displayOrder`,
  `TokenSpec.forMirrodinRebel`, `HasTextChange` identity (both color word and creature type),
  strict `!` and non-parameterized negative parse guards, proper `Mirrodin` capitalization, and
  `renderFullOracle` structural `BEq CardDef` round-trips across standalone, reminder text,
  inline, duplicate, static/tribal/temporary/mass grant, Equipment/Aura, token, copy modification,
  Emblem, mechanic-label (`Max speed —`, `Solved —`, `∞ —`), Backup, keyword-predicate
  (`with` / `without for Mirrodin!`), `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.163a core ETB trigger semantics: casting and direct-to-battlefield entry trigger
  onto the stack with a priority window before token creation, creating an exact `2/2` red
  Rebel creature token (`isToken = true`, `name = "Rebel"`, `types = #[.creature]`,
  `subtypes = #[.rebel]`, `colors = ColorSet.singleton .red`, `manaValue = 0`, untapped,
  summoning sick) and immediately attaching the Equipment to it; Equipment static buffs,
  turn-conditional abilities (*Hexgold Halberd*), `-1` toughness (*Barbed Batterfist*), and
  haste (*Dragonwing Glider*) apply immediately; re-equipping leaves the `2/2` red Rebel alive;
  mid-resolution CR 704.3 SBA safety under static `-2 / -2` when the Equipment grants toughness
  vs. CR 704.5f death when it does not; CR 115.10a non-targeting bypasses Shroud/Hexproof;
  CR 702.16d / 701.3b protection (including red-creature protection from artifacts and Rebel
  protection from red against a red Equipment) blocks attachment while still creating the Rebel;
  non-battlefield cast-countered/discard/mill events do NOT trigger For Mirrodin!
- Mid-stack resolution & CR 113.7a / 301.5c–d / 400.7 / 609.3 / 700.7 / 701.3b / 702.26b edge
  cases: Equipment destroyed/bounced/exiled before resolution still creates the Rebel token;
  blinked Equipment creates a new object (CR 400.7) so the old trigger creates a Rebel without
  attaching while the new trigger attaches to its own Rebel; phased-out Equipment (CR 702.26b);
  ability loss mid-stack (CR 113.7a); opponent stealing Equipment mid-stack (CR 301.5d / 701.3a:
  original controller creates the Rebel and the opponent-controlled Equipment still attaches);
  animated creature-Equipment (CR 301.5c) and non-Equipment permanents (CR 700.7) still create
  the Rebel without attaching; losing Equipment subtype mid-stack; re-attaching from an existing
  creature when a second trigger resolves
- CR 113.2c cumulative multiple instances: printed duplicate `For Mirrodin!`, printed + static
  grant, dual static grants, *Stifle* countering one trigger while the other resolves, and
  Rebel ETB watcher counts
- CR 616.1 token-creation replacements & CR 301.5c / 701.3a–b legal-host attachment pool
  filtering: token doubler (*Anointed Procession*) creates two Rebels and prompts interactive
  `Pending.chooseObjects` selection (and under mid-stack steal, prompts the Equipment's
  controller per CR 301.5c); extra noncreature Food token replacement filters out the illegal
  Food and attaches directly to the Rebel with zero spurious prompt; token doubler with an
  animated creature-Equipment or protection-from-artifacts Rebels produces zero spurious prompt;
  token-type replacement (*Divine Visitation*-style) attaches to the replaced creature token;
  noncreature Treasure replacement stays unattached; non-commuting CR 616.1 doubler + extra-Food
  replacement pauses for ordering and offers ONLY the legal Rebel creatures for attachment
- CR 613 Layers 1a, 3, and 6 & face-down masking (CR 708.2a / 708.8): clones/copies (CR 707.2),
  Layer 3 text-change immunity (CR 612.2 for BOTH color word `red → blue` and creature type
  `Rebel → Elf`), Layer 6 grants (static Equipment grant, Aura, Emblem, `Max speed —` incl.
  CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup), Layer 6 removals
  (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps, CR 101.2
  `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, `"with"`/`"without for Mirrodin!"`
  predicates (battlefield & graveyard), and Morph face-down masking
- CR 603.2d trigger doubling (artifact/permanent ETB doubler doubles For Mirrodin!;
  attack-trigger-only doubler does not; artifact-and-creature ETB suppressor suppresses it),
  3-player FFA multiplayer (incl. CR 800.4a controller departure), Two-Headed Giant per-head
  control isolation (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def fmMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def fmEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def fmRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Drain any `Pending.chooseTriggerToStack` choices (CR 603.3b) so all waiting triggers
are placed onto the stack without resolving them. -/
private def fmStackWaitingTriggers (g : Game) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .chooseTriggerToStack _ => go (applyIdle g) n
      | _ => g
  go g 16

/-- Cast a non-targeted spell from `caster`'s hand, pay its cost, and resolve the spell onto the
battlefield, stopping with any resulting ETB triggers sitting on the stack. -/
private def fmCastToEtbStack (g : Game) (caster : PlayerId) (cardId : ObjectId) : Game :=
  let g1 := mustApply (mustApply g caster (.cast cardId)) caster .pay
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass
  fmStackWaitingTriggers g2

/-- Put `c` directly onto the battlefield under `ctrl` via a resolution move (without casting),
stopping with any ETB triggers sitting on the stack. -/
private def fmPutToBattlefieldEtbStack (g : Game) (c : CardDef) (ctrl : PlayerId) : Game × ObjectId :=
  let g0 := addToHand g c ctrl
  let cid := (handCardNamed g0 ctrl c.name).id
  let g1 := g0.applyAbilityEffect ctrl
    { body := .moveZone (.inZones .yourHand (.sameAs .this)) (.battlefield .controller) .put {} }
    #[] (some cid)
  let g2 := fmStackWaitingTriggers (g1.receivePriority g1.activePlayer)
  let pid := (g2.battlefield.filter (fun o => g2.name o == c.name && g2.controlledBy o ctrl)).back?.map (·.id)
    |>.getD cid
  (g2, pid)

/-- All live Rebel creature tokens on the battlefield controlled by `p`. -/
private def fmRebelTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .rebel

/-- All live Food tokens on the battlefield controlled by `p`. -/
private def fmFoodTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .food

/-- All live Treasure tokens on the battlefield controlled by `p`. -/
private def fmTreasureTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .treasure

/-- All live Angel tokens on the battlefield controlled by `p`. -/
private def fmAngelTokensOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.printed.isToken && g.controlledBy o p && g.hasSubtype o .angel

private def fmIsErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

private def fmIsOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-! ### 1. Parser, Structural AST & Canonical `ToOracle` Round-Trip (CR 702.163a) -/

private def fmHexgoldHalberd : CardDef :=
  fromOracle [
    "Hexgold Halberd Test", "{1}{R}", "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "During your turn, equipped creature has first strike and trample.",
    "Equip {2}{R}"
  ]

private def fmDragonwingGlider : CardDef :=
  fromOracle [
    "Dragonwing Glider Test", "{3}{R}{R}", "Artifact — Equipment",
    "For Mirrodin!",
    "Equipped creature gets +2/+2 and has flying and haste.",
    "Equip {3}{R}{R}"
  ]

private def fmBarbedBatterfist : CardDef :=
  fromOracle [
    "Barbed Batterfist Test", "{1}{R}", "Artifact — Equipment",
    "For Mirrodin!",
    "Equipped creature gets +1/-1.",
    "Equip {1}"
  ]

private def fmPlainMirrodinEquipment : CardDef :=
  fromOracle [
    "Mirran Blade Test", "{2}", "Artifact — Equipment",
    "For Mirrodin!",
    "Equipped creature gets +2/+2.",
    "Equip {2}"
  ]

private def fmPowerOnlyEquipment : CardDef :=
  fromOracle [
    "Mirran Pike Test", "{1}", "Artifact — Equipment",
    "For Mirrodin!",
    "Equipped creature gets +1/+0.",
    "Equip {1}"
  ]

private def fmInlineFlash : CardDef :=
  fromOracle [
    "Ambush Halberd Test", "{2}", "Artifact — Equipment",
    "Flash, for Mirrodin!",
    "Equipped creature gets +1/+0.",
    "Equip {2}"
  ]

private def fmDoublePrinted : CardDef :=
  fromOracle [
    "Twin Mirran Gear Test", "{3}", "Artifact — Equipment",
    "For Mirrodin!",
    "For Mirrodin!",
    "Equipped creature gets +1/+1.",
    "Equip {2}"
  ]

private def fmDoubleInline : CardDef :=
  fromOracle [
    "Twin Inline Mirran Gear Test", "{3}", "Artifact — Equipment",
    "For Mirrodin!, for Mirrodin!",
    "Equip {2}"
  ]

private def fmNonEquipmentArtifact : CardDef :=
  fromOracle [
    "Relic of Mirrodin Test", "{2}", "Artifact",
    "For Mirrodin!"
  ]

private def fmNonEquipmentCreature : CardDef :=
  fromOracle [
    "Mirran Automaton Test", "{2}", "Artifact Creature — Construct", "2/2",
    "For Mirrodin!"
  ]

private def fmPlainEquipment : CardDef :=
  fromOracle [
    "Plain Mirran Sword Test", "{1}", "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Equip {1}"
  ]

private def fmVanillaBear : CardDef :=
  fromOracle [
    "Mirran Bear Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def fmStaticEquipmentGrant : CardDef :=
  fromOracle [
    "Mirran Armory Test", "{2}{W}", "Enchantment",
    "Equipment you control have for Mirrodin!."
  ]

private def fmStaticArtifactGrant : CardDef :=
  fromOracle [
    "Mirran Forge Test", "{3}{W}", "Enchantment",
    "Artifacts you control have for Mirrodin!."
  ]

private def fmTempGrantSpell : CardDef :=
  fromOracle [
    "Rally Mirrodin Test", "{R}", "Instant",
    "Target artifact gains for Mirrodin! until end of turn."
  ]

private def fmEquipGrant : CardDef :=
  fromOracle [
    "Rebel's Mantle Test", "{2}", "Artifact — Equipment",
    "Equipped creature has for Mirrodin!.",
    "Equip {1}"
  ]

private def fmAuraGrant : CardDef :=
  fromOracle [
    "Mirran Blessing Test", "{1}{W}", "Enchantment — Aura",
    "Enchant permanent",
    "Enchanted permanent has for Mirrodin!."
  ]

private def fmTokenWithForMirrodin : CardDef :=
  fromOracle [
    "Forge Rebel Blade Test", "{2}{R}", "Sorcery",
    "Create a colorless Equipment artifact token with for Mirrodin!."
  ]

private def fmCopyModWithForMirrodin : CardDef :=
  fromOracle [
    "Mirror Mirran Blade Test", "{3}{U}", "Sorcery",
    "Create a token that's a copy of target artifact you control, except it has for Mirrodin!."
  ]

private def fmEmblemSpell : CardDef :=
  fromOracle [
    "Mirran Banner Emblem Test", "{3}{W}", "Sorcery",
    "You get an emblem with \"Equipment you control have for Mirrodin!.\""
  ]

private def fmMaxSpeedEquip : CardDef :=
  fromOracle [
    "Speed Halberd Test", "{2}", "Artifact — Equipment",
    "Max speed — For Mirrodin!",
    "Equipped creature gets +2/+1.",
    "Equip {2}"
  ]

private def fmSolvedCase : CardDef :=
  fromOracle [
    "Case of the Mirran Resistance Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control two or more artifacts.",
    "Solved — Equipment you control have for Mirrodin!."
  ]

private def fmInfinityEquip : CardDef :=
  fromOracle [
    "Harnessed Halberd Test", "{2}", "Artifact — Equipment",
    "{1}: Harness Harnessed Halberd Test.",
    "∞ — For Mirrodin!",
    "Equip {1}"
  ]

private def fmBackupCreature : CardDef :=
  fromOracle [
    "Mirran Trainer Test", "{3}{W}", "Creature — Human Rebel", "2/2",
    "Backup 1",
    "For Mirrodin!"
  ]

private def fmPredBuff : CardDef :=
  fromOracle [
    "Mirran Foundry Test", "{2}{W}", "Enchantment",
    "Creatures with for Mirrodin! get +1/+1."
  ]

private def fmPredDepIndestructible : CardDef :=
  fromOracle [
    "Mirran Aegis Test", "{2}{W}", "Enchantment",
    "Artifacts with for Mirrodin! have indestructible."
  ]

private def fmWithoutCantBlock : CardDef :=
  fromOracle [
    "Mirran Barrier Test", "{2}{W}", "Enchantment",
    "Creatures without for Mirrodin! can't block."
  ]

private def fmLoseForMirrodinSpell : CardDef :=
  fromOracle [
    "Strip Mirrodin Test", "{U}", "Instant",
    "Target permanent loses for Mirrodin! until end of turn."
  ]

private def fmStaticLoseAllArtifacts : CardDef :=
  fromOracle [
    "Nullify Mirran Artifacts Test", "{2}{U}", "Enchantment",
    "Artifacts lose all abilities."
  ]

private def fmStaticLoseForMirrodin : CardDef :=
  fromOracle [
    "Suppress Resistance Test", "{2}{W}", "Enchantment",
    "Equipment lose for Mirrodin!."
  ]

private def fmCantHaveForMirrodin : CardDef :=
  fromOracle [
    "Phyrexian Embargo Test", "{2}{W}", "Enchantment",
    "Artifacts your opponents control can't have for Mirrodin!."
  ]

private def fmMinusTwoMiasma : CardDef :=
  fromOracle [
    "Phyrexian Miasma Test", "{2}{B}{B}", "Enchantment",
    "All creatures get -2/-2."
  ]

private def fmShroudEnchantment : CardDef :=
  fromOracle [
    "Veil of Rebels Test", "{2}{U}", "Enchantment",
    "Creatures you control have shroud."
  ]

private def fmHexproofEnchantment : CardDef :=
  fromOracle [
    "Aegis of Rebels Test", "{2}{G}", "Enchantment",
    "Creatures you control have hexproof."
  ]

private def fmRedProtArtifacts : CardDef :=
  fromOracle [
    "Red Artifact Ward Test", "{2}{W}", "Enchantment",
    "Red creatures have protection from artifacts."
  ]

private def fmRebelProtRed : CardDef :=
  fromOracle [
    "Rebel Crimson Ward Test", "{2}{W}", "Enchantment",
    "Rebel creatures have protection from red."
  ]

private def fmAnimateArtifact : CardDef :=
  fromOracle [
    "Animate Mirran Gear Test", "{1}{U}", "Instant",
    "Target artifact becomes a 4/4 artifact creature until end of turn."
  ]

private def fmShatter : CardDef :=
  fromOracle [
    "Shatter Mirran Test", "{1}{R}", "Instant",
    "Destroy target artifact."
  ]

private def fmUnsummonArtifact : CardDef :=
  fromOracle [
    "Bounce Mirran Gear Test", "{U}", "Instant",
    "Return target artifact to its owner's hand."
  ]

private def fmBlinkArtifact : CardDef :=
  fromOracle [
    "Blink Mirran Gear Test", "{W}", "Instant",
    "Exile target artifact you control, then return it to the battlefield under its owner's control."
  ]

private def fmPhaseOutArtifact : CardDef :=
  fromOracle [
    "Phase Mirran Gear Test", "{U}", "Instant",
    "Target artifact phases out."
  ]

private def fmStealArtifact : CardDef :=
  fromOracle [
    "Steal Mirran Gear Test", "{2}{U}", "Instant",
    "Gain control of target artifact."
  ]

private def fmStifle : CardDef :=
  fromOracle [
    "Stifle Mirran Test", "{U}", "Instant",
    "Counter target triggered ability."
  ]

private def fmCounterspell : CardDef :=
  fromOracle [
    "Counterspell Mirran Test", "{U}{U}", "Instant",
    "Counter target spell."
  ]

private def fmMorphMirrodinEquipment : CardDef :=
  fromOracle [
    "Hidden Halberd Test", "{2}", "Artifact — Equipment",
    "For Mirrodin!",
    "Equipped creature gets +2/+2.",
    "Equip {2}",
    "Morph {1}"
  ]

private def fmSculptingSteel : CardDef :=
  fromOracle [
    "Mirran Sculpting Steel Test", "{3}", "Artifact",
    "You may have Mirran Sculpting Steel Test enter as a copy of any artifact on the battlefield."
  ]

private def fmTokenDoubler : CardDef :=
  fromOracle [
    "Mirran Procession Test", "{3}{W}", "Enchantment",
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead."
  ]

private def fmExtraFoodRepl : CardDef :=
  fromOracle [
    "Mirran Extra Food Test", "{2}{G}", "Enchantment",
    "If you would create one or more tokens, instead create those tokens plus an additional Food token."
  ]

private def fmAngelRepl : CardDef :=
  fromOracle [
    "Mirran Divine Mirror Test", "{3}{W}{W}", "Enchantment",
    "If one or more tokens would be created under your control, that many 4/4 white Angel creature tokens with flying and vigilance are created instead."
  ]

private def fmAllToTreasureRepl : CardDef :=
  fromOracle [
    "Mirran Gilded Mirror Test", "{3}{R}", "Enchantment",
    "If one or more tokens would be created under your control, that many Treasure tokens are created instead."
  ]

private def fmRebelWatcher : CardDef :=
  fromOracle [
    "Rebel Welcome Test", "{1}{W}", "Enchantment",
    "Whenever a Rebel you control enters, you gain 1 life."
  ]

private def fmPanharmonicon : CardDef :=
  fromOracle [
    "Mirran Panharmonicon Test", "{4}", "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def fmAttackDoubler : CardDef :=
  fromOracle [
    "Mirran Attack Doubler Test", "{3}{R}", "Enchantment",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

private def fmEtbSuppressor : CardDef :=
  fromOracle [
    "Mirran Hush Orb Test", "{2}", "Artifact",
    "Artifacts and creatures entering the battlefield don't cause abilities to trigger."
  ]

-- 1a. AST identity, parsing, tag round-trip, capitalization, cumulative (CR 113.2c / 702.163a),
-- displayOrder, TokenSpec.forMirrodinRebel, KeywordAbility.expand, HasTextChange, and strict negative guards
#guard
  let tag := KeywordTag.simple (.mechanic .forMirrodin)
  MechanicKeyword.ofName? "for mirrodin!" == some .forMirrodin &&
  MechanicKeyword.ofName? "for Mirrodin!" == some .forMirrodin &&
  MechanicKeyword.forMirrodin.oracleName == "for Mirrodin!" &&
  KeywordAbility.toOracleStr { capitalize := true } Keyword.forMirrodin == "For Mirrodin!" &&
  KeywordAbility.toOracleStr { capitalize := false } Keyword.forMirrodin == "for Mirrodin!" &&
  MechanicKeyword.forMirrodin.isCumulative &&
  MechanicKeyword.forMirrodin.displayOffset == 27 &&
  SimpleKeyword.ofName? "For Mirrodin!" == some (.mechanic .forMirrodin) &&
  SimpleKeyword.ofName? "for Mirrodin!" == some (.mechanic .forMirrodin) &&
  SimpleKeyword.ofName? "FOR MIRRODIN!" == some (.mechanic .forMirrodin) &&
  KeywordAbility.ofSimpleName? "For Mirrodin!" == some Keyword.forMirrodin &&
  KeywordTag.ofOracle? "for Mirrodin!" == some tag &&
  KeywordTag.ofOracle? "For Mirrodin!" == some tag &&
  Keyword.forMirrodin.isCumulative &&
  KeywordAbility.hasForMirrodin #[Keyword.forMirrodin] &&
  !KeywordAbility.hasForMirrodin #[Keyword.flying] &&
  Keyword.forMirrodin.matchesTag tag &&
  !Keyword.forMirrodin.matchesTag (.simple .flying) &&
  Keyword.forMirrodin.displayOrder == 62 &&
  Keyword.forMirrodin.displayOrder < (KeywordAbility.ward (CostSpec.ofGeneric 1)).displayOrder &&
  -- HasTextChange identity (CR 612.2: both color words and creature types leave keyword unchanged)
  HasTextChange.applyTextChanges #[.replaceColorWord .red .blue] Keyword.forMirrodin == Keyword.forMirrodin &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .rebel .elf] Keyword.forMirrodin == Keyword.forMirrodin &&
  -- Pure CR 702.163a expansion check
  (let exp := KeywordAbility.expand Keyword.forMirrodin
   exp.triggeredAbilities.size == 1 &&
   exp.staticAbilities.isEmpty &&
   exp.activatedAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.additionalCosts.isEmpty &&
   exp.alternativeCosts.isEmpty &&
   exp.spellInstructions.isEmpty) &&
  -- Exact TokenSpec.forMirrodinRebel characteristics (2/2 red Rebel creature token)
  (match TokenSpec.forMirrodinRebel with
   | .custom s =>
     s.name?.isNone &&
     s.supertypes.isEmpty &&
     s.types == #[.creature] &&
     s.subtypes == #[.rebel] &&
     s.colors == ColorSet.singleton .red &&
     s.power? == some (.const 2) &&
     s.toughness? == some (.const 2) &&
     s.keywords.isEmpty &&
     s.abilities.isEmpty
   | _ => false) &&
  -- Strict negative parse guards: missing `!`, parameterized, or malformed strings must NOT parse
  SimpleKeyword.ofName? "For Mirrodin" == none &&
  Parser.parseKeywordAbility "For Mirrodin" == none &&
  Parser.parseKeywordAbility "for mirrodin" == none &&
  Parser.parseKeywordAbility "for Mirrodin! 1" == none &&
  Parser.parseKeywordAbility "for Mirrodin! {1}" == none &&
  Parser.parseKeywordAbility "mirrodin!" == none &&
  fmIsErr (parseOracleCard "Bad Missing Bang Test\n{2}\nArtifact — Equipment\nFor Mirrodin") &&
  fmIsErr (parseOracleCard "Bad Param Mirrodin Test\n{2}\nArtifact — Equipment\nFor Mirrodin! 2") &&
  -- Static grant without trailing period after `!` parses identically to canonical `!.` form
  (match parseOracleCard "Mirran Armory Test\n{2}{W}\nEnchantment\nEquipment you control have for Mirrodin!" with
   | .ok c => c == fmStaticEquipmentGrant
   | .error _ => false)

-- 1b. Canonical `ToOracle` structural `BEq CardDef` round-trips across all Oracle forms
#guard
  fmHexgoldHalberd.hasSimpleKeyword (.mechanic .forMirrodin) &&
  fmDragonwingGlider.hasSimpleKeyword (.mechanic .forMirrodin) &&
  fmBarbedBatterfist.hasSimpleKeyword (.mechanic .forMirrodin) &&
  fmInlineFlash.hasSimpleKeyword .flash &&
  fmInlineFlash.hasSimpleKeyword (.mechanic .forMirrodin) &&
  KeywordAbility.countSimple fmDoublePrinted.keywords (.mechanic .forMirrodin) == 2 &&
  KeywordAbility.countSimple fmDoubleInline.keywords (.mechanic .forMirrodin) == 2 &&
  fmRoundtripOk fmHexgoldHalberd &&
  fmRoundtripOk fmDragonwingGlider &&
  fmRoundtripOk fmBarbedBatterfist &&
  fmRoundtripOk fmPlainMirrodinEquipment &&
  fmRoundtripOk fmPowerOnlyEquipment &&
  fmRoundtripOk fmInlineFlash &&
  fmRoundtripOk fmDoublePrinted &&
  fmRoundtripOk fmDoubleInline &&
  fmRoundtripOk fmNonEquipmentArtifact &&
  fmRoundtripOk fmNonEquipmentCreature &&
  fmRoundtripOk fmStaticEquipmentGrant &&
  fmRoundtripOk fmStaticArtifactGrant &&
  fmRoundtripOk fmTempGrantSpell &&
  fmRoundtripOk fmEquipGrant &&
  fmRoundtripOk fmAuraGrant &&
  fmRoundtripOk fmTokenWithForMirrodin &&
  fmRoundtripOk fmCopyModWithForMirrodin &&
  fmRoundtripOk fmEmblemSpell &&
  fmRoundtripOk fmMaxSpeedEquip &&
  fmRoundtripOk fmSolvedCase &&
  fmRoundtripOk fmInfinityEquip &&
  fmRoundtripOk fmBackupCreature &&
  fmRoundtripOk fmPredBuff &&
  fmRoundtripOk fmPredDepIndestructible &&
  fmRoundtripOk fmWithoutCantBlock &&
  fmRoundtripOk fmLoseForMirrodinSpell &&
  fmRoundtripOk fmStaticLoseForMirrodin &&
  fmRoundtripOk fmCantHaveForMirrodin &&
  fmIsOk (parseOracleCard fmHexgoldHalberd.renderFullOracle)

/-! ### 2. CR 702.163a Core ETB Semantics, Token Characteristics, Re-Equip & SBA/Protection -/

-- 2a. Casting Hexgold Halberd: enters unattached with For Mirrodin! on the stack (priority window),
-- resolves to create a 2/2 red Rebel creature token and immediately attach Hexgold Halberd
-- (granting first strike & trample during your turn); re-equipping later leaves the 2/2 red Rebel alive!
#guard
  let g0 := addToHand (addPermanent (fmEveryColor fmMain ⟨0⟩ 10) fmVanillaBear ⟨0⟩ ⟨0⟩) fmHexgoldHalberd ⟨0⟩
  let halbCardId := (handCardNamed g0 ⟨0⟩ "Hexgold Halberd Test").id
  let bearId := (namedPermanent g0 "Mirran Bear Test").id
  let gStack := fmCastToEtbStack g0 ⟨0⟩ halbCardId
  let halbPerm := namedPermanent gStack "Hexgold Halberd Test"
  let beforeResOk :=
    gStack.stack.size == 1 &&
    (fmRebelTokensOf gStack ⟨0⟩).isEmpty &&
    halbPerm.attachedTo.isNone
  let gDone := Idle.settle gStack 20
  let rebels := fmRebelTokensOf gDone ⟨0⟩
  let halbAfter := namedPermanent gDone "Hexgold Halberd Test"
  let afterResOk :=
    match rebels[0]? with
    | some rebel =>
      rebels.size == 1 &&
      rebel.printed.isToken &&
      rebel.name == "Rebel" &&
      gDone.types rebel == #[.creature] &&
      gDone.hasSubtype rebel .rebel &&
      gDone.colors rebel == ColorSet.singleton .red &&
      gDone.objectManaValue rebel == 0 &&
      !rebel.status.tapped &&
      rebel.status.summoningSick &&
      gDone.power rebel == 2 &&
      gDone.toughness rebel == 2 &&
      gDone.hasFirstStrike rebel &&
      gDone.hasTrample rebel &&
      !gDone.canAttack rebel &&
      halbAfter.attachedTo == some rebel.id
    | none => false
  -- Re-equip Hexgold Halberd to Mirran Bear -> Rebel remains alive as a 2/2 red Rebel without first strike/trample!
  let gReEquip := Idle.settle
    (mustApply (mustApply (mustApply gDone ⟨0⟩ (.activate halbAfter.id 0)) ⟨0⟩ (.target (.permanent bearId))) ⟨0⟩ .pay) 20
  let reEquipOk :=
    match (fmRebelTokensOf gReEquip ⟨0⟩)[0]? with
    | some rebel =>
      let halbMoved := namedPermanent gReEquip "Hexgold Halberd Test"
      let bear := namedPermanent gReEquip "Mirran Bear Test"
      halbMoved.attachedTo == some bearId &&
      gReEquip.hasFirstStrike bear &&
      gReEquip.hasTrample bear &&
      gReEquip.power rebel == 2 &&
      gReEquip.toughness rebel == 2 &&
      gReEquip.colors rebel == ColorSet.singleton .red &&
      !gReEquip.hasFirstStrike rebel &&
      !gReEquip.hasTrample rebel
    | none => false
  beforeResOk && afterResOk && reEquipOk

-- 2b. Dragonwing Glider (direct put-onto-battlefield entry without casting, CR 603.6a: +2/+2,
-- flying, and haste -> 4/4 flying red Rebel can attack immediately!), and Barbed Batterfist
-- (+1/-1 -> 3/1 red Rebel).
#guard
  let (gGliderStack, gliderId) := fmPutToBattlefieldEtbStack fmMain fmDragonwingGlider ⟨0⟩
  let gGliderDone := Idle.settle gGliderStack 20
  let gliderOk :=
    gGliderStack.stack.size == 1 &&
    match (fmRebelTokensOf gGliderDone ⟨0⟩)[0]? with
    | some rebel =>
      (gGliderDone.object! gliderId).attachedTo == some rebel.id &&
      gGliderDone.power rebel == 4 &&
      gGliderDone.toughness rebel == 4 &&
      gGliderDone.colors rebel == ColorSet.singleton .red &&
      gGliderDone.hasFlying rebel &&
      gGliderDone.hasHaste rebel &&
      gGliderDone.canAttack rebel
    | none => false
  let (gFistStack, fistId) := fmPutToBattlefieldEtbStack fmMain fmBarbedBatterfist ⟨0⟩
  let gFistDone := Idle.settle gFistStack 20
  let batterfistOk :=
    gFistStack.stack.size == 1 &&
    match (fmRebelTokensOf gFistDone ⟨0⟩)[0]? with
    | some rebel =>
      (gFistDone.object! fistId).attachedTo == some rebel.id &&
      gFistDone.power rebel == 3 &&
      gFistDone.toughness rebel == 1 &&
      gFistDone.colors rebel == ColorSet.singleton .red
    | none => false
  gliderOk && batterfistOk

-- 2c. CR 704.3 mid-resolution SBA safety under static -2/-2:
-- (i) Mirran Blade (+2/+2) attaches BEFORE SBAs check -> 2/2 - 2/2 + 2/2 = 2/2 red Rebel SURVIVES!
-- (ii) Mirran Pike (+1/+0) leaves Rebel at 1/0 when SBAs run -> Rebel dies to CR 704.5f!
#guard
  let gMiasma := addPermanent fmMain fmMinusTwoMiasma ⟨1⟩ ⟨1⟩
  let (gSurvStack, survEqId) := fmPutToBattlefieldEtbStack gMiasma fmPlainMirrodinEquipment ⟨0⟩
  let gSurvDone := Idle.settle gSurvStack 20
  let survivesWithBuffOk :=
    match (fmRebelTokensOf gSurvDone ⟨0⟩)[0]? with
    | some rebel =>
      (gSurvDone.object! survEqId).attachedTo == some rebel.id &&
      gSurvDone.power rebel == 2 &&
      gSurvDone.toughness rebel == 2
    | none => false
  let (gDieStack, dieEqId) := fmPutToBattlefieldEtbStack gMiasma fmPowerOnlyEquipment ⟨0⟩
  let gDieDone := Idle.settle gDieStack 20
  let diesWithoutToughnessOk :=
    (fmRebelTokensOf gDieDone ⟨0⟩).isEmpty &&
    (gDieDone.object! dieEqId).attachedTo.isNone
  survivesWithBuffOk && diesWithoutToughnessOk

-- 2d. Non-targeting (CR 115.10a) bypasses Shroud & Hexproof, whereas Protection from artifacts
-- (matching the Rebel's red color!) or Protection from red (against a red Equipment like Hexgold
-- Halberd) blocks attachment (CR 702.16d / 701.3b) while still creating the 2/2 red Rebel token!
#guard
  -- Shroud does NOT block For Mirrodin! attachment
  let gShr0 := addPermanent fmMain fmShroudEnchantment ⟨0⟩ ⟨0⟩
  let (gShrStack, shrEqId) := fmPutToBattlefieldEtbStack gShr0 fmPlainMirrodinEquipment ⟨0⟩
  let gShrDone := Idle.settle gShrStack 20
  let shroudOk :=
    match (fmRebelTokensOf gShrDone ⟨0⟩)[0]? with
    | some rebel => gShrDone.hasShroud rebel && (gShrDone.object! shrEqId).attachedTo == some rebel.id
    | none => false
  -- Hexproof does NOT block For Mirrodin! attachment
  let gHex0 := addPermanent fmMain fmHexproofEnchantment ⟨0⟩ ⟨0⟩
  let (gHexStack, hexEqId) := fmPutToBattlefieldEtbStack gHex0 fmPlainMirrodinEquipment ⟨0⟩
  let gHexDone := Idle.settle gHexStack 20
  let hexproofOk :=
    match (fmRebelTokensOf gHexDone ⟨0⟩)[0]? with
    | some rebel => gHexDone.hasHexproof rebel && (gHexDone.object! hexEqId).attachedTo == some rebel.id
    | none => false
  -- Red creatures have protection from artifacts -> blocks attachment to the RED Rebel token!
  let gProtArt0 := addPermanent fmMain fmRedProtArtifacts ⟨0⟩ ⟨0⟩
  let (gProtArtStack, protArtEqId) := fmPutToBattlefieldEtbStack gProtArt0 fmPlainMirrodinEquipment ⟨0⟩
  let gProtArtDone := Idle.settle gProtArtStack 20
  let protArtOk :=
    match (fmRebelTokensOf gProtArtDone ⟨0⟩)[0]? with
    | some rebel =>
      (fmRebelTokensOf gProtArtDone ⟨0⟩).size == 1 &&
      gProtArtDone.colors rebel == ColorSet.singleton .red &&
      (gProtArtDone.object! protArtEqId).attachedTo.isNone &&
      gProtArtDone.power rebel == 2 &&
      gProtArtDone.toughness rebel == 2
    | none => false
  -- Rebel creatures have protection from red -> blocks red Hexgold Halberd from attaching,
  -- while colorless Mirran Blade STILL attaches!
  let gProtRed0 := addPermanent fmMain fmRebelProtRed ⟨0⟩ ⟨0⟩
  let (gProtRedStack, protRedEqId) := fmPutToBattlefieldEtbStack gProtRed0 fmHexgoldHalberd ⟨0⟩
  let gProtRedDone := Idle.settle gProtRedStack 20
  let protRedBlocksRedEqOk :=
    match (fmRebelTokensOf gProtRedDone ⟨0⟩)[0]? with
    | some rebel =>
      (fmRebelTokensOf gProtRedDone ⟨0⟩).size == 1 &&
      (gProtRedDone.object! protRedEqId).attachedTo.isNone &&
      !gProtRedDone.hasFirstStrike rebel
    | none => false
  let (gProtColorlessStack, protColorlessEqId) := fmPutToBattlefieldEtbStack gProtRed0 fmPlainMirrodinEquipment ⟨0⟩
  let gProtColorlessDone := Idle.settle gProtColorlessStack 20
  let protRedAllowsColorlessEqOk :=
    match (fmRebelTokensOf gProtColorlessDone ⟨0⟩)[0]? with
    | some rebel =>
      (gProtColorlessDone.object! protColorlessEqId).attachedTo == some rebel.id
    | none => false
  shroudOk && hexproofOk && protArtOk && protRedBlocksRedEqOk && protRedAllowsColorlessEqOk

-- 2e. Non-battlefield guards: countered Equipment spell, discarded Equipment, and milled Equipment
-- never enter the battlefield and never trigger For Mirrodin! (CR 603.6a).
#guard
  -- Countered spell on the stack
  let gCnt0 := addToHand (addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmPlainMirrodinEquipment ⟨0⟩) fmCounterspell ⟨1⟩
  let eqCardId := (handCardNamed gCnt0 ⟨0⟩ "Mirran Blade Test").id
  let csCardId := (handCardNamed gCnt0 ⟨1⟩ "Counterspell Mirran Test").id
  let gCast := mustApply (mustApply gCnt0 ⟨0⟩ (.cast eqCardId)) ⟨0⟩ .pay
  let gPass0 := mustApply gCast ⟨0⟩ .pass
  let eqStackId := gPass0.stack.back!.objectId
  let gCountered := Idle.settle (mustApply (proposeTargeted gPass0 ⟨1⟩ csCardId (.card eqStackId)) ⟨1⟩ .pay) 20
  let counteredNoTrig :=
    (fmRebelTokensOf gCountered ⟨0⟩).isEmpty &&
    gCountered.battlefield.all (fun o => gCountered.name o != "Mirran Blade Test")
  -- Discarded from hand
  let gDisc0 := addToHand fmMain fmPlainMirrodinEquipment ⟨0⟩
  let discCardId := (handCardNamed gDisc0 ⟨0⟩ "Mirran Blade Test").id
  let gDisc := Idle.settle (gDisc0.applyAbilityEffect ⟨0⟩ { body := .moveZone (.inZones .yourHand (.sameAs .this)) .graveyard .discard {} } #[] (some discCardId)) 20
  let discardNoTrig := (fmRebelTokensOf gDisc ⟨0⟩).isEmpty
  -- Milled from library
  let gMill0 := addToLibraryTop fmMain fmPlainMirrodinEquipment ⟨0⟩
  let gMill := Idle.settle (gMill0.applyAbilityEffect ⟨0⟩ { body := .moveZone (.topOfLibrary .you (.const 1)) .graveyard .mill {} } #[] none) 20
  let millNoTrig := (fmRebelTokensOf gMill ⟨0⟩).isEmpty
  counteredNoTrig && discardNoTrig && millNoTrig

/-! ### 3. Mid-Stack Resolution & Non-Equipment / Zone-Change / Control-Change Edge Cases -/

-- 3a. Equipment destroyed, bounced, phased out, or loses all abilities while For Mirrodin! is on stack:
-- in every case the 2/2 red Rebel token IS STILL created (CR 113.7a / 609.3 / 702.26b);
-- attachment happens ONLY when the Equipment is still a phased-in noncreature Equipment on the battlefield!
#guard
  -- (i) Destroyed in response (Shatter) -> Rebel still created, Equipment in graveyard
  let gDes0 := addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmShatter ⟨1⟩
  let (gDesStack, desEqId) := fmPutToBattlefieldEtbStack gDes0 fmPlainMirrodinEquipment ⟨0⟩
  let shatId := (handCardNamed gDesStack ⟨1⟩ "Shatter Mirran Test").id
  let gDesPass := mustApply gDesStack ⟨0⟩ .pass
  let gDesDone := Idle.settle (mustApply (proposeTargeted gDesPass ⟨1⟩ shatId (.permanent desEqId)) ⟨1⟩ .pay) 20
  let destroyedOk :=
    (fmRebelTokensOf gDesDone ⟨0⟩).size == 1 &&
    (gDesDone.findObject? desEqId).isNone &&
    (gDesDone.player ⟨0⟩).graveyard.any (fun id => (gDesDone.object! id).name == "Mirran Blade Test")
  -- (ii) Bounced in response -> Rebel still created, Equipment in hand
  let gBnc0 := addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmUnsummonArtifact ⟨1⟩
  let (gBncStack, bncEqId) := fmPutToBattlefieldEtbStack gBnc0 fmPlainMirrodinEquipment ⟨0⟩
  let bncSpellId := (handCardNamed gBncStack ⟨1⟩ "Bounce Mirran Gear Test").id
  let gBncPass := mustApply gBncStack ⟨0⟩ .pass
  let gBncDone := Idle.settle (mustApply (proposeTargeted gBncPass ⟨1⟩ bncSpellId (.permanent bncEqId)) ⟨1⟩ .pay) 20
  let bouncedOk :=
    (fmRebelTokensOf gBncDone ⟨0⟩).size == 1 &&
    (gBncDone.findObject? bncEqId).isNone &&
    (gBncDone.player ⟨0⟩).hand.any (fun id => (gBncDone.object! id).name == "Mirran Blade Test")
  -- (iii) Phased out in response (CR 702.26b) -> Rebel still created, Equipment stays phased out & unattached
  let gPh0 := addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmPhaseOutArtifact ⟨1⟩
  let (gPhStack, phEqId) := fmPutToBattlefieldEtbStack gPh0 fmPlainMirrodinEquipment ⟨0⟩
  let phSpellId := (handCardNamed gPhStack ⟨1⟩ "Phase Mirran Gear Test").id
  let gPhPass := mustApply gPhStack ⟨0⟩ .pass
  let gPhDone := Idle.settle (mustApply (proposeTargeted gPhPass ⟨1⟩ phSpellId (.permanent phEqId)) ⟨1⟩ .pay) 20
  let phasedOutOk :=
    (fmRebelTokensOf gPhDone ⟨0⟩).size == 1 &&
    (gPhDone.object! phEqId).status.phasedOut &&
    (gPhDone.object! phEqId).attachedTo.isNone
  -- (iv) Equipment loses all abilities mid-stack (CR 113.7a) -> trigger still creates Rebel & attaches!
  let (gLoseStack, loseEqId) := fmPutToBattlefieldEtbStack fmMain fmPlainMirrodinEquipment ⟨0⟩
  let gLoseMid := gLoseStack.createEffect (.layered (.objects #[loseEqId]) (.abilities {} .all) .untilEndOfTurn)
  let gLoseDone := Idle.settle gLoseMid 20
  let loseAbMidStackOk :=
    match (fmRebelTokensOf gLoseDone ⟨0⟩)[0]? with
    | some rebel => (gLoseDone.object! loseEqId).attachedTo == some rebel.id
    | none => false
  destroyedOk && bouncedOk && phasedOutOk && loseAbMidStackOk

-- 3b. CR 400.7 blinked Equipment, CR 301.5d stolen Equipment, CR 301.5c animated Equipment,
-- and CR 700.7 non-Equipment permanents with For Mirrodin!
#guard
  -- (i) Blinked in response (CR 400.7): returning Equipment has a new ObjectId and triggers a new
  -- For Mirrodin! (which resolves first, creating Rebel #1 and attaching the new Equipment to Rebel #1);
  -- then the ORIGINAL trigger resolves, creating Rebel #2, and does NOT move the new Equipment off Rebel #1!
  let gBlk0 := addToHand (fmEveryColor fmMain ⟨0⟩ 6) fmBlinkArtifact ⟨0⟩
  let (gBlkStack, oldEqId) := fmPutToBattlefieldEtbStack gBlk0 fmPlainMirrodinEquipment ⟨0⟩
  let blkSpellId := (handCardNamed gBlkStack ⟨0⟩ "Blink Mirran Gear Test").id
  let gBlkCast := mustApply (proposeTargeted gBlkStack ⟨0⟩ blkSpellId (.permanent oldEqId)) ⟨0⟩ .pay
  let gBlkDone := Idle.settle gBlkCast 30
  let newEq := namedPermanent gBlkDone "Mirran Blade Test"
  let blkRebels := fmRebelTokensOf gBlkDone ⟨0⟩
  let blinkedOk :=
    newEq.id != oldEqId &&
    blkRebels.size == 2 &&
    newEq.attachedTo == some blkRebels[0]!.id
  -- (ii) Opponent steals the Equipment while For Mirrodin! is on the stack (CR 301.5d / 701.3a):
  -- Trigger controller (P0) still creates the 2/2 red Rebel under P0's control, and the Equipment
  -- (now controlled by P1) STILL attaches to P0's Rebel while remaining controlled by P1!
  let gStl0 := addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmStealArtifact ⟨1⟩
  let (gStlStack, stlEqId) := fmPutToBattlefieldEtbStack gStl0 fmPlainMirrodinEquipment ⟨0⟩
  let stlSpellId := (handCardNamed gStlStack ⟨1⟩ "Steal Mirran Gear Test").id
  let gStlPass := mustApply gStlStack ⟨0⟩ .pass
  let gStlDone := Idle.settle (mustApply (proposeTargeted gStlPass ⟨1⟩ stlSpellId (.permanent stlEqId)) ⟨1⟩ .pay) 20
  let stolenOk :=
    match (fmRebelTokensOf gStlDone ⟨0⟩)[0]? with
    | some rebel =>
      let eq := gStlDone.object! stlEqId
      (fmRebelTokensOf gStlDone ⟨1⟩).isEmpty &&
      gStlDone.controlledBy eq ⟨1⟩ &&
      gStlDone.controlledBy rebel ⟨0⟩ &&
      eq.attachedTo == some rebel.id &&
      gStlDone.power rebel == 4 &&
      gStlDone.toughness rebel == 4
    | none => false
  -- (iii) Animated into a creature mid-stack (CR 301.5c / 701.3b): Rebel still created,
  -- creature-Equipment CANNOT attach and stays unattached!
  let gAni0 := addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmAnimateArtifact ⟨1⟩
  let (gAniStack, aniEqId) := fmPutToBattlefieldEtbStack gAni0 fmPlainMirrodinEquipment ⟨0⟩
  let aniSpellId := (handCardNamed gAniStack ⟨1⟩ "Animate Mirran Gear Test").id
  let gAniPass := mustApply gAniStack ⟨0⟩ .pass
  let gAniDone := Idle.settle (mustApply (proposeTargeted gAniPass ⟨1⟩ aniSpellId (.permanent aniEqId)) ⟨1⟩ .pay) 20
  let animatedNoAttachOk :=
    (fmRebelTokensOf gAniDone ⟨0⟩).size == 1 &&
    gAniDone.isCreature (gAniDone.object! aniEqId) &&
    (gAniDone.object! aniEqId).attachedTo.isNone
  -- (iv) Non-Equipment artifact & creature with For Mirrodin! (CR 700.7 / 701.3b):
  -- both still trigger on ETB and create the 2/2 red Rebel token, without attaching!
  let (gNonEqArtStack, nonEqArtId) := fmPutToBattlefieldEtbStack fmMain fmNonEquipmentArtifact ⟨0⟩
  let gNonEqArtDone := Idle.settle gNonEqArtStack 20
  let (gNonEqCrStack, nonEqCrId) := fmPutToBattlefieldEtbStack fmMain fmNonEquipmentCreature ⟨0⟩
  let gNonEqCrDone := Idle.settle gNonEqCrStack 20
  let nonEquipmentOk :=
    gNonEqArtStack.stack.size == 1 &&
    (fmRebelTokensOf gNonEqArtDone ⟨0⟩).size == 1 &&
    (gNonEqArtDone.object! nonEqArtId).attachedTo.isNone &&
    gNonEqCrStack.stack.size == 1 &&
    (fmRebelTokensOf gNonEqCrDone ⟨0⟩).size == 1 &&
    (gNonEqCrDone.object! nonEqCrId).attachedTo.isNone
  -- (v) Equipment loses Equipment subtype mid-stack (CR 301.5c / 701.3b): Rebel created, stays unattached!
  let (gNoSubStack, noSubEqId) := fmPutToBattlefieldEtbStack fmMain fmPlainMirrodinEquipment ⟨0⟩
  let gNoSubMid := gNoSubStack.createEffect
    (.layered (.objects #[noSubEqId]) (.types .add #[] #[] #[] (removeSubtypes := #[.equipment])) .untilEndOfTurn)
  let gNoSubDone := Idle.settle gNoSubMid 20
  let lostSubtypeOk :=
    (fmRebelTokensOf gNoSubDone ⟨0⟩).size == 1 &&
    !gNoSubDone.isEquipment (gNoSubDone.object! noSubEqId) &&
    (gNoSubDone.object! noSubEqId).attachedTo.isNone
  blinkedOk && stolenOk && animatedNoAttachOk && nonEquipmentOk && lostSubtypeOk

/-! ### 4. CR 113.2c Cumulative Multiple Instances & *Stifle* -/

#guard
  -- (i) Printed duplicate `For Mirrodin!` + `For Mirrodin!` -> 2 triggers, 2 Rebel tokens created in sequence;
  -- first trigger attaches to Rebel #1, second trigger moves the Equipment onto Rebel #2 while Rebel #1 remains!
  let gDup0 := addPermanent fmMain fmRebelWatcher ⟨0⟩ ⟨0⟩
  let lifeBefore := (gDup0.player ⟨0⟩).life
  let (gDupStack, dupEqId) := fmPutToBattlefieldEtbStack gDup0 fmDoublePrinted ⟨0⟩
  let gDupDone := Idle.settle gDupStack 30
  let dupRebels := fmRebelTokensOf gDupDone ⟨0⟩
  let dupPrintedOk :=
    gDupStack.stack.size == 2 &&
    dupRebels.size == 2 &&
    (gDupDone.object! dupEqId).attachedTo == some dupRebels[1]!.id &&
    gDupDone.power dupRebels[0]! == 2 &&
    gDupDone.power dupRebels[1]! == 3 &&
    (gDupDone.player ⟨0⟩).life == lifeBefore + 2
  -- (ii) Printed For Mirrodin! + static `Equipment you control have for Mirrodin!.` -> 2 triggers -> 2 Rebels!
  let gStat0 := addPermanent fmMain fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gStatStack, statEqId) := fmPutToBattlefieldEtbStack gStat0 fmPlainMirrodinEquipment ⟨0⟩
  let gStatDone := Idle.settle gStatStack 30
  let printedPlusStaticOk :=
    gStatStack.stack.size == 2 &&
    (fmRebelTokensOf gStatDone ⟨0⟩).size == 2 &&
    (gStatDone.object! statEqId).attachedTo == some (fmRebelTokensOf gStatDone ⟨0⟩)[1]!.id
  -- (iii) Two static `Equipment you control have for Mirrodin!.` on plain Equipment -> 2 triggers -> 2 Rebels!
  let gTwoStat0 := addPermanent (addPermanent fmMain fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩) fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gTwoStatStack, _) := fmPutToBattlefieldEtbStack gTwoStat0 fmPlainEquipment ⟨0⟩
  let gTwoStatDone := Idle.settle gTwoStatStack 30
  let twoStaticsOk :=
    gTwoStatStack.stack.size == 2 &&
    (fmRebelTokensOf gTwoStatDone ⟨0⟩).size == 2
  -- (iv) Stifle counters one of two For Mirrodin! triggers -> exactly 1 Rebel created & Equipment attached!
  let gStf0 := addToHand (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmStifle ⟨1⟩
  let (gStfStack, stfEqId) := fmPutToBattlefieldEtbStack gStf0 fmDoublePrinted ⟨0⟩
  let topTrigId := gStfStack.stack.back!.objectId
  let stifleId := (handCardNamed gStfStack ⟨1⟩ "Stifle Mirran Test").id
  let gStfPass := mustApply gStfStack ⟨0⟩ .pass
  let gStfDone := Idle.settle (mustApply (proposeTargeted gStfPass ⟨1⟩ stifleId (.card topTrigId)) ⟨1⟩ .pay) 30
  let stifleOneOk :=
    (fmRebelTokensOf gStfDone ⟨0⟩).size == 1 &&
    (gStfDone.object! stfEqId).attachedTo == some (fmRebelTokensOf gStfDone ⟨0⟩)[0]!.id
  -- (v) Coexistence with Living weapon (CR 702.92a + 702.163a / 603.3b):
  -- Equipment with both `Living weapon` and `For Mirrodin!` (+2/+2) triggers both on ETB;
  -- resolving `For Mirrodin!` first and `Living weapon` second keeps BOTH the 2/2 red Rebel
  -- (unequipped) and the 0/0 Germ (equipped as 2/2) alive, whereas resolving `Living weapon`
  -- first moves the Equipment onto the 2/2 Rebel and kills the 0/0 Germ via CR 704.5f!
  let fmPlusLiving : CardDef := fromOracle [
    "Mirran Batterkull Test", "{4}", "Artifact — Equipment",
    "Living weapon",
    "For Mirrodin!",
    "Equipped creature gets +2/+2.",
    "Equip {3}"
  ]
  let gLw0 := addToHand fmMain fmPlusLiving ⟨0⟩
  let lwCid := (handCardNamed gLw0 ⟨0⟩ "Mirran Batterkull Test").id
  let gLwEnter := (gLw0.applyAbilityEffect ⟨0⟩
    { body := .moveZone (.inZones .yourHand (.sameAs .this)) (.battlefield .controller) .put {} }
    #[] (some lwCid)).receivePriority ⟨0⟩
  let livingWeaponCoexistOk :=
    match gLwEnter.pending with
    | .chooseTriggerToStack p =>
      -- Stack index 0 (Living weapon) on bottom, index 1 (For Mirrodin!) on top ->
      -- For Mirrodin! resolves first (creates 2/2 Rebel), then Living weapon resolves second
      -- (creates 0/0 Germ and attaches +2/+2 Equipment to it) -> BOTH survive!
      let gBothSurvive := Idle.settle (mustApply gLwEnter p (.stackTriggers #[0, 1])) 30
      -- Stack index 1 (For Mirrodin!) on bottom, index 0 (Living weapon) on top ->
      -- Living weapon resolves first (0/0 Germ gets +2/+2), then For Mirrodin! resolves second
      -- (creates 2/2 Rebel and moves Equipment to Rebel) -> 0/0 Germ dies to CR 704.5f!
      let gGermDies := Idle.settle (mustApply gLwEnter p (.stackTriggers #[1, 0])) 30
      let germsOf (g : Game) := g.battlefield.filter fun o => o.printed.isToken && g.hasSubtype o .germ
      let eqA := namedPermanent gBothSurvive "Mirran Batterkull Test"
      let eqB := namedPermanent gGermDies "Mirran Batterkull Test"
      fmRoundtripOk fmPlusLiving &&
      (fmRebelTokensOf gBothSurvive ⟨0⟩).size == 1 &&
      (germsOf gBothSurvive).size == 1 &&
      eqA.attachedTo == some (germsOf gBothSurvive)[0]!.id &&
      (fmRebelTokensOf gGermDies ⟨0⟩).size == 1 &&
      (germsOf gGermDies).isEmpty &&
      eqB.attachedTo == some (fmRebelTokensOf gGermDies ⟨0⟩)[0]!.id
    | _ => false
  dupPrintedOk && printedPlusStaticOk && twoStaticsOk && stifleOneOk && livingWeaponCoexistOk

/-! ### 5. CR 616.1 Token-Creation Replacements & CR 301.5c / 701.3a–b Legal-Host Filtering -/

-- 5a. Token doubler (Anointed Procession) creates 2 Rebels and prompts interactive choice
-- (`Pending.resolutionChoice` / `.chooseObjects`) to choose which Rebel to attach to; both choices
-- work cleanly! Also verify CR 301.5c: when the opponent steals the Equipment mid-stack while P0
-- controls the doubler, P0 creates 2 Rebels and the Equipment's controller (P1) chooses which Rebel
-- the Equipment attaches to!
#guard
  let gDbl0 := addPermanent fmMain fmTokenDoubler ⟨0⟩ ⟨0⟩
  let (gDblStack, dblEqId) := fmPutToBattlefieldEtbStack gDbl0 fmPlainMirrodinEquipment ⟨0⟩
  let gDblPaused := mustApply (mustApply gDblStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let normalDoublerOk :=
    match gDblPaused.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      let rebels := fmRebelTokensOf gDblPaused ⟨0⟩
      p == ⟨0⟩ &&
      rebels.size == 2 &&
      spec.candidates.size == 2 &&
      spec.candidates.contains rebels[0]!.id &&
      spec.candidates.contains rebels[1]!.id &&
      -- Pick Rebel #1 (index 0)
      (let gPick0 := Idle.settle (mustApply gDblPaused ⟨0⟩ (.choosePermanents #[rebels[0]!.id])) 20
       (gPick0.object! dblEqId).attachedTo == some rebels[0]!.id &&
       gPick0.power rebels[0]! == 4 && gPick0.power rebels[1]! == 2) &&
      -- Pick Rebel #2 (index 1)
      (let gPick1 := Idle.settle (mustApply gDblPaused ⟨0⟩ (.choosePermanents #[rebels[1]!.id])) 20
       (gPick1.object! dblEqId).attachedTo == some rebels[1]!.id &&
       gPick1.power rebels[0]! == 2 && gPick1.power rebels[1]! == 4)
    | _ => false
  -- CR 301.5c: P1 steals the Equipment mid-stack while P0 controls the token doubler ->
  -- P0 creates 2 Rebels, and P1 (Equipment's controller!) receives the attach choice!
  let gStlDbl0 := addToHand (addPermanent (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmTokenDoubler ⟨0⟩ ⟨0⟩) fmStealArtifact ⟨1⟩
  let (gStlDblStack, stlDblEqId) := fmPutToBattlefieldEtbStack gStlDbl0 fmPlainMirrodinEquipment ⟨0⟩
  let stlSpId := (handCardNamed gStlDblStack ⟨1⟩ "Steal Mirran Gear Test").id
  let gStlDblPass := mustApply gStlDblStack ⟨0⟩ .pass
  let gStlDblCast := mustApply (proposeTargeted gStlDblPass ⟨1⟩ stlSpId (.permanent stlDblEqId)) ⟨1⟩ .pay
  let gStlDblResSteal := mustApply (mustApply gStlDblCast ⟨1⟩ .pass) ⟨0⟩ .pass
  let gStlDblPaused := mustApply (mustApply gStlDblResSteal ⟨0⟩ .pass) ⟨1⟩ .pass
  let stolenDoublerControllerChoosesOk :=
    match gStlDblPaused.pending with
    | .resolutionChoice chooser (.chooseObjects spec) =>
      let rebels := fmRebelTokensOf gStlDblPaused ⟨0⟩
      chooser == ⟨1⟩ &&
      rebels.size == 2 &&
      spec.candidates.size == 2 &&
      (let gFin := Idle.settle (mustApply gStlDblPaused ⟨1⟩ (.choosePermanents #[rebels[1]!.id])) 20
       gFin.controlledBy (gFin.object! stlDblEqId) ⟨1⟩ &&
       (gFin.object! stlDblEqId).attachedTo == some rebels[1]!.id &&
       gFin.power rebels[0]! == 2 &&
       gFin.power rebels[1]! == 4)
    | _ => false
  normalDoublerOk && stolenDoublerControllerChoosesOk

-- 5b. Extra noncreature Food token replacement creates 1 Rebel + 1 Food; legal-host filtering
-- excludes the noncreature Food (CR 301.5c / 701.3b) so the Equipment attaches directly to the
-- Rebel with ZERO spurious choice prompt!
-- Also verify: doubler + animated creature-Equipment and doubler + protection-from-artifacts
-- produce ZERO spurious choice prompt when no created token is a legal attachment host!
#guard
  -- (i) Extra Food + For Mirrodin! -> 1 Rebel + 1 Food, NO prompt, directly attached to Rebel!
  let gFd0 := addPermanent fmMain fmExtraFoodRepl ⟨0⟩ ⟨0⟩
  let (gFdStack, fdEqId) := fmPutToBattlefieldEtbStack gFd0 fmPlainMirrodinEquipment ⟨0⟩
  let gFdAfterPass := mustApply (mustApply gFdStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let extraFoodNoPromptOk :=
    gFdAfterPass.pending == .none &&
    (fmRebelTokensOf gFdAfterPass ⟨0⟩).size == 1 &&
    (fmFoodTokensOf gFdAfterPass ⟨0⟩).size == 1 &&
    (gFdAfterPass.object! fdEqId).attachedTo == some (fmRebelTokensOf gFdAfterPass ⟨0⟩)[0]!.id
  -- (ii) Token doubler + animated Equipment -> 2 Rebels, NO prompt, Equipment unattached!
  let gAniDbl0 := addToHand (addPermanent (fmEveryColor (fmEveryColor fmMain ⟨0⟩ 6) ⟨1⟩ 6) fmTokenDoubler ⟨0⟩ ⟨0⟩) fmAnimateArtifact ⟨1⟩
  let (gAniDblStack, aniDblEqId) := fmPutToBattlefieldEtbStack gAniDbl0 fmPlainMirrodinEquipment ⟨0⟩
  let aniSpId := (handCardNamed gAniDblStack ⟨1⟩ "Animate Mirran Gear Test").id
  let gAniDblPass := mustApply gAniDblStack ⟨0⟩ .pass
  let gAniDblCast := mustApply (proposeTargeted gAniDblPass ⟨1⟩ aniSpId (.permanent aniDblEqId)) ⟨1⟩ .pay
  let gAniDblResAni := mustApply (mustApply gAniDblCast ⟨1⟩ .pass) ⟨0⟩ .pass
  let gAniDblResFm := mustApply (mustApply gAniDblResAni ⟨0⟩ .pass) ⟨1⟩ .pass
  let animatedDoublerNoPromptOk :=
    gAniDblResFm.pending == .none &&
    (fmRebelTokensOf gAniDblResFm ⟨0⟩).size == 2 &&
    (gAniDblResFm.object! aniDblEqId).attachedTo.isNone
  -- (iii) Token doubler + red-creature protection from artifacts -> 2 Rebels, NO prompt, Equipment unattached!
  let gProtDbl0 := addPermanent (addPermanent fmMain fmTokenDoubler ⟨0⟩ ⟨0⟩) fmRedProtArtifacts ⟨0⟩ ⟨0⟩
  let (gProtDblStack, protDblEqId) := fmPutToBattlefieldEtbStack gProtDbl0 fmPlainMirrodinEquipment ⟨0⟩
  let gProtDblRes := mustApply (mustApply gProtDblStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let protDoublerNoPromptOk :=
    gProtDblRes.pending == .none &&
    (fmRebelTokensOf gProtDblRes ⟨0⟩).size == 2 &&
    (gProtDblRes.object! protDblEqId).attachedTo.isNone
  extraFoodNoPromptOk && animatedDoublerNoPromptOk && protDoublerNoPromptOk

-- 5c. Token-type replacement (Divine Visitation -> 4/4 Angel gets equipped; Gilded Mirror ->
-- noncreature Treasure is created and stays unequipped), plus non-commuting CR 616.1 doubler +
-- extra Food replacement pausing for ordering and then offering ONLY the 2 legal Rebels (not Foods)!
#guard
  -- (i) Divine Visitation-style replacement -> 4/4 white Angel token created and equipped (+2/+2 -> 6/6)!
  let gAng0 := addPermanent fmMain fmAngelRepl ⟨0⟩ ⟨0⟩
  let (gAngStack, angEqId) := fmPutToBattlefieldEtbStack gAng0 fmPlainMirrodinEquipment ⟨0⟩
  let gAngDone := Idle.settle gAngStack 20
  let angelReplOk :=
    (fmRebelTokensOf gAngDone ⟨0⟩).isEmpty &&
    match (fmAngelTokensOf gAngDone ⟨0⟩)[0]? with
    | some ang =>
      (fmAngelTokensOf gAngDone ⟨0⟩).size == 1 &&
      (gAngDone.object! angEqId).attachedTo == some ang.id &&
      gAngDone.power ang == 6 &&
      gAngDone.toughness ang == 6
    | none => false
  -- (ii) All tokens become Treasure (noncreature) -> Treasure created, Equipment stays unattached!
  let gTr0 := addPermanent fmMain fmAllToTreasureRepl ⟨0⟩ ⟨0⟩
  let (gTrStack, trEqId) := fmPutToBattlefieldEtbStack gTr0 fmPlainMirrodinEquipment ⟨0⟩
  let gTrDone := Idle.settle gTrStack 20
  let treasureReplOk :=
    (fmRebelTokensOf gTrDone ⟨0⟩).isEmpty &&
    (fmTreasureTokensOf gTrDone ⟨0⟩).size == 1 &&
    (gTrDone.object! trEqId).attachedTo.isNone
  -- (iii) Non-commuting Doubler + Extra Food:
  --   Extra Food first -> (1 Rebel + 1 Food) × 2 = 2 Rebels + 2 Foods, attach prompt lists ONLY the 2 Rebels!
  --   Doubler first -> (1 Rebel × 2) + 1 Food = 2 Rebels + 1 Food, attach prompt lists ONLY the 2 Rebels!
  let gNc0 := addPermanent (addPermanent fmMain fmTokenDoubler ⟨0⟩ ⟨0⟩) fmExtraFoodRepl ⟨0⟩ ⟨0⟩
  let (gNcStack, ncEqId) := fmPutToBattlefieldEtbStack gNc0 fmPlainMirrodinEquipment ⟨0⟩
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
            let rs := fmRebelTokensOf gStep ⟨0⟩
            let fs := fmFoodTokensOf gStep ⟨0⟩
            rs.size == 2 &&
            fs.size == expectedFoods &&
            spec.candidates.size == 2 &&
            spec.candidates.all (fun cid => rs.any (·.id == cid)) &&
            (let gFin := Idle.settle (mustApply gStep ⟨0⟩ (.choosePermanents #[rs[1]!.id])) 20
             (gFin.object! ncEqId).attachedTo == some rs[1]!.id)
          | _ => false
        checkAttachChoice gExFirst 2 && checkAttachChoice gDbFirst 1
      | _, _ => false
    | _ => false
  angelReplOk && treasureReplOk && nonCommutingOk

/-! ### 6. CR 613 Layers 1a, 3, and 6 & Face-Down Masking (CR 708.2a / 708.8) -/

-- 6a. Layer 1a copy (Sculpting Steel & token copy trigger For Mirrodin! on ETB) and Layer 3
-- text-change immunity (CR 612.2: changing BOTH color word `red → blue` AND creature type
-- `Rebel → Elf` still creates a 2/2 RED REBEL creature token!).
#guard
  -- (i) Sculpting Steel entering as a copy of Mirran Blade triggers For Mirrodin! and attaches to its Rebel!
  let gCp0 := addToHand (addPermanent (fmEveryColor fmMain ⟨0⟩ 6) fmPlainMirrodinEquipment ⟨0⟩ ⟨0⟩) fmSculptingSteel ⟨0⟩
  let origEqId := (namedPermanent gCp0 "Mirran Blade Test").id
  let steelCardId := (handCardNamed gCp0 ⟨0⟩ "Mirran Sculpting Steel Test").id
  let gCpCast := mustApply (mustApply gCp0 ⟨0⟩ (.cast steelCardId)) ⟨0⟩ .pay
  let gCpPrompt := mustApply (mustApply gCpCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpDone : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origEqId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 30
      | none => Idle.settle gCpPrompt 30
    | _ => Idle.settle gCpPrompt 30
  let copyEq? := gCpDone.battlefield.find? fun o => o.id != origEqId && gCpDone.name o == "Mirran Blade Test"
  let copyOk :=
    match copyEq?, (fmRebelTokensOf gCpDone ⟨0⟩)[0]? with
    | some cpEq, some rebel =>
      (fmRebelTokensOf gCpDone ⟨0⟩).size == 1 &&
      cpEq.attachedTo == some rebel.id &&
      gCpDone.colors rebel == ColorSet.singleton .red &&
      gCpDone.power rebel == 4 &&
      gCpDone.toughness rebel == 4
    | _, _ => false
  -- (ii) Token copy of a For Mirrodin! Equipment (CR 707.2) also triggers For Mirrodin! on ETB!
  let gTokCp0 := addPermanent fmMain fmPlainMirrodinEquipment ⟨0⟩ ⟨0⟩
  let tokSrcId := (namedPermanent gTokCp0 "Mirran Blade Test").id
  let gTokCp1 := gTokCp0.applyAbilityEffect ⟨0⟩
    { body := .create (.tokens .you (.const 1) (.copyOf (.inZones .battlefield (.sameAs .this)) #[]) {}) }
    #[] (some tokSrcId)
  let gTokCpDone := Idle.settle (fmStackWaitingTriggers (gTokCp1.receivePriority gTokCp1.activePlayer)) 30
  let tokCopyEq? := gTokCpDone.battlefield.find? fun o => o.id != tokSrcId && o.printed.isToken && gTokCpDone.name o == "Mirran Blade Test"
  let tokenCopyOk :=
    match tokCopyEq?, (fmRebelTokensOf gTokCpDone ⟨0⟩)[0]? with
    | some tEq, some rebel =>
      (fmRebelTokensOf gTokCpDone ⟨0⟩).size == 1 &&
      tEq.attachedTo == some rebel.id &&
      gTokCpDone.colors rebel == ColorSet.singleton .red &&
      gTokCpDone.power rebel == 4 &&
      gTokCpDone.toughness rebel == 4
    | _, _ => false
  -- (ii-b) Casting `Create a colorless Equipment artifact token with for Mirrodin!.` and
  -- `Create a token that's a copy of target artifact you control, except it has for Mirrodin!.`
  -- both create Equipment tokens that trigger For Mirrodin! and attach to their 2/2 red Rebel!
  let gForgeTok0 := addToHand (fmEveryColor fmMain ⟨0⟩ 6) fmTokenWithForMirrodin ⟨0⟩
  let forgeTokCid := (handCardNamed gForgeTok0 ⟨0⟩ "Forge Rebel Blade Test").id
  let gForgeTokDone := Idle.settle (mustApply (mustApply gForgeTok0 ⟨0⟩ (.cast forgeTokCid)) ⟨0⟩ .pay) 30
  let forgedEq? := gForgeTokDone.battlefield.find? fun o => o.printed.isToken && gForgeTokDone.isEquipment o
  let forgedTokenOk :=
    match forgedEq?, (fmRebelTokensOf gForgeTokDone ⟨0⟩)[0]? with
    | some fEq, some rebel =>
      (fmRebelTokensOf gForgeTokDone ⟨0⟩).size == 1 &&
      fEq.attachedTo == some rebel.id &&
      gForgeTokDone.colors rebel == ColorSet.singleton .red
    | _, _ => false
  let gCopyMod0 := addToHand (addPermanent (fmEveryColor fmMain ⟨0⟩ 6) fmPlainEquipment ⟨0⟩ ⟨0⟩) fmCopyModWithForMirrodin ⟨0⟩
  let plainEqId := (namedPermanent gCopyMod0 "Plain Mirran Sword Test").id
  let copyModCid := (handCardNamed gCopyMod0 ⟨0⟩ "Mirror Mirran Blade Test").id
  let gCopyModDone := Idle.settle (mustApply (proposeTargeted gCopyMod0 ⟨0⟩ copyModCid (.permanent plainEqId)) ⟨0⟩ .pay) 30
  let copyModEq? := gCopyModDone.battlefield.find? fun o => o.id != plainEqId && o.printed.isToken && gCopyModDone.isEquipment o
  let copyModOk :=
    match copyModEq?, (fmRebelTokensOf gCopyModDone ⟨0⟩)[0]? with
    | some cmEq, some rebel =>
      (fmRebelTokensOf gCopyModDone ⟨0⟩).size == 1 &&
      cmEq.attachedTo == some rebel.id &&
      gCopyModDone.power rebel == 3 &&
      gCopyModDone.toughness rebel == 3
    | _, _ => false
  -- (iii) Layer 3 Text-Change immunity (CR 612.1 / 612.2): replacing BOTH `red → blue` AND
  -- `Rebel → Elf` does NOT alter For Mirrodin!'s 2/2 red Rebel token!
  let (gTcStack, tcEqId) := fmPutToBattlefieldEtbStack fmMain fmPlainMirrodinEquipment ⟨0⟩
  let gTcMid1 := gTcStack.createEffect (.layered (.objects #[tcEqId]) (.text (.replaceColorWord .red .blue)) .untilEndOfTurn)
  let gTcMid2 := gTcMid1.createEffect (.layered (.objects #[tcEqId]) (.text (.replaceCreatureType .rebel .elf)) .untilEndOfTurn)
  let gTcDone := Idle.settle gTcMid2 20
  let textChangeOk :=
    match (fmRebelTokensOf gTcDone ⟨0⟩)[0]? with
    | some rebel =>
      gTcDone.colors rebel == ColorSet.singleton .red &&
      gTcDone.hasSubtype rebel .rebel &&
      !gTcDone.hasSubtype rebel .elf &&
      (gTcDone.object! tcEqId).attachedTo == some rebel.id
    | none => false
  copyOk && tokenCopyOk && forgedTokenOk && copyModOk && textChangeOk

-- 6b. Layer 6 grants: Emblem grant, Max speed (incl. CR 702.178b non-battlefield guard),
-- Solved Case granting For Mirrodin! to Equipment, ∞ (Infinity) harness, and Backup granting
-- the For Mirrodin! keyword!
#guard
  -- (i) Emblem granting `Equipment you control have for Mirrodin!.` triggers on plain Equipment ETB
  let emblemDef : CardDef := {
    name := "For Mirrodin! Emblem"
    types := #[]
    staticAbilities := fmStaticEquipmentGrant.staticAbilities
  }
  let gEmb0 := fmMain.createCommandObject ⟨0⟩ emblemDef
  let (gEmbStack, embEqId) := fmPutToBattlefieldEtbStack gEmb0 fmPlainEquipment ⟨0⟩
  let gEmbDone := Idle.settle gEmbStack 20
  let emblemOk :=
    gEmbStack.stack.size == 1 &&
    match (fmRebelTokensOf gEmbDone ⟨0⟩)[0]? with
    | some rebel => (gEmbDone.object! embEqId).attachedTo == some rebel.id
    | none => false
  -- (ii) `Max speed — For Mirrodin!`: does NOT trigger at speed 3, DOES trigger at speed 4,
  -- and does NOT grant For Mirrodin! while in hand (CR 702.178b)!
  let gSp3 := fmMain.record (GameEvent.speedSet fmMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))
  let gSp4 := fmMain.record (GameEvent.speedSet fmMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))
  let (gMs3Stack, _) := fmPutToBattlefieldEtbStack gSp3 fmMaxSpeedEquip ⟨0⟩
  let (gMs4Stack, ms4EqId) := fmPutToBattlefieldEtbStack gSp4 fmMaxSpeedEquip ⟨0⟩
  let gMs4Done := Idle.settle gMs4Stack 20
  let gMsHand := addToHand gSp4 fmMaxSpeedEquip ⟨0⟩
  let msHandObj := handCardNamed gMsHand ⟨0⟩ "Speed Halberd Test"
  let maxSpeedOk :=
    gMs3Stack.stack.isEmpty &&
    gMs4Stack.stack.size == 1 &&
    match (fmRebelTokensOf gMs4Done ⟨0⟩)[0]? with
    | some rebel =>
      (gMs4Done.object! ms4EqId).attachedTo == some rebel.id &&
      !gMsHand.hasSimpleKeyword msHandObj (.mechanic .forMirrodin)
    | none => false
  -- (iii) `Solved — Equipment you control have for Mirrodin!.`: inactive before solved, active once solved!
  let gSol0 := addPermanent fmMain fmSolvedCase ⟨0⟩ ⟨0⟩
  let solCaseId := (namedPermanent gSol0 "Case of the Mirran Resistance Test").id
  let (gSolUnsolvedStack, _) := fmPutToBattlefieldEtbStack gSol0 fmPlainEquipment ⟨0⟩
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let (gSolSolvedStack, solEqId) := fmPutToBattlefieldEtbStack gSol1 fmPlainEquipment ⟨0⟩
  let gSolSolvedDone := Idle.settle gSolSolvedStack 20
  let solvedOk :=
    gSolUnsolvedStack.stack.isEmpty &&
    gSolSolvedStack.stack.size == 1 &&
    match (fmRebelTokensOf gSolSolvedDone ⟨0⟩)[0]? with
    | some rebel => (gSolSolvedDone.object! solEqId).attachedTo == some rebel.id
    | none => false
  -- (iv) `∞ — For Mirrodin!`: unharnessed lacks keyword, harnessed has keyword
  let gInf0 := addPermanent fmMain fmInfinityEquip ⟨0⟩ ⟨0⟩
  let infId := (namedPermanent gInf0 "Harnessed Halberd Test").id
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    !gInf0.hasSimpleKeyword (gInf0.object! infId) (.mechanic .forMirrodin) &&
    gInf1.hasSimpleKeyword (gInf1.object! infId) (.mechanic .forMirrodin)
  -- (v) Backup 1 grants `For Mirrodin!` keyword to target creature until end of turn
  let gBk0 := addPermanent (addToHand (fmEveryColor fmMain ⟨0⟩ 6) fmBackupCreature ⟨0⟩) fmVanillaBear ⟨0⟩ ⟨0⟩
  let bkBearId := (namedPermanent gBk0 "Mirran Bear Test").id
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Mirran Trainer Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let gBkEtb := fmStackWaitingTriggers (mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass)
  let gBkResolved :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 30
    | _ => Idle.settle gBkEtb 30
  let backupOk :=
    gBkResolved.hasSimpleKeyword (gBkResolved.object! bkBearId) (.mechanic .forMirrodin) &&
    (fmRebelTokensOf gBkResolved ⟨0⟩).size == 1
  emblemOk && maxSpeedOk && solvedOk && infinityOk && backupOk

-- 6c. Layer 6 removals (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps,
-- CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies, and `with` / `without for Mirrodin!`
-- predicates (battlefield & graveyard)!
#guard
  -- (i) Entering under `Artifacts lose all abilities` or `Equipment lose for Mirrodin!.` suppresses ETB trigger!
  let gNoAll0 := addPermanent fmMain fmStaticLoseAllArtifacts ⟨0⟩ ⟨0⟩
  let (gNoAllStack, _) := fmPutToBattlefieldEtbStack gNoAll0 fmPlainMirrodinEquipment ⟨0⟩
  let gNoFm0 := addPermanent fmMain fmStaticLoseForMirrodin ⟨0⟩ ⟨0⟩
  let (gNoFmStack, _) := fmPutToBattlefieldEtbStack gNoFm0 fmPlainMirrodinEquipment ⟨0⟩
  let removalsSuppressOk := gNoAllStack.stack.isEmpty && gNoFmStack.stack.isEmpty
  -- (ii) CR 613.7a timestamps: lose For Mirrodin! THEN grant For Mirrodin! -> triggers; grant THEN lose -> does NOT!
  let gTsA := addPermanent (addPermanent fmMain fmStaticLoseForMirrodin ⟨0⟩ ⟨0⟩) fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gTsAStack, _) := fmPutToBattlefieldEtbStack gTsA fmPlainEquipment ⟨0⟩
  let gTsB := addPermanent (addPermanent fmMain fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩) fmStaticLoseForMirrodin ⟨0⟩ ⟨0⟩
  let (gTsBStack, _) := fmPutToBattlefieldEtbStack gTsB fmPlainEquipment ⟨0⟩
  let timestampsOk := gTsAStack.stack.size == 1 && gTsBStack.stack.isEmpty
  -- (iii) CR 101.2 `cantHaveKeywords`: suppresses both printed and later-granted For Mirrodin!!
  let gCh0 := addPermanent (addPermanent fmMain fmCantHaveForMirrodin ⟨1⟩ ⟨1⟩) fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩
  let (gChStack, _) := fmPutToBattlefieldEtbStack gCh0 fmPlainMirrodinEquipment ⟨0⟩
  let cantHaveOk := gChStack.stack.isEmpty
  -- (iv) CR 613.8 Layer 6 dependency: `Artifacts with for Mirrodin! have indestructible.` sees
  -- `Equipment you control have for Mirrodin!.` regardless of entry order!
  let gDepA := addPermanent (addPermanent (addPermanent fmMain fmPredDepIndestructible ⟨0⟩ ⟨0⟩)
    fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩) fmPlainEquipment ⟨0⟩ ⟨0⟩
  let gDepB := addPermanent (addPermanent (addPermanent fmMain fmStaticEquipmentGrant ⟨0⟩ ⟨0⟩)
    fmPredDepIndestructible ⟨0⟩ ⟨0⟩) fmPlainEquipment ⟨0⟩ ⟨0⟩
  let depOk :=
    gDepA.hasIndestructible (namedPermanent gDepA "Plain Mirran Sword Test") &&
    gDepB.hasIndestructible (namedPermanent gDepB "Plain Mirran Sword Test")
  -- (v) `with for Mirrodin!` / `without for Mirrodin!` predicates + selective `loseKeywords` spell
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent (fmEveryColor fmMain ⟨0⟩ 6)
    fmPredBuff ⟨0⟩ ⟨0⟩) fmWithoutCantBlock ⟨0⟩ ⟨0⟩) fmNonEquipmentCreature ⟨1⟩ ⟨1⟩) fmVanillaBear ⟨1⟩ ⟨1⟩
  let predCr := namedPermanent gPred0 "Mirran Automaton Test"
  let predBear := namedPermanent gPred0 "Mirran Bear Test"
  let predBeforeOk :=
    gPred0.power predCr == 3 &&
    gPred0.power predBear == 2 &&
    gPred0.mayDeclareAsBlocker predCr &&
    !gPred0.mayDeclareAsBlocker predBear
  -- Cast `Strip Mirrodin Test` on Mirran Automaton -> loses For Mirrodin! until EOT!
  let gPredHand := addToHand gPred0 fmLoseForMirrodinSpell ⟨0⟩
  let stripId := (handCardNamed gPredHand ⟨0⟩ "Strip Mirrodin Test").id
  let gPredAfter := Idle.settle (mustApply (proposeTargeted gPredHand ⟨0⟩ stripId (.permanent predCr.id)) ⟨0⟩ .pay) 20
  let predAfterOk :=
    gPredAfter.power (gPredAfter.object! predCr.id) == 2 &&
    !gPredAfter.mayDeclareAsBlocker (gPredAfter.object! predCr.id)
  -- Graveyard `hasKeyword` check
  let gGy := addToGraveyard fmMain fmPlainMirrodinEquipment ⟨0⟩
  let gyObj := gGy.object! (gGy.player ⟨0⟩).graveyard[0]!
  let gyPredOk := gGy.hasSimpleKeyword gyObj (.mechanic .forMirrodin)
  removalsSuppressOk && timestampsOk && cantHaveOk && depOk && predBeforeOk && predAfterOk && gyPredOk

-- 6d. Face-down Morph masking (CR 708.2a / 708.8):
-- Casting Hidden Halberd face down for {3} does NOT trigger For Mirrodin!; turning it face up
-- for {1} does NOT trigger For Mirrodin! either (it didn't enter the battlefield)!
#guard
  let gM0 := addToHand (fmEveryColor fmMain ⟨0⟩ 8) fmMorphMirrodinEquipment ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Hidden Halberd Test").id
  let gMCast := mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let gMRes := fmStackWaitingTriggers (mustApply (mustApply gMCast ⟨0⟩ .pass) ⟨1⟩ .pass)
  let mPerm := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let faceDownNoTrig :=
    gMRes.stack.isEmpty &&
    (fmRebelTokensOf gMRes ⟨0⟩).isEmpty &&
    mPerm.isSome
  let faceUpNoTrig :=
    match mPerm with
    | some mp =>
      let gTurnUp := Idle.settle (mustApply (mustApply gMRes ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
      !(gTurnUp.object! mp.id).status.faceDown &&
      gTurnUp.hasSimpleKeyword (gTurnUp.object! mp.id) (.mechanic .forMirrodin) &&
      (fmRebelTokensOf gTurnUp ⟨0⟩).isEmpty
    | none => false
  faceDownNoTrig && faceUpNoTrig

/-! ### 7. CR 603.2d Trigger Doubling, Multiplayer (3-Player FFA & 2HG), & Replay Determinism -/

#guard
  -- (i) Panharmonicon doubles For Mirrodin! ETB trigger (2 triggers -> 2 Rebels, attached to Rebel #2)!
  let gPan0 := addPermanent fmMain fmPanharmonicon ⟨0⟩ ⟨0⟩
  let (gPanStack, panEqId) := fmPutToBattlefieldEtbStack gPan0 fmPlainMirrodinEquipment ⟨0⟩
  let gPanDone := Idle.settle gPanStack 30
  let panharmoniconOk :=
    gPanStack.stack.size == 2 &&
    (fmRebelTokensOf gPanDone ⟨0⟩).size == 2 &&
    (gPanDone.object! panEqId).attachedTo == some (fmRebelTokensOf gPanDone ⟨0⟩)[1]!.id
  -- (ii) Attack-trigger-only doubler does NOT double For Mirrodin! (1 trigger -> 1 Rebel)!
  let gAtk0 := addPermanent fmMain fmAttackDoubler ⟨0⟩ ⟨0⟩
  let (gAtkStack, _) := fmPutToBattlefieldEtbStack gAtk0 fmPlainMirrodinEquipment ⟨0⟩
  let gAtkDone := Idle.settle gAtkStack 20
  let attackDoublerNoDoubleOk :=
    gAtkStack.stack.size == 1 &&
    (fmRebelTokensOf gAtkDone ⟨0⟩).size == 1
  -- (iii) Artifact-and-creature ETB suppressor suppresses For Mirrodin! (0 triggers -> 0 Rebels)!
  let gSup0 := addPermanent fmMain fmEtbSuppressor ⟨1⟩ ⟨1⟩
  let (gSupStack, _) := fmPutToBattlefieldEtbStack gSup0 fmPlainMirrodinEquipment ⟨0⟩
  let etbSuppressOk := gSupStack.stack.isEmpty
  -- (iv) 3-player FFA: Equipment entering under nonactive player P1 creates Rebel under P1
  -- and attaches to P1's Rebel; if P1 concedes while trigger is on stack (CR 800.4a), trigger
  -- is removed and no Rebel is created!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let opps3 := g3p0.livingOpponents ap3
  let opp3A := opps3[0]!.id
  let (g3pStack, eq3Id) := fmPutToBattlefieldEtbStack g3p0 fmPlainMirrodinEquipment opp3A
  let g3pDone := Idle.settle g3pStack 20
  let threePlayerOk :=
    (fmRebelTokensOf g3pDone ap3).isEmpty &&
    match (fmRebelTokensOf g3pDone opp3A)[0]? with
    | some rebel =>
      (fmRebelTokensOf g3pDone opp3A).size == 1 &&
      (g3pDone.object! eq3Id).attachedTo == some rebel.id
    | none => false
  let g3pConcede := Idle.settle (mustApply g3pStack opp3A .concede) 20
  let threePlayerDepartedOk :=
    !g3pConcede.over &&
    !g3pConcede.stillInGame opp3A &&
    (fmRebelTokensOf g3pConcede opp3A).isEmpty &&
    (fmRebelTokensOf g3pConcede ap3).isEmpty
  -- (v) Two-Headed Giant (CR 810.5): Equipment entering under teammate P0 creates the 2/2 red Rebel
  -- strictly under P0's control (NOT teammate's control) and attaches P0's Equipment to P0's Rebel!
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let (g2hStack, eq2hId) := fmPutToBattlefieldEtbStack g2h0 fmPlainMirrodinEquipment p0
  let g2hDone := Idle.settle g2hStack 20
  let twoHgOk :=
    (fmRebelTokensOf g2hDone mate).isEmpty &&
    match (fmRebelTokensOf g2hDone p0)[0]? with
    | some rebel =>
      (fmRebelTokensOf g2hDone p0).size == 1 &&
      (g2hDone.object! eq2hId).attachedTo == some rebel.id
    | none => false
  -- (vi) `Game.replayEvents` determinism across cast + For Mirrodin! + interactive Doubling Season choice
  let gRep0 := addToHand (addPermanent (fmEveryColor fmMain ⟨0⟩ 6) fmTokenDoubler ⟨0⟩ ⟨0⟩) fmHexgoldHalberd ⟨0⟩
  let repCardId := (handCardNamed gRep0 ⟨0⟩ "Hexgold Halberd Test").id
  let gRepStack := fmCastToEtbStack gRep0 ⟨0⟩ repCardId
  let gRepPaused := mustApply (mustApply gRepStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let repRebels := fmRebelTokensOf gRepPaused ⟨0⟩
  let gRepEnd := Idle.settle (mustApply gRepPaused ⟨0⟩ (.choosePermanents #[repRebels[1]!.id])) 20
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    (fmRebelTokensOf replayed ⟨0⟩).size == 2 &&
    (namedPermanent replayed "Hexgold Halberd Test").attachedTo == some repRebels[1]!.id
  panharmoniconOk && attackDoublerNoDoubleOk && etbSuppressOk &&
    threePlayerOk && threePlayerDepartedOk && twoHgOk && replayOk

end Mtg.Engine.Tests
