import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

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

namespace Mtg.Engine.Tests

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
  CountedKeyword.fabricate.displayOffset == 19 &&
  (KeywordAbility.counted .fabricate 2).displayOrder == 137 &&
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

end Mtg.Engine.Tests
