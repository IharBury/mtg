import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Outlast (CR 702.107)

End-to-end parser, canonical `ToOracle` round-trip, and runtime gameplay tests
covering every aspect of CR 702.107 (`702.107a`):
- Parser, AST, `ParamKeywordTag.outlast`, `ActivationMechanicTag.outlast`,
  `KeywordAbility.outlast`, `KeywordAbility.outlastCosts`, `KeywordAbility.hasOutlast`,
  `KeywordAbility.isCumulative`, `KeywordAbility.matchesTag`, `KeywordAbility.displayOrder`,
  `KeywordAbility.expand`, `ActivatedAbility.outlastAbility`, `ActivatedAbility.isOutlast`,
  `ActivatedAbility.isManaAbility = false`, `HasTextChange` (mana-symbol immunity vs.
  color-word and creature-type transformation inside non-mana costs), negative invalid parse
  guards, and `renderFullOracle` structural `BEq CardDef` round-trips across classic Khans of
  Tarkir Outlast cards with reminder text, `Outlast {0}`, `Outlast {X}`, non-mana Outlast costs
  (`Outlast—Pay 2 life.`, `Outlast—Discard a card.`, `Outlast—{1}, Discard a card.`,
  `Outlast—Sacrifice a Goblin.`, `Outlast—Tap an untapped creature you control.`), dual distinct
  Outlast costs, static/tribal/Equipment/Aura/temporary/token/mechanic-label (`Max speed —`,
  `Solved —`, `∞ —`)/Backup grants, keyword-predicate (`with` / `without outlast`),
  `loseKeywords`, and `cantHaveKeywords` Oracle forms
- CR 702.107a / 302.6 / 307.5 / 602 / 605.1a core gameplay: summoning sickness blocks Outlast
  on entry turn; Haste (CR 702.10b) and `activateAsThoughHaste` (*Thousand-Year Elixir*) bypass
  summoning sickness; next turn Outlast pays `[cost]` and `{T}`, places a non-mana activated
  ability on the stack with a priority window before counter placement, and puts a `+1/+1`
  counter on the creature on resolution; sorcery-speed timing works in both precombat and
  postcombat main phases with an empty stack and is rejected during upkeep, draw, combat, end
  step, opponent's turn, or with any spell/ability on the stack; already-tapped creatures
  cannot activate Outlast (CR 118.3), while untapping mid-main-phase permits activating Outlast
  multiple times in the same turn; `Outlast {0}` and `Outlast {X}`
- Non-mana Outlast costs (pay life, discard, mana + discard, sacrifice subtype, tap another
  untapped creature excluding self), insufficient-resource rejection, proposal reversal leaving
  the creature untapped (CR 602.2 / 734.1), fail-closed repeated `{T}` (`Outlast—{T}.`, CR 118.3)
  and unmodeled `{Q}` (`Outlast—{Q}.`), and coexistence of `Outlast {W}` alongside an explicit
  printed `"{W}, {T}: Put a +1/+1 counter on this creature. Activate only as a sorcery."`
- Counter, SBA, and Abzan lord interactions: CR 616.1 counter replacements (*Hardened Scales*,
  *Doubling Season*, and interactive non-commuting ordering yielding 3 vs. 4 counters), CR 101.2
  `cantHaveCountersPutOn` (*Solemnity* — activation succeeds and resolves placing 0 counters),
  CR 704.5q `+1/+1` and `-1 / -1` counter annihilation SBA, and Abzan `+1/+1` counter lord synergy
  (*Abzan Falconer* style)
- Mid-stack & CR 113.7a / 400.7 / 609.3 / 700.7 / 702.26b edge cases: *Stifle* countering
  Outlast (cost stays paid, creature stays tapped, 0 counters), losing all abilities mid-stack
  (CR 113.7a — still places counter), destroy/bounce/exile/blink before resolution (CR 400.7 /
  609.3 — no counter on old or new object), phasing out before resolution (CR 702.26b), control
  change mid-stack (`.this` remains on battlefield so counter is still placed), and noncreature
  permanents with Outlast (CR 700.7 / 302.6 — Artifact & uncrewed Vehicle have no summoning
  sickness on entry turn and still receive a `+1/+1` counter)
- Multiple distinct Outlast instances (CR 113.2c), activated-ability cost reductions
  (*Training Grounds* style, CR 602.2b / 601.2f), and activation locks (`cantActivateAbilities`
  via Aura/enchantment)
- CR 613 Layers 1a, 3, and 6 & face-down masking (CR 708.2a / 708.8): clones & token copies
  (CR 707.2), Layer 3 text changes (CR 612.2: mana-cost immunity vs. color-word/creature-type
  transformation in non-mana Outlast costs), Layer 6 grants (static, Equipment, Aura, Emblem,
  temporary, `Max speed —` incl. CR 702.178b non-battlefield guard, `Solved —`, `∞ —`, Backup,
  and `copyActivatedFrom` *Necrotic Ooze* copying Outlast from graveyard), Layer 6 removals
  (`loseAllAbilities`, selective `loseKeywords`), CR 613.7a timestamps, CR 101.2
  `cantHaveKeywords`, CR 613.8 Layer 6 dependencies, `"with"`/`"without outlast"` predicates
  (battlefield & graveyard), and Morph face-down masking
- 3-player FFA multiplayer (incl. CR 800.4a controller departure), Two-Headed Giant per-head
  control & mana isolation (CR 810.5), and `Game.replayEvents` determinism
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def olMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def olEveryColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  [Color.white, .blue, .black, .red, .green].foldl (fun acc c => withMana acc p c n) g

private def olRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-- Advance from `g` to `p`'s next precombat main phase (clearing summoning sickness for
permanents `p` controlled before that turn began). -/
private def olNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      let g' := applyIdle g
      if g'.step == .precombatMain && g'.activePlayer == p && g'.priority == p && g'.pending == .none then
        g'
      else go g' n
  go g 80

/-- Advance from `g` to a target `Step` during `p`'s turn with `p` holding priority. -/
private def olAdvanceToStep (g : Game) (p : PlayerId) (targetStep : Step) : Game :=
  let rec go (g : Game) : Nat → Game
    | 0 => g
    | n + 1 =>
      if g.step == targetStep && g.activePlayer == p && g.priority == p && g.pending == .none then g
      else go (applyIdle g) n
  go g 80

/-- Find the first Outlast activated-ability index on `o` in `g`. -/
private def olOutlastIdx? (g : Game) (o : GameObject) : Option Nat :=
  (g.activatedAbilitiesOf o).findIdx? (·.isOutlast)

/-- Activate the `k`-th Outlast ability of permanent `oid` for player `p`, pay its mana cost,
and return the game state with Outlast sitting on the stack (before resolution). -/
private def olActivateManaOnlyToStack (g : Game) (p : PlayerId) (oid : ObjectId) (abIdx : Nat) : Game :=
  let g1 := mustApply g p (.activate oid abIdx)
  match g1.pending with
  | .activateManaAbilities _ => mustApply g1 p .pay
  | _ => g1

/-- Place a permanent on the battlefield with summoning sickness explicitly configured. -/
private def olAddPerm (g : Game) (c : CardDef) (ctrl : PlayerId) (sick : Bool := false) : Game × ObjectId :=
  let g1 := insertObject g c ctrl .battlefield (some ctrl) { summoningSick := sick }
  (g1, g1.battlefield.back!.id)

/-! ### Test Card Fixtures -/

private def olAbzanFalconer : CardDef :=
  fromOracle [
    "Abzan Falconer Outlast Test", "{2}{W}", "Creature — Human Soldier", "2/3",
    "Outlast {W} ({W}, {T}: Put a +1/+1 counter on this creature. Outlast only as a sorcery.)",
    "Each creature you control with a +1/+1 counter on it has flying."
  ]

private def olAinokBondKin : CardDef :=
  fromOracle [
    "Ainok Bond-Kin Outlast Test", "{1}{W}", "Creature — Dog Soldier", "2/1",
    "Outlast {1}{W} ({1}{W}, {T}: Put a +1/+1 counter on this creature. Outlast only as a sorcery.)",
    "Each creature you control with a +1/+1 counter on it has first strike."
  ]

private def olTuskguardCaptain : CardDef :=
  fromOracle [
    "Tuskguard Captain Outlast Test", "{2}{G}", "Creature — Human Warrior", "2/3",
    "Outlast {G}",
    "Each creature you control with a +1/+1 counter on it has trample."
  ]

private def olPlainWhite : CardDef :=
  fromOracle [
    "Outlast Squire Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Outlast {W}"
  ]

private def olCost2W : CardDef :=
  fromOracle [
    "Expensive Outlast Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Outlast {2}{W}"
  ]

private def olCost0 : CardDef :=
  fromOracle [
    "Free Outlast Test", "{1}{W}", "Creature — Human Soldier", "1/1",
    "Outlast {0}"
  ]

private def olCostX : CardDef :=
  fromOracle [
    "Variable Outlast Test", "{1}{W}", "Creature — Human Soldier", "1/1",
    "Outlast {X}"
  ]

private def olHasteOutlast : CardDef :=
  fromOracle [
    "Swift Outlast Test", "{1}{R}", "Creature — Human Warrior", "2/2",
    "Haste",
    "Outlast {W}"
  ]

private def olDualDistinct : CardDef :=
  fromOracle [
    "Dual Outlast Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Outlast {W}",
    "Outlast {1}{B}"
  ]

private def olCoexistExplicit : CardDef :=
  fromOracle [
    "Coexist Outlast Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Outlast {W}",
    "{W}, {T}: Put a +1/+1 counter on this creature. Activate only as a sorcery."
  ]

private def olPayLifeOutlast : CardDef :=
  fromOracle [
    "Blood Outlast Test", "{1}{B}", "Creature — Human Warrior", "2/2",
    "Outlast—Pay 2 life."
  ]

private def olDiscardOutlast : CardDef :=
  fromOracle [
    "Mind Outlast Test", "{1}{B}", "Creature — Human Wizard", "2/2",
    "Outlast—Discard a card."
  ]

private def olManaDiscardOutlast : CardDef :=
  fromOracle [
    "Mana Discard Outlast Test", "{1}{U}", "Creature — Human Wizard", "2/2",
    "Outlast—{1}, Discard a card."
  ]

private def olDiscardWhiteOutlast : CardDef :=
  fromOracle [
    "White Discard Outlast Test", "{1}{W}", "Creature — Human Cleric", "2/2",
    "Outlast—Discard a white card."
  ]

private def olSacGoblinOutlast : CardDef :=
  fromOracle [
    "Goblin Outlast Test", "{1}{R}", "Creature — Goblin Warrior", "2/2",
    "Outlast—Sacrifice a Goblin."
  ]

private def olTapCreatureOutlast : CardDef :=
  fromOracle [
    "Convoy Outlast Test", "{2}{G}", "Creature — Human Scout", "2/2",
    "Outlast—Tap an untapped creature you control."
  ]

private def olDoubleTapOutlast : CardDef :=
  fromOracle [
    "Double Tap Outlast Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Outlast—{T}."
  ]

private def olUntapCostOutlast : CardDef :=
  fromOracle [
    "Untap Cost Outlast Test", "{1}{W}", "Creature — Human Soldier", "2/2",
    "Outlast—{Q}."
  ]

private def olNoncreatureArtifact : CardDef :=
  fromOracle [
    "Outlast Relic Test", "{2}", "Artifact",
    "Outlast {W}"
  ]

private def olVehicleOutlast : CardDef :=
  fromOracle [
    "Outlast Chariot Test", "{2}", "Artifact — Vehicle", "3/3",
    "Outlast {W}",
    "Crew 1"
  ]

private def olVanillaBear : CardDef :=
  fromOracle [
    "Vanilla Bear Outlast Test", "{1}{G}", "Creature — Bear", "2/2"
  ]

private def olVanillaGoblin : CardDef :=
  fromOracle [
    "Goblin Grunt Outlast Test", "{R}", "Creature — Goblin", "1/1"
  ]

private def olVanillaElf : CardDef :=
  fromOracle [
    "Elf Scout Outlast Test", "{G}", "Creature — Elf", "1/1"
  ]

private def olWhiteCard : CardDef :=
  fromOracle [
    "White Squire Outlast Test", "{W}", "Creature — Human", "1/1"
  ]

private def olBlueCard : CardDef :=
  fromOracle [
    "Blue Squire Outlast Test", "{U}", "Creature — Human", "1/1"
  ]

private def olStaticGrant : CardDef :=
  fromOracle [
    "Outlast Banner Test", "{2}{W}", "Enchantment",
    "Creatures you control have outlast {W}."
  ]

private def olStaticNonManaGrant : CardDef :=
  fromOracle [
    "Blood Banner Outlast Test", "{2}{B}", "Enchantment",
    "Creatures you control have \"Outlast—Pay 2 life.\""
  ]

private def olStaticMultiItemGrant : CardDef :=
  fromOracle [
    "Mind Banner Outlast Test", "{2}{U}", "Enchantment",
    "Creatures you control have \"Outlast—{1}, Discard a card.\""
  ]

private def olEquipGrant : CardDef :=
  fromOracle [
    "Outlast Spear Test", "{2}", "Artifact — Equipment",
    "Equipped creature has outlast {1}{G}.",
    "Equip {1}"
  ]

private def olAuraGrant : CardDef :=
  fromOracle [
    "Outlast Blessing Test", "{1}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has outlast {W}."
  ]

private def olTempGrantSpell : CardDef :=
  fromOracle [
    "Instant Training Outlast Test", "{W}", "Instant",
    "Target creature gains outlast {W} until end of turn."
  ]

private def olTempNonManaGrantSpell : CardDef :=
  fromOracle [
    "Temp Discard Outlast Test", "{U}", "Instant",
    "Target creature gains \"Outlast—{1}, Discard a card.\" until end of turn."
  ]

private def olTokenCreator : CardDef :=
  fromOracle [
    "Outlast Summoner Test", "{2}{W}", "Sorcery",
    "Create a 2/2 white Soldier creature token with outlast {W}."
  ]

private def olMaxSpeedCreature : CardDef :=
  fromOracle [
    "Speed Outlast Test", "{2}{W}", "Creature — Human Pilot", "2/2",
    "Max speed — Outlast {W}"
  ]

private def olSolvedCase : CardDef :=
  fromOracle [
    "Case of the Enduring Test", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Creatures you control have outlast {W}."
  ]

private def olInfinityCreature : CardDef :=
  fromOracle [
    "Harnessed Outlast Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "∞ — Outlast {W}"
  ]

private def olBackupCreature : CardDef :=
  fromOracle [
    "Outlast Mentor Test", "{2}{W}", "Creature — Human Soldier", "1/1",
    "Backup 1",
    "Outlast {W}"
  ]

private def olMorphOutlast : CardDef :=
  fromOracle [
    "Masked Outlast Test", "{2}{W}", "Creature — Human Soldier", "2/2",
    "Outlast {W}",
    "Morph {1}"
  ]

private def olNecroticOoze : CardDef :=
  fromOracle [
    "Ooze Outlast Test", "{2}{B}{B}", "Creature — Ooze", "4/3",
    "This creature has all activated abilities of all creature cards in your graveyard."
  ]

private def olClone : CardDef :=
  fromOracle [
    "Clone Outlast Test", "{3}{U}", "Creature — Shapeshifter", "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield."
  ]

private def olStaticLoseOutlastW : CardDef :=
  fromOracle [
    "Dampen Outlast Test", "{1}{U}", "Enchantment",
    "Creatures lose outlast {W}."
  ]

private def olLoseOutlastWSpell : CardDef :=
  fromOracle [
    "Strip Outlast Test", "{U}", "Instant",
    "Target creature loses outlast {W} until end of turn."
  ]

private def olLoseAllSpell : CardDef :=
  fromOracle [
    "Humbling Bolt Outlast Test", "{1}{U}", "Instant",
    "Target creature loses all abilities until end of turn."
  ]

private def olStaticLoseAll : CardDef :=
  fromOracle [
    "Humility Field Outlast Test", "{3}{W}", "Enchantment",
    "Creatures lose all abilities."
  ]

private def olCantHaveOutlastW : CardDef :=
  fromOracle [
    "Forbid Outlast Test", "{1}{W}", "Enchantment",
    "Creatures your opponents control can't have outlast {W}."
  ]

private def olPredDepVigilance : CardDef :=
  fromOracle [
    "Outlast Vigilance Test", "{2}{W}", "Enchantment",
    "Creatures you control with outlast have vigilance."
  ]

private def olPredBuff : CardDef :=
  fromOracle [
    "Outlast Anthem Test", "{2}{W}", "Enchantment",
    "Creatures with outlast get +1/+1."
  ]

private def olWithoutCantBlock : CardDef :=
  fromOracle [
    "Endurance Gate Test", "{2}{W}", "Enchantment",
    "Creatures without outlast can't block."
  ]

private def olTrainingGrounds : CardDef :=
  fromOracle [
    "Training Grounds Outlast Test", "{U}", "Enchantment",
    "Activated abilities of creatures you control cost {2} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

private def olElixirHaste : CardDef :=
  fromOracle [
    "Elixir Outlast Test", "{3}", "Artifact",
    "You may activate abilities of creatures you control as though those creatures had haste."
  ]

private def olArrestAura : CardDef :=
  fromOracle [
    "Arrest Outlast Test", "{2}{W}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted permanent can't attack or block, and its activated abilities can't be activated."
  ]

private def olHardenedScales : CardDef :=
  fromOracle [
    "Hardened Scales Outlast Test", "{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

private def olDoublingSeason : CardDef :=
  fromOracle [
    "Doubling Outlast Test", "{4}{G}", "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on it instead."
  ]

private def olNoCountersAura : CardDef :=
  fromOracle [
    "Solemn Seal Outlast Test", "{1}{U}", "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't become untapped and can't have counters put on it."
  ]

private def olUntapInstant : CardDef :=
  fromOracle [
    "Twiddle Outlast Test", "{U}", "Instant",
    "Untap target creature."
  ]

private def olStifle : CardDef :=
  fromOracle [
    "Stifle Outlast Test", "{U}", "Instant",
    "Counter target activated or triggered ability."
  ]

private def olDestroyInstant : CardDef :=
  fromOracle [
    "Murder Outlast Test", "{1}{B}{B}", "Instant",
    "Destroy target creature."
  ]

private def olBounceInstant : CardDef :=
  fromOracle [
    "Unsummon Outlast Test", "{U}", "Instant",
    "Return target creature to its owner's hand."
  ]

private def olBlinkInstant : CardDef :=
  fromOracle [
    "Ephemerate Outlast Test", "{W}", "Instant",
    "Exile target creature, then return it to the battlefield under its owner's control."
  ]

private def olPhaseOutInstant : CardDef :=
  fromOracle [
    "Slip Out Outlast Test", "{U}", "Instant",
    "Target creature phases out."
  ]

private def olStealInstant : CardDef :=
  fromOracle [
    "Act of Control Outlast Test", "{2}{U}", "Instant",
    "Gain control of target creature."
  ]

private def olCounterWatcher : CardDef :=
  fromOracle [
    "Counter Scribe Outlast Test", "{1}{W}", "Enchantment",
    "Whenever one or more +1/+1 counters are put on a creature you control, you gain 1 life."
  ]

/-! ### 1. Parser, AST, `KeywordAbility`, `ActivatedAbility`, `HasTextChange`, & `ToOracle` Round-Trips -/

#guard
  let wCost := CostSpec.ofMana (ManaCost.ofColor .white)
  let bCost := CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .black)
  let kwW := KeywordAbility.outlast wCost
  let kwB := KeywordAbility.outlast bCost
  let tag := KeywordTag.param .outlast
  -- ParamKeywordTag & KeywordTag round-trips
  ParamKeywordTag.outlast.oracleName == "outlast" &&
  ParamKeywordTag.ofOracle? "outlast" == some .outlast &&
  ParamKeywordTag.ofOracle? "OUTLAST" == some .outlast &&
  KeywordTag.ofOracle? "outlast" == some tag &&
  -- KeywordAbility helpers & displayOrder
  !kwW.isCumulative &&
  kwW.matchesTag tag &&
  !kwW.matchesTag (.param .ward) &&
  !Keyword.flying.matchesTag tag &&
  KeywordAbility.hasOutlast #[kwW] &&
  !KeywordAbility.hasOutlast #[Keyword.flying] &&
  KeywordAbility.outlastCosts #[Keyword.flying, kwW, kwB] == #[wCost, bCost] &&
  KeywordAbility.merge #[kwW] #[kwW] == #[kwW] &&
  KeywordAbility.merge #[kwW] #[kwB] == #[kwW, kwB] &&
  kwW.displayOrder == 153 &&
  (KeywordAbility.cumulativeUpkeep wCost).displayOrder < kwW.displayOrder &&
  -- KeywordAbility.expand & ActivatedAbility.outlastAbility properties
  (let exp := KeywordAbility.expand kwW
   let ab := ActivatedAbility.outlastAbility wCost
   exp.activatedAbilities == #[ab] &&
   exp.triggeredAbilities.isEmpty &&
   exp.staticAbilities.isEmpty &&
   exp.specialActions.isEmpty &&
   exp.additionalCosts.isEmpty &&
   exp.alternativeCosts.isEmpty &&
   exp.spellInstructions.isEmpty &&
   ab.timing == .sorcery &&
   ab.isSorcerySpeed &&
   ab.activeZones == #[.battlefield] &&
   ab.isOutlast &&
   !ab.isManaAbility &&
   ab.cost.tap &&
   ab.cost.manaCost == ManaCost.ofColor .white &&
   ab.effect.body == .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this)) &&
  -- HasTextChange: immune for mana cost {W}, transforms color word / subtype in non-mana costs
  HasTextChange.applyTextChanges #[.replaceColorWord .white .blue] kwW == kwW &&
  HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf] kwW == kwW &&
  (match olDiscardWhiteOutlast.keywords[0]? with
   | some kw =>
     let changed := HasTextChange.applyTextChanges #[.replaceColorWord .white .blue] kw
     changed != kw &&
     (KeywordAbility.toOracleStr { capitalize := true } changed) == "Outlast—Discard a blue card."
   | none => false) &&
  (match olSacGoblinOutlast.keywords[0]? with
   | some kw =>
     let changed := HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .elf] kw
     changed != kw &&
     (KeywordAbility.toOracleStr { capitalize := true } changed) == "Outlast—Sacrifice an Elf."
   | none => false) &&
  -- Negative parse guards: bare `Outlast`, numeric `Outlast 2`, invalid cost `Outlast foo`
  Parser.parseKeywordAbility "Outlast" == none &&
  Parser.parseKeywordAbility "Outlast 2" == none &&
  Parser.parseKeywordAbility "Outlast foo" == none &&
  Parser.parseKeywordAbility "Outlast—" == none &&
  -- Canonical `renderFullOracle` structural `BEq CardDef` round-trips across all test cards
  [olAbzanFalconer, olAinokBondKin, olTuskguardCaptain, olPlainWhite, olCost2W, olCost0, olCostX,
   olHasteOutlast, olDualDistinct, olCoexistExplicit, olPayLifeOutlast, olDiscardOutlast,
   olManaDiscardOutlast, olDiscardWhiteOutlast, olSacGoblinOutlast, olTapCreatureOutlast,
   olDoubleTapOutlast, olUntapCostOutlast, olNoncreatureArtifact, olVehicleOutlast,
   olStaticGrant, olStaticNonManaGrant, olStaticMultiItemGrant, olEquipGrant, olAuraGrant,
   olTempGrantSpell, olTempNonManaGrantSpell, olTokenCreator, olMaxSpeedCreature, olSolvedCase,
   olInfinityCreature, olBackupCreature, olMorphOutlast, olNecroticOoze, olStaticLoseOutlastW,
   olLoseOutlastWSpell, olCantHaveOutlastW, olPredDepVigilance, olPredBuff, olWithoutCantBlock,
   olTrainingGrounds, olElixirHaste].all olRoundtripOk &&
  olAbzanFalconer.renderFullOracle.contains "Outlast {W}" &&
  olAinokBondKin.renderFullOracle.contains "Outlast {1}{W}" &&
  olCost0.renderFullOracle.contains "Outlast {0}" &&
  olCostX.renderFullOracle.contains "Outlast {X}" &&
  olPayLifeOutlast.renderFullOracle.contains "Outlast—Pay 2 life." &&
  olManaDiscardOutlast.renderFullOracle.contains "Outlast—{1}, Discard a card." &&
  olStaticGrant.renderFullOracle.contains "Creatures you control have outlast {W}." &&
  olStaticNonManaGrant.renderFullOracle.contains "Creatures you control have \"Outlast—Pay 2 life.\"" &&
  olStaticMultiItemGrant.renderFullOracle.contains "Creatures you control have \"Outlast—{1}, Discard a card.\"" &&
  olTempGrantSpell.renderFullOracle.contains "Target creature gains outlast {W} until end of turn." &&
  olTempNonManaGrantSpell.renderFullOracle.contains "Target creature gains \"Outlast—{1}, Discard a card.\" until end of turn." &&
  olLoseOutlastWSpell.renderFullOracle.contains "Target creature loses outlast {W} until end of turn." &&
  olCantHaveOutlastW.renderFullOracle.contains "Creatures your opponents control can't have outlast {W}."

/-! ### 2. Core CR 702.107a Gameplay: Summoning Sickness, Haste, Stack Timing, Sorcery Speed, Tap/Untap, `{0}`/`{X}` -/

-- 2a. Casting & summoning sickness (CR 302.6 / 602.5a), Haste (CR 702.10b), Elixir
-- (`activateAsThoughHaste`), stack priority window (CR 605.1a), and +1/+1 counter placement.
#guard
  -- (i) Cast Outlast Squire onto battlefield -> summoning sick -> cannot activate Outlast on entry turn
  let gCast0 := addToHand (olEveryColor olMain ⟨0⟩ 6) olPlainWhite ⟨0⟩
  let sqCardId := (handCardNamed gCast0 ⟨0⟩ "Outlast Squire Test").id
  let gCast1 := Idle.settle (mustApply (mustApply gCast0 ⟨0⟩ (.cast sqCardId)) ⟨0⟩ .pay) 20
  let sqObj := namedPermanent gCast1 "Outlast Squire Test"
  let sickBlockedOk :=
    gCast1.hasSummoningSickness sqObj &&
    match olOutlastIdx? gCast1 sqObj with
    | some idx =>
      !gCast1.canActivate ⟨0⟩ sqObj ((gCast1.activatedAbilitiesOf sqObj)[idx]!) &&
      !(gCast1.activateAbility ⟨0⟩ sqObj.id idx).isOk
    | none => false
  -- (ii) On next turn's main phase (no summoning sickness): Outlast pays {W} & taps as cost,
  -- goes on the stack (not a mana ability) with 0 counters until resolved, then places +1/+1 counter!
  let gNext := olEveryColor (olNextMainOf gCast1 ⟨0⟩) ⟨0⟩ 4
  let sqNext := gNext.object! sqObj.id
  let nextTurnOk :=
    !gNext.hasSummoningSickness sqNext &&
    match olOutlastIdx? gNext sqNext with
    | some idx =>
      let gStack := olActivateManaOnlyToStack gNext ⟨0⟩ sqNext.id idx
      let sqOnStack := gStack.object! sqNext.id
      let onStackOk :=
        gStack.stack.size == 1 &&
        sqOnStack.status.tapped &&
        sqOnStack.status.plusOnePlusOne == 0 &&
        gStack.power sqOnStack == 2 &&
        gStack.toughness sqOnStack == 2
      let gRes := Idle.settle gStack 20
      let sqRes := gRes.object! sqNext.id
      let afterResOk :=
        gRes.stack.isEmpty &&
        sqRes.status.tapped &&
        sqRes.status.plusOnePlusOne == 1 &&
        gRes.power sqRes == 3 &&
        gRes.toughness sqRes == 3 &&
        -- Already tapped -> cannot activate Outlast again (CR 118.3)
        !(gRes.activateAbility ⟨0⟩ sqRes.id idx).isOk
      -- Untapping mid-main-phase lets Outlast be activated a second time in the same turn!
      let gUntap0 := addToHand (olEveryColor gRes ⟨0⟩ 4) olUntapInstant ⟨0⟩
      let untapId := (handCardNamed gUntap0 ⟨0⟩ "Twiddle Outlast Test").id
      let gUntapped := Idle.settle (mustApply (proposeTargeted gUntap0 ⟨0⟩ untapId (.permanent sqRes.id)) ⟨0⟩ .pay) 20
      let gRes2 := Idle.settle (olActivateManaOnlyToStack gUntapped ⟨0⟩ sqRes.id idx) 20
      let sqRes2 := gRes2.object! sqRes.id
      let secondActivationOk :=
        sqRes2.status.tapped &&
        sqRes2.status.plusOnePlusOne == 2 &&
        gRes2.power sqRes2 == 4 &&
        gRes2.toughness sqRes2 == 4
      onStackOk && afterResOk && secondActivationOk
    | none => false
  -- (iii) Haste bypasses summoning sickness on entry turn (CR 702.10b)
  let (gHaste0, hId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olHasteOutlast ⟨0⟩ (sick := true)
  let hObj := gHaste0.object! hId
  let hasteOk :=
    match olOutlastIdx? gHaste0 hObj with
    | some idx =>
      let gHRes := Idle.settle (olActivateManaOnlyToStack gHaste0 ⟨0⟩ hId idx) 20
      (gHRes.object! hId).status.tapped &&
      (gHRes.object! hId).status.plusOnePlusOne == 1
    | none => false
  -- (iv) `activateAsThoughHaste` (*Thousand-Year Elixir*) also bypasses summoning sickness
  let (gEl0, eCrId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 4) olElixirHaste ⟨0⟩ ⟨0⟩)
    olPlainWhite ⟨0⟩ (sick := true)
  let elixirOk :=
    match olOutlastIdx? gEl0 (gEl0.object! eCrId) with
    | some idx =>
      let gElRes := Idle.settle (olActivateManaOnlyToStack gEl0 ⟨0⟩ eCrId idx) 20
      (gElRes.object! eCrId).status.plusOnePlusOne == 1
    | none => false
  -- (v) CR 113.6: Outlast functions ONLY on the battlefield (cannot activate from hand or graveyard)
  let gZone0 := addToGraveyard (addToHand (olEveryColor olMain ⟨0⟩ 4) olPlainWhite ⟨0⟩) olPlainWhite ⟨0⟩
  let handSqId := (handCardNamed gZone0 ⟨0⟩ "Outlast Squire Test").id
  let gySqId := (namedGraveyardCard gZone0 ⟨0⟩ "Outlast Squire Test").id
  let offBattlefieldBlockedOk :=
    !(gZone0.activateAbility ⟨0⟩ handSqId 0).isOk &&
    !(gZone0.activateAbility ⟨0⟩ gySqId 0).isOk
  -- (vi) Creature token created with Outlast (`Create a 2/2 white Soldier creature token with outlast {W}.`)
  let gTok0 := addToHand (olEveryColor olMain ⟨0⟩ 6) olTokenCreator ⟨0⟩
  let tokSpellId := (handCardNamed gTok0 ⟨0⟩ "Outlast Summoner Test").id
  let gTok1 := Idle.settle (mustApply (mustApply gTok0 ⟨0⟩ (.cast tokSpellId)) ⟨0⟩ .pay) 20
  let tokObj? := gTok1.battlefield.find? fun o => o.printed.isToken && gTok1.controlledBy o ⟨0⟩
  let tokenOutlastOk :=
    match tokObj? with
    | some tok =>
      let gTokNext := olEveryColor (olNextMainOf gTok1 ⟨0⟩) ⟨0⟩ 4
      match olOutlastIdx? gTokNext (gTokNext.object! tok.id) with
      | some tIdx =>
        let gTokRes := Idle.settle (olActivateManaOnlyToStack gTokNext ⟨0⟩ tok.id tIdx) 20
        (gTokRes.object! tok.id).status.plusOnePlusOne == 1 &&
        gTokRes.power (gTokRes.object! tok.id) == 3
      | none => false
    | none => false
  sickBlockedOk && nextTurnOk && hasteOk && elixirOk && offBattlefieldBlockedOk && tokenOutlastOk

-- 2b. Sorcery-speed timing enforcement (CR 702.107a / 307.5) & `Outlast {0}` / `Outlast {X}`
#guard
  let (gBase, sqId) := olAddPerm (olEveryColor olMain ⟨0⟩ 6) olPlainWhite ⟨0⟩ (sick := false)
  let idx := (olOutlastIdx? gBase (gBase.object! sqId)).get!
  -- (i) Rejected when a spell is on the stack (even in your own main phase)
  let gStackSpell0 := addToHand gBase olUntapInstant ⟨0⟩
  let uId := (handCardNamed gStackSpell0 ⟨0⟩ "Twiddle Outlast Test").id
  let gStackSpell := mustApply (proposeTargeted gStackSpell0 ⟨0⟩ uId (.permanent sqId)) ⟨0⟩ .pay
  let stackNonEmptyBlocked :=
    !gStackSpell.stack.isEmpty &&
    !(gStackSpell.activateAbility ⟨0⟩ sqId idx).isOk
  -- (ii) Rejected during combat (beginning of combat), end step, opponent's main phase, and own upkeep
  let gCombat := olEveryColor (olAdvanceToStep gBase ⟨0⟩ .beginningOfCombat) ⟨0⟩ 4
  let gPostMain := olEveryColor (olAdvanceToStep gBase ⟨0⟩ .postcombatMain) ⟨0⟩ 4
  let gEndStep := olEveryColor (olAdvanceToStep gBase ⟨0⟩ .end) ⟨0⟩ 4
  let gOppMain := olEveryColor (olAdvanceToStep gBase ⟨1⟩ .precombatMain) ⟨0⟩ 4
  let gOppMainP0Prio := mustApply gOppMain ⟨1⟩ .pass
  let gNextUpkeep := olEveryColor (olAdvanceToStep gOppMain ⟨0⟩ .upkeep) ⟨0⟩ 4
  let timingGuardsOk :=
    !(gCombat.activateAbility ⟨0⟩ sqId idx).isOk &&
    !(gEndStep.activateAbility ⟨0⟩ sqId idx).isOk &&
    !(gOppMainP0Prio.activateAbility ⟨0⟩ sqId idx).isOk &&
    !(gNextUpkeep.activateAbility ⟨0⟩ sqId idx).isOk &&
    -- Allowed in postcombat main phase when stack is empty!
    (let gPostRes := Idle.settle (olActivateManaOnlyToStack gPostMain ⟨0⟩ sqId idx) 20
     (gPostRes.object! sqId).status.plusOnePlusOne == 1)
  -- (iii) `Outlast {0}` requires zero mana (only `{T}`) and places a +1/+1 counter
  let (gZero0, zId) := olAddPerm olMain olCost0 ⟨0⟩ (sick := false)
  let zeroOk :=
    match olOutlastIdx? gZero0 (gZero0.object! zId) with
    | some zIdx =>
      let gZRes := Idle.settle (olActivateManaOnlyToStack gZero0 ⟨0⟩ zId zIdx) 20
      (gZRes.object! zId).status.tapped &&
      (gZRes.object! zId).status.plusOnePlusOne == 1 &&
      gZRes.power (gZRes.object! zId) == 2
    | none => false
  -- (iv) `Outlast {X}` prompts for X, accepts X = 0 (or X = 2), and places a +1/+1 counter
  let (gX0, xId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olCostX ⟨0⟩ (sick := false)
  let xOk :=
    match olOutlastIdx? gX0 (gX0.object! xId) with
    | some xIdx =>
      let gX1 := mustApply gX0 ⟨0⟩ (.activate xId xIdx)
      let gX2 := mustApply gX1 ⟨0⟩ (.chooseX 2)
      let gX3 := mustApply gX2 ⟨0⟩ .pay
      let gXRes := Idle.settle gX3 20
      (gXRes.object! xId).status.tapped &&
      (gXRes.object! xId).status.plusOnePlusOne == 1 &&
      (gXRes.player ⟨0⟩).manaPool.total == (gX0.player ⟨0⟩).manaPool.total - 2
    | none => false
  stackNonEmptyBlocked && timingGuardsOk && zeroOk && xOk

/-! ### 3. Non-Mana Outlast Costs, Proposal Reversal, Fail-Closed Guards, & Coexistence -/

#guard
  -- (i) `Outlast—Pay 2 life.`
  let (gLife0, lId) := olAddPerm olMain olPayLifeOutlast ⟨0⟩ (sick := false)
  let life0 := (gLife0.player ⟨0⟩).life
  let lIdx := (olOutlastIdx? gLife0 (gLife0.object! lId)).get!
  let gLifeRes := Idle.settle (olActivateManaOnlyToStack gLife0 ⟨0⟩ lId lIdx) 20
  let payLifeOk :=
    (gLifeRes.player ⟨0⟩).life == life0 - 2 &&
    (gLifeRes.object! lId).status.tapped &&
    (gLifeRes.object! lId).status.plusOnePlusOne == 1
  -- Insufficient life (1 life left -> cannot pay 2 life, CR 119.4)
  let gLowLife := gLife0.applyAbilityEffect ⟨0⟩ { body := .life (.set .you (.const 1)) } #[] none
  let lowLifeBlocked := !(gLowLife.activateAbility ⟨0⟩ lId lIdx).isOk
  -- (ii) `Outlast—Discard a card.` (rejected with empty hand; succeeds when discarding a card)
  let (gDiscEmpty, dId) := olAddPerm olMain olDiscardOutlast ⟨0⟩ (sick := false)
  let dIdx := (olOutlastIdx? gDiscEmpty (gDiscEmpty.object! dId)).get!
  let discEmptyBlocked := !(gDiscEmpty.activateAbility ⟨0⟩ dId dIdx).isOk
  let gDisc1 := addToHand gDiscEmpty olWhiteCard ⟨0⟩
  let handCardId := (handCardNamed gDisc1 ⟨0⟩ "White Squire Outlast Test").id
  let gDiscAct := mustApply gDisc1 ⟨0⟩ (.activate dId dIdx)
  let gDiscRes := Idle.settle (mustApply gDiscAct ⟨0⟩ (.choosePermanents #[handCardId])) 20
  let discardOk :=
    (gDiscRes.handObjects ⟨0⟩).isEmpty &&
    (gDiscRes.object! dId).status.tapped &&
    (gDiscRes.object! dId).status.plusOnePlusOne == 1
  -- (iii) `Outlast—{1}, Discard a card.` (combined mana + non-mana + `{T}`)
  let (gMd0, mdId) := olAddPerm (addToHand (olEveryColor olMain ⟨0⟩ 2) olBlueCard ⟨0⟩) olManaDiscardOutlast ⟨0⟩ (sick := false)
  let mdIdx := (olOutlastIdx? gMd0 (gMd0.object! mdId)).get!
  let mdCardId := (handCardNamed gMd0 ⟨0⟩ "Blue Squire Outlast Test").id
  let gMd1 := mustApply gMd0 ⟨0⟩ (.activate mdId mdIdx)
  let gMd2 := mustApply gMd1 ⟨0⟩ .pay
  let gMdRes := Idle.settle (mustApply gMd2 ⟨0⟩ (.choosePermanents #[mdCardId])) 20
  let manaDiscardOk :=
    (gMdRes.handObjects ⟨0⟩).isEmpty &&
    (gMdRes.object! mdId).status.tapped &&
    (gMdRes.object! mdId).status.plusOnePlusOne == 1
  -- (iv) `Outlast—Tap an untapped creature you control.` excludes self (cannot tap self for both `{T}` and tap-creature cost!)
  let (gTapSolo, tId) := olAddPerm olMain olTapCreatureOutlast ⟨0⟩ (sick := false)
  let tIdx := (olOutlastIdx? gTapSolo (gTapSolo.object! tId)).get!
  let tapSelfExcludedOk := !(gTapSolo.activateAbility ⟨0⟩ tId tIdx).isOk
  let (gTapPair, helperId) := olAddPerm gTapSolo olVanillaBear ⟨0⟩ (sick := true)
  let gTapAct := mustApply gTapPair ⟨0⟩ (.activate tId tIdx)
  let gTapRes := Idle.settle (mustApply gTapAct ⟨0⟩ (.choosePermanents #[helperId])) 20
  let tapOtherOk :=
    (gTapRes.object! tId).status.tapped &&
    (gTapRes.object! helperId).status.tapped &&
    (gTapRes.object! tId).status.plusOnePlusOne == 1
  -- (v) Proposal reversal (CR 602.2 / 734.1): insufficient mana reverses cleanly leaving creature untapped!
  let (gRev0, revId) := olAddPerm olMain olPlainWhite ⟨0⟩ (sick := false)
  let revIdx := (olOutlastIdx? gRev0 (gRev0.object! revId)).get!
  let gRevAct := mustApply gRev0 ⟨0⟩ (.activate revId revIdx)
  let gRevAfter := mustApply gRevAct ⟨0⟩ .pay
  let reversalOk :=
    gRevAfter.stack.isEmpty &&
    gRevAfter.pending == .none &&
    !(gRevAfter.object! revId).status.tapped &&
    (gRevAfter.object! revId).status.plusOnePlusOne == 0
  -- (vi) Fail-closed repeated `{T}` (`Outlast—{T}.`, CR 118.3) and unmodeled `{Q}` (`Outlast—{Q}.`)
  let (gDupT, dupTId) := olAddPerm olMain olDoubleTapOutlast ⟨0⟩ (sick := false)
  let dupTIdx := (olOutlastIdx? gDupT (gDupT.object! dupTId)).get!
  let (gUntapQ, qId) := olAddPerm olMain olUntapCostOutlast ⟨0⟩ (sick := false)
  let qIdx := (olOutlastIdx? gUntapQ (gUntapQ.object! qId)).get!
  let failClosedOk :=
    !(gDupT.activateAbility ⟨0⟩ dupTId dupTIdx).isOk &&
    !(gUntapQ.activateAbility ⟨0⟩ qId qIdx).isOk
  -- (vii) Coexistence: `Outlast {W}` alongside explicit printed `"{W}, {T}: Put a +1/+1 counter..."`
  let (gCo0, coId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olCoexistExplicit ⟨0⟩ (sick := false)
  let coAbs := gCo0.activatedAbilitiesOf (gCo0.object! coId)
  let coexistOk :=
    coAbs.size == 2 &&
    coAbs.any (·.isOutlast) &&
    coAbs.any (!·.isOutlast)
  payLifeOk && lowLifeBlocked && discEmptyBlocked && discardOk && manaDiscardOk &&
    tapSelfExcludedOk && tapOtherOk && reversalOk && failClosedOk && coexistOk

/-! ### 4. Counter Replacements (CR 616.1), Prevention (CR 101.2), Counter Annihilation (CR 704.5q), & Abzan Lords -/

#guard
  -- (i) Hardened Scales (+1 -> 2 counters) & Doubling Season (×2 -> 2 counters)
  let (gHs0, hsId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 4) olHardenedScales ⟨0⟩ ⟨0⟩)
    olPlainWhite ⟨0⟩ (sick := false)
  let hsIdx := (olOutlastIdx? gHs0 (gHs0.object! hsId)).get!
  let gHsRes := Idle.settle (olActivateManaOnlyToStack gHs0 ⟨0⟩ hsId hsIdx) 20
  let (gDs0, dsId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 4) olDoublingSeason ⟨0⟩ ⟨0⟩)
    olPlainWhite ⟨0⟩ (sick := false)
  let dsIdx := (olOutlastIdx? gDs0 (gDs0.object! dsId)).get!
  let gDsRes := Idle.settle (olActivateManaOnlyToStack gDs0 ⟨0⟩ dsId dsIdx) 20
  let singleReplOk :=
    (gHsRes.object! hsId).status.plusOnePlusOne == 2 &&
    (gDsRes.object! dsId).status.plusOnePlusOne == 2
  -- (ii) Non-commuting CR 616.1 interactive replacement ordering (Hardened Scales + Doubling Season -> 4 or 3!)
  let (gBoth0, bId) := olAddPerm
    (addPermanent (addPermanent (olEveryColor olMain ⟨0⟩ 4) olHardenedScales ⟨0⟩ ⟨0⟩) olDoublingSeason ⟨0⟩ ⟨0⟩)
    olPlainWhite ⟨0⟩ (sick := false)
  let bIdx := (olOutlastIdx? gBoth0 (gBoth0.object! bId)).get!
  let gBothStack := olActivateManaOnlyToStack gBoth0 ⟨0⟩ bId bIdx
  let gBothPaused := mustApply (mustApply gBothStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let nonCommutingOk :=
    match gBothPaused.pending with
    | .chooseReplacement p choices =>
      let scales? := choices.find? (·.kind == .extraPlusOneCounter)
      let doubler? := choices.find? (·.kind == .multiplyCountersPut)
      match scales?, doubler? with
      | some scId, some dbId =>
        let g4 := Idle.settle (mustApply gBothPaused p (.chooseReplacement scId)) 20
        let g3 := Idle.settle (mustApply gBothPaused p (.chooseReplacement dbId)) 20
        (g4.object! bId).status.plusOnePlusOne == 4 &&
        (g3.object! bId).status.plusOnePlusOne == 3
      | _, _ => false
    | _ => false
  -- (iii) Counter-placement prevention (`cantHaveCountersPutOn`, CR 101.2): Outlast activates, taps, resolves with 0 counters!
  let (gPrev0, pId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olPlainWhite ⟨0⟩ (sick := false)
  let gPrev1 := addAttachedAura gPrev0 olNoCountersAura (gPrev0.object! pId) ⟨1⟩ ⟨1⟩
  let pIdx := (olOutlastIdx? gPrev1 (gPrev1.object! pId)).get!
  let gPrevRes := Idle.settle (olActivateManaOnlyToStack gPrev1 ⟨0⟩ pId pIdx) 20
  let preventionOk :=
    (gPrevRes.object! pId).status.tapped &&
    (gPrevRes.object! pId).status.plusOnePlusOne == 0
  -- (iv) CR 704.5q counter annihilation: creature with a -1/-1 counter activates Outlast -> both cancel out!
  let (gAnn0, aId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olPlainWhite ⟨0⟩ (sick := false)
  let gAnn1 := gAnn0.recordPutCounters aId .minusOneMinusOne 1 (byPlayer := some ⟨1⟩)
  let aIdx := (olOutlastIdx? gAnn1 (gAnn1.object! aId)).get!
  let gAnnRes := Idle.settle (olActivateManaOnlyToStack gAnn1 ⟨0⟩ aId aIdx) 20
  let annihilationOk :=
    (gAnnRes.object! aId).status.plusOnePlusOne == 0 &&
    (gAnnRes.object! aId).status.minusOneMinusOne == 0 &&
    gAnnRes.power (gAnnRes.object! aId) == 2 &&
    gAnnRes.toughness (gAnnRes.object! aId) == 2
  -- (v) Abzan Falconer synergy + counter-placed trigger watcher
  let (gAbz0, fId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 4) olCounterWatcher ⟨0⟩ ⟨0⟩)
    olAbzanFalconer ⟨0⟩ (sick := false)
  let lifeBefore := (gAbz0.player ⟨0⟩).life
  let fIdx := (olOutlastIdx? gAbz0 (gAbz0.object! fId)).get!
  let gAbzRes := Idle.settle (olActivateManaOnlyToStack gAbz0 ⟨0⟩ fId fIdx) 20
  let abzanOk :=
    !gAbz0.hasFlying (gAbz0.object! fId) &&
    gAbzRes.hasFlying (gAbzRes.object! fId) &&
    (gAbzRes.object! fId).status.plusOnePlusOne == 1 &&
    (gAbzRes.player ⟨0⟩).life == lifeBefore + 1
  singleReplOk && nonCommutingOk && preventionOk && annihilationOk && abzanOk

/-! ### 5. Mid-Stack & CR 113.7a / 400.7 / 609.3 / 700.7 / 702.26b Edge Cases -/

#guard
  let (gBase, sqId) := olAddPerm (olEveryColor olMain ⟨0⟩ 8) olPlainWhite ⟨0⟩ (sick := false)
  let idx := (olOutlastIdx? gBase (gBase.object! sqId)).get!
  let gStack := olActivateManaOnlyToStack gBase ⟨0⟩ sqId idx
  let abStackId := gStack.stack.back!.objectId
  -- (i) Stifle counters Outlast on stack (CR 605.1a): creature stays tapped, 0 counters
  let gStif0 := addToHand (olEveryColor gStack ⟨1⟩ 4) olStifle ⟨1⟩
  let gStif1 := mustApply gStif0 ⟨0⟩ .pass
  let stifCardId := (handCardNamed gStif1 ⟨1⟩ "Stifle Outlast Test").id
  let gStifRes := Idle.settle (mustApply (proposeTargeted gStif1 ⟨1⟩ stifCardId (.card abStackId)) ⟨1⟩ .pay) 20
  let stifleOk :=
    gStifRes.stack.isEmpty &&
    (gStifRes.object! sqId).status.tapped &&
    (gStifRes.object! sqId).status.plusOnePlusOne == 0
  -- (ii) Creature loses all abilities mid-stack (CR 113.7a) -> Outlast STILL places +1/+1 counter!
  let gLose0 := addToHand (olEveryColor gStack ⟨1⟩ 4) olLoseAllSpell ⟨1⟩
  let gLose1 := mustApply gLose0 ⟨0⟩ .pass
  let loseCardId := (handCardNamed gLose1 ⟨1⟩ "Humbling Bolt Outlast Test").id
  let gLoseRes := Idle.settle (mustApply (proposeTargeted gLose1 ⟨1⟩ loseCardId (.permanent sqId)) ⟨1⟩ .pay) 20
  let loseAbilitiesMidStackOk :=
    (gLoseRes.object! sqId).status.plusOnePlusOne == 1 &&
    (gLoseRes.activatedAbilitiesOf (gLoseRes.object! sqId)).isEmpty
  -- (iii) Creature destroyed before resolution (CR 400.7 / 609.3) -> resolves doing nothing
  let gDest0 := addToHand (olEveryColor gStack ⟨1⟩ 4) olDestroyInstant ⟨1⟩
  let gDest1 := mustApply gDest0 ⟨0⟩ .pass
  let destCardId := (handCardNamed gDest1 ⟨1⟩ "Murder Outlast Test").id
  let gDestRes := Idle.settle (mustApply (proposeTargeted gDest1 ⟨1⟩ destCardId (.permanent sqId)) ⟨1⟩ .pay) 20
  let destroyMidStackOk :=
    gDestRes.stack.isEmpty &&
    !onBattlefield gDestRes "Outlast Squire Test"
  -- (iv) Creature bounced before resolution (CR 400.7 / 609.3) -> resolves doing nothing
  let gBnc0 := addToHand (olEveryColor gStack ⟨1⟩ 4) olBounceInstant ⟨1⟩
  let gBnc1 := mustApply gBnc0 ⟨0⟩ .pass
  let bncCardId := (handCardNamed gBnc1 ⟨1⟩ "Unsummon Outlast Test").id
  let gBncRes := Idle.settle (mustApply (proposeTargeted gBnc1 ⟨1⟩ bncCardId (.permanent sqId)) ⟨1⟩ .pay) 20
  let bounceMidStackOk :=
    gBncRes.stack.isEmpty &&
    !onBattlefield gBncRes "Outlast Squire Test" &&
    (gBncRes.handObjects ⟨0⟩).any (fun o => o.name == "Outlast Squire Test" && o.status.plusOnePlusOne == 0)
  -- (v) Creature blinked before resolution (CR 400.7) -> new battlefield object gets 0 counters!
  let gBlk0 := addToHand (olEveryColor gStack ⟨0⟩ 4) olBlinkInstant ⟨0⟩
  let blkCardId := (handCardNamed gBlk0 ⟨0⟩ "Ephemerate Outlast Test").id
  let gBlkRes := Idle.settle (mustApply (proposeTargeted gBlk0 ⟨0⟩ blkCardId (.permanent sqId)) ⟨0⟩ .pay) 20
  let blinkedObj := namedPermanent gBlkRes "Outlast Squire Test"
  let blinkMidStackOk :=
    blinkedObj.id != sqId &&
    blinkedObj.status.plusOnePlusOne == 0 &&
    !blinkedObj.status.tapped
  -- (vi) Creature phased out before resolution (CR 702.26b) -> resolves doing nothing (0 counters)!
  let gPh0 := addToHand (olEveryColor gStack ⟨0⟩ 4) olPhaseOutInstant ⟨0⟩
  let phCardId := (handCardNamed gPh0 ⟨0⟩ "Slip Out Outlast Test").id
  let gPhRes := Idle.settle (mustApply (proposeTargeted gPh0 ⟨0⟩ phCardId (.permanent sqId)) ⟨0⟩ .pay) 20
  let phaseOutMidStackOk :=
    (gPhRes.object! sqId).status.phasedOut &&
    (gPhRes.object! sqId).status.plusOnePlusOne == 0
  -- (vii) Opponent steals creature mid-stack -> `.this` is still on battlefield, so it STILL gets a +1/+1 counter!
  let gStl0 := addToHand (olEveryColor gStack ⟨1⟩ 4) olStealInstant ⟨1⟩
  let gStl1 := mustApply gStl0 ⟨0⟩ .pass
  let stlCardId := (handCardNamed gStl1 ⟨1⟩ "Act of Control Outlast Test").id
  let gStlRes := Idle.settle (mustApply (proposeTargeted gStl1 ⟨1⟩ stlCardId (.permanent sqId)) ⟨1⟩ .pay) 20
  let stealMidStackOk :=
    gStlRes.controlledBy (gStlRes.object! sqId) ⟨1⟩ &&
    (gStlRes.object! sqId).status.plusOnePlusOne == 1
  -- (viii) Noncreature permanents with Outlast (CR 700.7 / 302.6): Artifact & uncrewed Vehicle
  -- have NO summoning sickness on entry turn and still receive a +1/+1 counter!
  let (gArt0, artId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olNoncreatureArtifact ⟨0⟩ (sick := true)
  let artIdx := (olOutlastIdx? gArt0 (gArt0.object! artId)).get!
  let gArtRes := Idle.settle (olActivateManaOnlyToStack gArt0 ⟨0⟩ artId artIdx) 20
  let (gVeh0, vehId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olVehicleOutlast ⟨0⟩ (sick := true)
  let vehIdx := (olOutlastIdx? gVeh0 (gVeh0.object! vehId)).get!
  let gVehRes := Idle.settle (olActivateManaOnlyToStack gVeh0 ⟨0⟩ vehId vehIdx) 20
  let noncreatureOk :=
    !gArt0.hasSummoningSickness (gArt0.object! artId) &&
    (gArtRes.object! artId).status.tapped &&
    (gArtRes.object! artId).status.plusOnePlusOne == 1 &&
    !gVeh0.isCreature (gVeh0.object! vehId) &&
    !gVeh0.hasSummoningSickness (gVeh0.object! vehId) &&
    (gVehRes.object! vehId).status.tapped &&
    (gVehRes.object! vehId).status.plusOnePlusOne == 1
  stifleOk && loseAbilitiesMidStackOk && destroyMidStackOk && bounceMidStackOk &&
    blinkMidStackOk && phaseOutMidStackOk && stealMidStackOk && noncreatureOk

/-! ### 6. Multiple Instances (CR 113.2c), Cost Reductions (CR 602.2b), & Activation Locks -/

#guard
  -- (i) Multiple distinct Outlast instances (`Outlast {W}` + `Outlast {1}{B}`): both function separately!
  let (gDual0, dId) := olAddPerm (olEveryColor olMain ⟨0⟩ 6) olDualDistinct ⟨0⟩ (sick := false)
  let dualAbs := gDual0.activatedAbilitiesOf (gDual0.object! dId)
  let dualOk :=
    dualAbs.size == 2 &&
    dualAbs.all (·.isOutlast) &&
    -- Activate the second Outlast (`{1}{B}`), untap, then activate the first Outlast (`{W}`)!
    (let g1 := Idle.settle (olActivateManaOnlyToStack gDual0 ⟨0⟩ dId 1) 20
     let g2 := addToHand g1 olUntapInstant ⟨0⟩
     let uId := (handCardNamed g2 ⟨0⟩ "Twiddle Outlast Test").id
     let g3 := Idle.settle (mustApply (proposeTargeted g2 ⟨0⟩ uId (.permanent dId)) ⟨0⟩ .pay) 20
     let g4 := Idle.settle (olActivateManaOnlyToStack g3 ⟨0⟩ dId 0) 20
     (g4.object! dId).status.plusOnePlusOne == 2)
  -- (ii) Training Grounds reduces `Outlast {2}{W}` to `{W}` (CR 602.2b / 601.2f)
  let (gTg0, tgId) := olAddPerm (addPermanent (withWhiteMana olMain ⟨0⟩ 1) olTrainingGrounds ⟨0⟩ ⟨0⟩)
    olCost2W ⟨0⟩ (sick := false)
  let tgIdx := (olOutlastIdx? gTg0 (gTg0.object! tgId)).get!
  let tgAb := (gTg0.activatedAbilitiesOf (gTg0.object! tgId))[tgIdx]!
  let gTgRes := Idle.settle (olActivateManaOnlyToStack gTg0 ⟨0⟩ tgId tgIdx) 20
  let costReductionOk :=
    gTg0.activationManaCost ⟨0⟩ tgAb (some (gTg0.object! tgId)) == ManaCost.ofColor .white &&
    (gTgRes.object! tgId).status.plusOnePlusOne == 1 &&
    (gTgRes.player ⟨0⟩).manaPool.total == 0
  -- (iii) Activation lock (`Enchanted permanent ... its activated abilities can't be activated`) blocks Outlast!
  let (gLock0, lkId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olPlainWhite ⟨0⟩ (sick := false)
  let gLock1 := addAttachedAura gLock0 olArrestAura (gLock0.object! lkId) ⟨1⟩ ⟨1⟩
  let lkIdx := (olOutlastIdx? gLock1 (gLock1.object! lkId)).get!
  let lockOk := !(gLock1.activateAbility ⟨0⟩ lkId lkIdx).isOk
  dualOk && costReductionOk && lockOk

/-! ### 7. CR 613 Layers 1a, 3, and 6 & Face-Down Masking (CR 708.2a / 708.8) -/

-- 7a. Layer 1a clones/copies (CR 707.2) & Layer 3 text changes (CR 612.2)
#guard
  -- (i) Clone copying Outlast Squire inherits Outlast {W} and can activate it next turn!
  let (gCp0, origId) := olAddPerm (addToHand (olEveryColor olMain ⟨0⟩ 6) olClone ⟨0⟩) olPlainWhite ⟨0⟩ (sick := false)
  let cloneCardId := (handCardNamed gCp0 ⟨0⟩ "Clone Outlast Test").id
  let gCpCast := mustApply (mustApply gCp0 ⟨0⟩ (.cast cloneCardId)) ⟨0⟩ .pay
  let gCpPrompt := mustApply (mustApply gCpCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gCpDone : Game :=
    match gCpPrompt.pending with
    | .chooseReplacement p choices =>
      match choices.find? (fun c : ReplacementId => c.kind == .entersAsCopy && c.grantor == some origId) with
      | some cid => Idle.settle (mustApply gCpPrompt p (.chooseReplacement cid)) 20
      | none => Idle.settle gCpPrompt 20
    | _ => Idle.settle gCpPrompt 20
  let copyObj? := gCpDone.battlefield.find? fun o => o.id != origId && gCpDone.name o == "Outlast Squire Test"
  let copyOk :=
    match copyObj? with
    | some cp =>
      let gCpNext := olEveryColor (olNextMainOf gCpDone ⟨0⟩) ⟨0⟩ 4
      let cpNext := gCpNext.object! cp.id
      match olOutlastIdx? gCpNext cpNext with
      | some cIdx =>
        let gCpRes := Idle.settle (olActivateManaOnlyToStack gCpNext ⟨0⟩ cp.id cIdx) 20
        (gCpRes.object! cp.id).status.plusOnePlusOne == 1
      | none => false
    | none => false
  -- (ii) Layer 3 text changes (CR 612.2):
  -- Color-word change white->blue does NOT change `Outlast {W}`, DOES change `Outlast—Discard a white card.` -> blue!
  let (gTcW0, tcWId) := olAddPerm (withWhiteMana olMain ⟨0⟩ 1) olPlainWhite ⟨0⟩ (sick := false)
  let gTcW1 := gTcW0.createEffect (.layered (.objects #[tcWId]) (.text (.replaceColorWord .white .blue)) .untilEndOfTurn)
  let tcWIdx := (olOutlastIdx? gTcW1 (gTcW1.object! tcWId)).get!
  let gTcWRes := Idle.settle (olActivateManaOnlyToStack gTcW1 ⟨0⟩ tcWId tcWIdx) 20
  let manaImmuneOk := (gTcWRes.object! tcWId).status.plusOnePlusOne == 1
  let (gTcDisc0, tcDId) := olAddPerm (addToHand olMain olBlueCard ⟨0⟩) olDiscardWhiteOutlast ⟨0⟩ (sick := false)
  let tcDIdx := (olOutlastIdx? gTcDisc0 (gTcDisc0.object! tcDId)).get!
  let beforeBlueBlocked := !(gTcDisc0.activateAbility ⟨0⟩ tcDId tcDIdx).isOk
  let gTcDisc1 := gTcDisc0.createEffect (.layered (.objects #[tcDId]) (.text (.replaceColorWord .white .blue)) .untilEndOfTurn)
  let blueHandId := (handCardNamed gTcDisc1 ⟨0⟩ "Blue Squire Outlast Test").id
  let gTcDiscAct := mustApply gTcDisc1 ⟨0⟩ (.activate tcDId tcDIdx)
  let gTcDiscRes := Idle.settle (mustApply gTcDiscAct ⟨0⟩ (.choosePermanents #[blueHandId])) 20
  let colorWordChangedOk := beforeBlueBlocked && (gTcDiscRes.object! tcDId).status.plusOnePlusOne == 1
  -- Creature-type change Goblin->Elf transforms `Outlast—Sacrifice a Goblin.` into Elf!
  let (gTcGob0, tcGId) := olAddPerm (addPermanent olMain olVanillaElf ⟨0⟩ ⟨0⟩) olSacGoblinOutlast ⟨0⟩ (sick := false)
  let elfId := (namedPermanent gTcGob0 "Elf Scout Outlast Test").id
  let tcGIdx := (olOutlastIdx? gTcGob0 (gTcGob0.object! tcGId)).get!
  let gTcGob1 := gTcGob0.createEffect (.layered (.objects #[tcGId]) (.text (.replaceCreatureType .goblin .elf)) .untilEndOfTurn)
  let gTcGobAct := mustApply gTcGob1 ⟨0⟩ (.activate tcGId tcGIdx)
  let gTcGobRes := Idle.settle (mustApply gTcGobAct ⟨0⟩ (.choosePermanents #[elfId])) 20
  let subtypeChangedOk :=
    !onBattlefield gTcGobRes "Elf Scout Outlast Test" &&
    (gTcGobRes.object! tcGId).status.plusOnePlusOne == 1
  copyOk && manaImmuneOk && colorWordChangedOk && subtypeChangedOk

-- 7b. Layer 6 grants: static, Equipment, Aura, Emblem, temporary, `Max speed —` (incl. CR 702.178b
-- non-battlefield guard), `Solved —`, `∞ —`, Backup, and `copyActivatedFrom` (*Necrotic Ooze*)!
#guard
  -- (i) Static grant (`Creatures you control have outlast {W}`) + Emblem grant
  let (gSt0, bearId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 4) olStaticGrant ⟨0⟩ ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let stIdx := (olOutlastIdx? gSt0 (gSt0.object! bearId)).get!
  let gStRes := Idle.settle (olActivateManaOnlyToStack gSt0 ⟨0⟩ bearId stIdx) 20
  let staticGrantOk := (gStRes.object! bearId).status.plusOnePlusOne == 1
  let emblemDef : CardDef := {
    name := "Outlast Emblem"
    types := #[]
    staticAbilities := olStaticGrant.staticAbilities
  }
  let (gEmb0, embBearId) := olAddPerm ((olEveryColor olMain ⟨0⟩ 4).createCommandObject ⟨0⟩ emblemDef)
    olVanillaBear ⟨0⟩ (sick := false)
  let embIdx := (olOutlastIdx? gEmb0 (gEmb0.object! embBearId)).get!
  let gEmbRes := Idle.settle (olActivateManaOnlyToStack gEmb0 ⟨0⟩ embBearId embIdx) 20
  let emblemGrantOk := (gEmbRes.object! embBearId).status.plusOnePlusOne == 1
  -- (ii) Equipment & Aura & Temporary grant
  let (gEq0, eqBearId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olVanillaBear ⟨0⟩ (sick := false)
  let (gEq1, _) := gEq0.allocObject olEquipGrant ⟨0⟩ .battlefield (some ⟨0⟩) (attachedTo := some eqBearId)
  let eqIdx := (olOutlastIdx? gEq1 (gEq1.object! eqBearId)).get!
  let gEqRes := Idle.settle (olActivateManaOnlyToStack gEq1 ⟨0⟩ eqBearId eqIdx) 20
  let (gAu0, auBearId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olVanillaBear ⟨0⟩ (sick := false)
  let gAu1 := addAttachedAura gAu0 olAuraGrant (gAu0.object! auBearId) ⟨0⟩ ⟨0⟩
  let auIdx := (olOutlastIdx? gAu1 (gAu1.object! auBearId)).get!
  let gAuRes := Idle.settle (olActivateManaOnlyToStack gAu1 ⟨0⟩ auBearId auIdx) 20
  let (gTmp0, tmpBearId) := olAddPerm (addToHand (olEveryColor olMain ⟨0⟩ 4) olTempGrantSpell ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let tmpCardId := (handCardNamed gTmp0 ⟨0⟩ "Instant Training Outlast Test").id
  let gTmp1 := Idle.settle (mustApply (proposeTargeted gTmp0 ⟨0⟩ tmpCardId (.permanent tmpBearId)) ⟨0⟩ .pay) 20
  let tmpIdx := (olOutlastIdx? gTmp1 (gTmp1.object! tmpBearId)).get!
  let gTmpRes := Idle.settle (olActivateManaOnlyToStack gTmp1 ⟨0⟩ tmpBearId tmpIdx) 20
  let equipAuraTempOk :=
    (gEqRes.object! eqBearId).status.plusOnePlusOne == 1 &&
    (gAuRes.object! auBearId).status.plusOnePlusOne == 1 &&
    (gTmpRes.object! tmpBearId).status.plusOnePlusOne == 1
  -- (iii) `Max speed — Outlast {W}` (inactive at speed 3, active at speed 4, NOT granted in hand per CR 702.178b!)
  let gSp3 := olEveryColor (olMain.record (GameEvent.speedSet olMain.turnNumber ⟨0⟩ 3 (cause := .gameRule .speedIncrease))) ⟨0⟩ 4
  let gSp4 := olEveryColor (olMain.record (GameEvent.speedSet olMain.turnNumber ⟨0⟩ 4 (cause := .gameRule .speedIncrease))) ⟨0⟩ 4
  let (gMs3, ms3Id) := olAddPerm gSp3 olMaxSpeedCreature ⟨0⟩ (sick := false)
  let (gMs4, ms4Id) := olAddPerm gSp4 olMaxSpeedCreature ⟨0⟩ (sick := false)
  let gMsHand := addToHand gSp4 olMaxSpeedCreature ⟨0⟩
  let msHandObj := handCardNamed gMsHand ⟨0⟩ "Speed Outlast Test"
  let maxSpeedOk :=
    (olOutlastIdx? gMs3 (gMs3.object! ms3Id)).isNone &&
    !gMsHand.hasKeyword msHandObj (·.matchesTag (.param .outlast)) &&
    match olOutlastIdx? gMs4 (gMs4.object! ms4Id) with
    | some msIdx =>
      let gMsRes := Idle.settle (olActivateManaOnlyToStack gMs4 ⟨0⟩ ms4Id msIdx) 20
      (gMsRes.object! ms4Id).status.plusOnePlusOne == 1
    | none => false
  -- (iv) `Solved — Creatures you control have outlast {W}.` & `∞ — Outlast {W}`
  let (gSol0, solBearId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 4) olSolvedCase ⟨0⟩ ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let solCaseId := (namedPermanent gSol0 "Case of the Enduring Test").id
  let gSol1 := gSol0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .solved true) } #[] (some solCaseId)
  let solvedOk :=
    (olOutlastIdx? gSol0 (gSol0.object! solBearId)).isNone &&
    match olOutlastIdx? gSol1 (gSol1.object! solBearId) with
    | some sIdx =>
      let gSolRes := Idle.settle (olActivateManaOnlyToStack gSol1 ⟨0⟩ solBearId sIdx) 20
      (gSolRes.object! solBearId).status.plusOnePlusOne == 1
    | none => false
  let (gInf0, infId) := olAddPerm (olEveryColor olMain ⟨0⟩ 4) olInfinityCreature ⟨0⟩ (sick := false)
  let gInf1 := gInf0.applyAbilityEffect ⟨0⟩ { body := .permanent (.setDesignation .this .harnessed true) } #[] (some infId)
  let infinityOk :=
    (olOutlastIdx? gInf0 (gInf0.object! infId)).isNone &&
    match olOutlastIdx? gInf1 (gInf1.object! infId) with
    | some iIdx =>
      let gInfRes := Idle.settle (olActivateManaOnlyToStack gInf1 ⟨0⟩ infId iIdx) 20
      (gInfRes.object! infId).status.plusOnePlusOne == 1
    | none => false
  -- (v) `Backup 1` grants `Outlast {W}` to target creature until end of turn, and target can activate it!
  let (gBk0, bkBearId) := olAddPerm (addToHand (olEveryColor olMain ⟨0⟩ 8) olBackupCreature ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let bkCardId := (handCardNamed gBk0 ⟨0⟩ "Outlast Mentor Test").id
  let gBkCast := mustApply (mustApply gBk0 ⟨0⟩ (.cast bkCardId)) ⟨0⟩ .pay
  let gBkEtb := mustApply (mustApply gBkCast ⟨0⟩ .pass) ⟨1⟩ .pass
  let gBkTarget :=
    match gBkEtb.pending with
    | .chooseTargets p => Idle.settle (mustApply gBkEtb p (.target (.permanent bkBearId))) 20
    | _ => Idle.settle gBkEtb 20
  let backupOk :=
    (gBkTarget.object! bkBearId).status.plusOnePlusOne == 1 &&
    match olOutlastIdx? gBkTarget (gBkTarget.object! bkBearId) with
    | some bIdx =>
      let gBkRes := Idle.settle (olActivateManaOnlyToStack gBkTarget ⟨0⟩ bkBearId bIdx) 20
      (gBkRes.object! bkBearId).status.plusOnePlusOne == 2
    | none => false
  -- (vi) `copyActivatedFrom` (*Necrotic Ooze*): copies Outlast from a creature card in your graveyard!
  let (gOoze0, oozeId) := olAddPerm (addToGraveyard (olEveryColor olMain ⟨0⟩ 4) olPlainWhite ⟨0⟩)
    olNecroticOoze ⟨0⟩ (sick := false)
  let oozeOk :=
    match olOutlastIdx? gOoze0 (gOoze0.object! oozeId) with
    | some oIdx =>
      let gOozeRes := Idle.settle (olActivateManaOnlyToStack gOoze0 ⟨0⟩ oozeId oIdx) 20
      (gOozeRes.object! oozeId).status.tapped &&
      (gOozeRes.object! oozeId).status.plusOnePlusOne == 1
    | none => false
  staticGrantOk && emblemGrantOk && equipAuraTempOk && maxSpeedOk && solvedOk &&
    infinityOk && backupOk && oozeOk

-- 7c. Layer 6 removals, CR 613.7a timestamps, CR 101.2 `cantHaveKeywords`, CR 613.8 dependencies,
-- `"with"`/`"without outlast"` predicates (battlefield & graveyard), & Morph face-down masking!
#guard
  -- (i) `loseAllAbilities` & selective `loseKeywords` (removing Outlast {W} keeps Outlast {1}{B}!)
  let (gAll0, allId) := olAddPerm (addPermanent olMain olStaticLoseAll ⟨0⟩ ⟨0⟩) olPlainWhite ⟨0⟩ (sick := false)
  let (gSel0, selId) := olAddPerm (addPermanent (olEveryColor olMain ⟨0⟩ 6) olStaticLoseOutlastW ⟨0⟩ ⟨0⟩)
    olDualDistinct ⟨0⟩ (sick := false)
  let selAbs := gSel0.activatedAbilitiesOf (gSel0.object! selId)
  let removalsOk :=
    (gAll0.activatedAbilitiesOf (gAll0.object! allId)).isEmpty &&
    selAbs.size == 1 &&
    selAbs[0]!.cost.manaCost == ManaCost.ofGenericAndColor 1 .black &&
    (let gSelRes := Idle.settle (olActivateManaOnlyToStack gSel0 ⟨0⟩ selId 0) 20
     (gSelRes.object! selId).status.plusOnePlusOne == 1)
  -- (ii) CR 613.7a timestamps: lose Outlast {W} THEN grant Outlast {W} -> has it; grant THEN lose -> loses it!
  let (gTsA, tsAId) := olAddPerm (addPermanent (addPermanent olMain olStaticLoseOutlastW ⟨0⟩ ⟨0⟩) olStaticGrant ⟨0⟩ ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let (gTsB, tsBId) := olAddPerm (addPermanent (addPermanent olMain olStaticGrant ⟨0⟩ ⟨0⟩) olStaticLoseOutlastW ⟨0⟩ ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let timestampsOk :=
    (olOutlastIdx? gTsA (gTsA.object! tsAId)).isSome &&
    (olOutlastIdx? gTsB (gTsB.object! tsBId)).isNone
  -- (iii) CR 101.2 `cantHaveKeywords`: suppresses opponent's Outlast {W} (even granted later), keeps Outlast {1}{B}!
  let (gCh0, chId) := olAddPerm (addPermanent (addPermanent olMain olCantHaveOutlastW ⟨1⟩ ⟨1⟩) olStaticGrant ⟨0⟩ ⟨0⟩)
    olDualDistinct ⟨0⟩ (sick := false)
  let chAbs := gCh0.activatedAbilitiesOf (gCh0.object! chId)
  let cantHaveOk :=
    chAbs.size == 1 &&
    chAbs[0]!.cost.manaCost == ManaCost.ofGenericAndColor 1 .black
  -- (iv) CR 613.8 Layer 6 dependency: `Creatures you control with outlast have vigilance` sees
  -- `Creatures you control have outlast {W}` regardless of entry order!
  let (gDepA, depAId) := olAddPerm (addPermanent (addPermanent olMain olPredDepVigilance ⟨0⟩ ⟨0⟩) olStaticGrant ⟨0⟩ ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let (gDepB, depBId) := olAddPerm (addPermanent (addPermanent olMain olStaticGrant ⟨0⟩ ⟨0⟩) olPredDepVigilance ⟨0⟩ ⟨0⟩)
    olVanillaBear ⟨0⟩ (sick := false)
  let depOk :=
    gDepA.hasVigilance (gDepA.object! depAId) &&
    gDepB.hasVigilance (gDepB.object! depBId)
  -- (v) `with` / `without outlast` predicates (battlefield & graveyard) + `Strip Outlast Test`
  let gPred0 := addPermanent (addPermanent (addPermanent (addPermanent (olEveryColor olMain ⟨0⟩ 6)
    olPredBuff ⟨0⟩ ⟨0⟩) olWithoutCantBlock ⟨0⟩ ⟨0⟩) olPlainWhite ⟨1⟩ ⟨1⟩) olVanillaBear ⟨1⟩ ⟨1⟩
  let predSq := namedPermanent gPred0 "Outlast Squire Test"
  let predBear := namedPermanent gPred0 "Vanilla Bear Outlast Test"
  let predBeforeOk :=
    gPred0.power predSq == 3 &&
    gPred0.power predBear == 2 &&
    gPred0.mayDeclareAsBlocker predSq &&
    !gPred0.mayDeclareAsBlocker predBear
  let gPredHand := addToHand gPred0 olLoseOutlastWSpell ⟨0⟩
  let stripId := (handCardNamed gPredHand ⟨0⟩ "Strip Outlast Test").id
  let gPredAfter := Idle.settle (mustApply (proposeTargeted gPredHand ⟨0⟩ stripId (.permanent predSq.id)) ⟨0⟩ .pay) 20
  let predAfterOk :=
    gPredAfter.power (gPredAfter.object! predSq.id) == 2 &&
    !gPredAfter.mayDeclareAsBlocker (gPredAfter.object! predSq.id)
  let gGy := addToGraveyard olMain olPlainWhite ⟨0⟩
  let gyObj := gGy.object! (gGy.player ⟨0⟩).graveyard[0]!
  let gyPredOk := gGy.hasKeyword gyObj (·.matchesTag (.param .outlast))
  -- (vi) Morph face-down masking (CR 708.2a / 708.8): no Outlast while face down; gains Outlast once turned face up!
  let gM0 := addToHand (olEveryColor olMain ⟨0⟩ 8) olMorphOutlast ⟨0⟩
  let mCardId := (handCardNamed gM0 ⟨0⟩ "Masked Outlast Test").id
  let gMRes := Idle.settle
    (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCardId)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 20
  let mPerm := gMRes.battlefield.find? (fun o => o.status.faceDown && gMRes.controlledBy o ⟨0⟩)
  let morphOk :=
    match mPerm with
    | some mp =>
      (olOutlastIdx? gMRes mp).isNone &&
      !gMRes.hasKeyword mp (·.matchesTag (.param .outlast)) &&
      (let gMNext := olEveryColor (olNextMainOf gMRes ⟨0⟩) ⟨0⟩ 6
       let gTurnUp := Idle.settle (mustApply (mustApply gMNext ⟨0⟩ (.activate mp.id 0)) ⟨0⟩ .pay) 20
       let upObj := gTurnUp.object! mp.id
       !upObj.status.faceDown &&
       gTurnUp.hasKeyword upObj (·.matchesTag (.param .outlast)) &&
       match olOutlastIdx? gTurnUp upObj with
       | some mIdx =>
         let gOutRes := Idle.settle (olActivateManaOnlyToStack gTurnUp ⟨0⟩ mp.id mIdx) 20
         (gOutRes.object! mp.id).status.plusOnePlusOne == 1
       | none => false)
    | none => false
  removalsOk && timestampsOk && cantHaveOk && depOk && predBeforeOk && predAfterOk && gyPredOk && morphOk

/-! ### 8. Multiplayer (3-Player FFA & Two-Headed Giant) & `Game.replayEvents` Determinism -/

#guard
  -- (i) 3-player FFA: active player activates Outlast -> priority passes around both opponents;
  -- if active player concedes while Outlast is on the stack (CR 800.4a), ability is removed cleanly!
  let g3p0 := skipTo miniThreePlayer .precombatMain 40
  let ap3 := g3p0.activePlayer
  let (g3p1, sq3Id) := olAddPerm (olEveryColor g3p0 ap3 4) olPlainWhite ap3 (sick := false)
  let idx3 := (olOutlastIdx? g3p1 (g3p1.object! sq3Id)).get!
  let g3pStack := olActivateManaOnlyToStack g3p1 ap3 sq3Id idx3
  let g3pDone := Idle.settle g3pStack 20
  let g3pConcede := Idle.settle (mustApply g3pStack ap3 .concede) 20
  let threePlayerOk :=
    g3pStack.stack.size == 1 &&
    (g3pDone.object! sq3Id).status.plusOnePlusOne == 1 &&
    !g3pConcede.over &&
    !g3pConcede.stillInGame ap3 &&
    g3pConcede.stack.isEmpty
  -- (ii) Two-Headed Giant (CR 810.5): per-head control & mana isolation
  let g2h0 := skipTo miniTwoHeadedGiant .precombatMain 40
  let p0 := g2h0.activePlayer
  let mate := (g2h0.livingPlayers.find? fun pl => pl.id != p0 && g2h0.areTeammates p0 pl.id).get!.id
  let opp := (g2h0.livingOpponents p0)[0]!.id
  let (g2h1, p0CrId) := olAddPerm (olEveryColor g2h0 p0 4) olPlainWhite p0 (sick := false)
  let (g2h2, oppCrId) := olAddPerm (olEveryColor g2h1 opp 4) olPlainWhite opp (sick := false)
  let p0Idx := (olOutlastIdx? g2h2 (g2h2.object! p0CrId)).get!
  let oppIdx := (olOutlastIdx? g2h2 (g2h2.object! oppCrId)).get!
  -- Teammate cannot activate P0's creature even when holding priority; opposing team cannot activate during P0's turn
  let g2hMatePrio := mustApply g2h2 p0 .pass
  let g2hRes := Idle.settle (olActivateManaOnlyToStack g2h2 p0 p0CrId p0Idx) 20
  let twoHgOk :=
    !(g2hMatePrio.activateAbility mate p0CrId p0Idx).isOk &&
    !(g2h2.activateAbility opp oppCrId oppIdx).isOk &&
    (g2hRes.object! p0CrId).status.plusOnePlusOne == 1 &&
    (g2hRes.object! oppCrId).status.plusOnePlusOne == 0
  -- (iii) `Game.replayEvents` determinism across Outlast + non-commuting CR 616.1 choice + resolution
  let (gRep0, repId) := olAddPerm
    (addPermanent (addPermanent (olEveryColor olMain ⟨0⟩ 4) olHardenedScales ⟨0⟩ ⟨0⟩) olDoublingSeason ⟨0⟩ ⟨0⟩)
    olPlainWhite ⟨0⟩ (sick := false)
  let repIdx := (olOutlastIdx? gRep0 (gRep0.object! repId)).get!
  let gRepStack := olActivateManaOnlyToStack gRep0 ⟨0⟩ repId repIdx
  let gRepPaused := mustApply (mustApply gRepStack ⟨0⟩ .pass) ⟨1⟩ .pass
  let gRepEnd :=
    match gRepPaused.pending with
    | .chooseReplacement p choices =>
      match choices.find? (·.kind == .extraPlusOneCounter) with
      | some scId => Idle.settle (mustApply gRepPaused p (.chooseReplacement scId)) 20
      | none => Idle.settle gRepPaused 20
    | _ => Idle.settle gRepPaused 20
  let replayed := Game.replayEvents gRepEnd.events
  let replayOk :=
    replayed == gRepEnd &&
    (replayed.object! repId).status.plusOnePlusOne == 4 &&
    (replayed.object! repId).status.tapped
  threePlayerOk && twoHgOk && replayOk

end Mtg.Engine.Tests
