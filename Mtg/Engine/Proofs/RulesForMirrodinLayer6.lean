import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.163 For Mirrodin! AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesForMirrodinLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.163 (For Mirrodin!)** (sole subrule **CR 702.163a**; `Game/Layers/Snapshot.lean`
+ `Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.163a** (AST, `MechanicKeyword.forMirrodin` / `SimpleKeyword.mechanic .forMirrodin`
  canonical Oracle name `"for Mirrodin!"` and parsing across lowercase/canonical/title/uppercase
  forms with strict trailing-`!` enforcement, `KeywordTag` matching and `hasTag` equivalence with
  `KeywordAbility.hasForMirrodin`, exact `KeywordAbility.expand Keyword.forMirrodin` producing the
  sole `"When this Equipment enters, create a 2/2 red Rebel creature token, then attach this
  Equipment to it."` triggered ability `forMirrodinTrigger` with zero static/activated/
  special-action/additional-cost/alternative-cost/spell-instruction expansions,
  `usesLookBack = false` per CR 603.10, `isAttackTrigger = false`, `activeZones = #[.battlefield]`
  per CR 113.6, `interveningIf? = none` per CR 603.4, `effect.targets = .none` per CR 115.10a,
  `grouping = .perOccurrence` per CR 603.2c, `limit = .unlimited`, `isManaAbility = false` per
  CR 605.1b, `isManaSpentCastScry = false`, exact `TokenSpec.forMirrodinRebel` 2/2 red Rebel
  creature token specification per CR 105.1 / 105.2a / 111.3, Layer-3 text-change invariance across
  `Keyword.forMirrodin`, `hasForMirrodin`, and `forMirrodinCount` — including immunity to
  color-word and creature-type text changes — plus empty text-change invariance on
  `forMirrodinTrigger` per CR 612.2 / 613.1c, and `EventObject` / `staticLkiHasKeyword` /
  `viewHasKeywordWith` LKI consistency per CR 113.7a)
- **CR 113.2c** (cumulative multiplicity of multiple For Mirrodin! instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` retaining every `Keyword.forMirrodin` instance additively
  rather than deduplicating, `KeywordAbility.forMirrodinCount` exact additivity across `add`,
  `merge`, `mergeAll`, and `Array.replicate`, `KeywordAbility.expandAll` emitting one
  `forMirrodinTrigger` per `Keyword.forMirrodin` instance, and exact `expandedKeywordTriggers`
  bijection with `KeywordAbility.forMirrodinCount` across arbitrary keyword arrays)
- **CR 122.1b** (absence of For Mirrodin! keyword counters: `CounterKind.grantedKeyword?_ne_forMirrodin`,
  `keywordCounterAbilities_hasForMirrodin_false`, and `keywordCounterAbilities_forMirrodinCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 612.2 / 613.1a,c,f / 702.163a / 708.2a**
  (CR 113.6 battlefield-only zone filter in `keywordFunctionsInZone`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState` face-down/stripped masking and
  face-up multiplicity preservation under arbitrary Layer-3 text changes `oTcs`,
  `applyLayer6Removal` across `.all`, `.loseIndestructible`, and selective `.loseKeywords`,
  `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2 `cantHaveKeywords`
  suppression and `.full`-mode trigger preservation, `evalLayer6Fast` vs. `evalLayer6` agreement on
  keywords, For Mirrodin! count, and triggered abilities, and `Game.snapshot` /
  `lkiEventObjectAsGameObject` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesForMirrodin`, which adds CR 702.163a ETB trigger-pattern
matching (`BatchEventMask` for `hasZoneEnter`, `patternCouldMatchMask`, `zoneEndpointMatches`,
`evalTriggerPred`, `matchZoneAndResourcePattern`, and `matchAtomicPattern` covering non-battlefield
`.moved` and battlefield `.created` entries while excluding phased-out entries, `eventSuppressedByKarn`
suppression, non-battlefield moves, battlefield-leaving moves, other permanents, `.ceasedToExist`,
and `.phasedIn`/`.phasedOut` per CR 603.2c / 603.6a / 603.10 / 702.26b,d), unconditional firing
(`triggerConditionHolds`, CR 603.4), CR 603.2d trigger doubling (ETB doublers, event-agnostic
permanent doublers, and `.extraTrigger` effects, while excluding attack-only and dies-only
doublers), CR 800.4d departed-controller suppression (`enqueueWaitingTriggers`), CR 105.1 /
105.2a / 111.1–111.3, 111.5 / 202.1b / 202.2e / 202.3a printed Rebel token realization
(`forMirrodinRebelPrinted`), `.bind` / `execCreate` / `createKindTokens` / `createToken` /
`expandTokenBatches` / `applyZoneCreatedEvent` / `applyZoneCeasedEvent` token-creation & CR 616.1
replacement semantics, and CR 301.5c / 400.7 / 609.3 / 613.7e / 700.7 / 701.3a–b / 702.16d /
702.151 / 800.4g `execPermanent` / `canAttachSourceTo` / `attachSourceTo` / `stepInterpCont` /
`applyPermanentAttachEvent` Equipment attachment semantics.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- The CR 702.163a Step 1 token-creation instruction creating one 2/2 red Rebel creature token
for the trigger's controller (`TokenSpec.forMirrodinRebel` with empty `EnterMods`). -/
def forMirrodinCreateInstr : Instruction :=
  .create (.tokens .you (.const 1) TokenSpec.forMirrodinRebel {})

/-- The CR 702.163a Step 2 attachment instruction attaching this Equipment to the created token
pool bound in `⟨0⟩` (`chooseFromPool = true`). -/
def forMirrodinAttachInstr : Instruction :=
  .permanent (.attach .this (.stepObjects ⟨0⟩) true)

/-- The CR 702.163a resolution body: create a 2/2 red Rebel creature token, then attach this
Equipment to it. -/
def forMirrodinBody : Instruction :=
  .bind ⟨0⟩ forMirrodinCreateInstr forMirrodinAttachInstr

/-- The CR 702.163a triggered ability expanded from `For Mirrodin!`:
`"When this Equipment enters, create a 2/2 red Rebel creature token, then attach this Equipment to it."` -/
def forMirrodinTrigger : TriggeredAbility :=
  { word := .when
    pattern := TriggerPattern.thisEnters
    effect := { body := forMirrodinBody } }

/-- Number of `For Mirrodin!` instances in `ks` (CR 113.2c cumulative multiplicity). -/
def forMirrodinCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countSimple ks (.mechanic .forMirrodin)

/-- Structural matcher checking whether `spec` is literally `TokenSpec.forMirrodinRebel`. -/
private def isForMirrodinRebelSpec : TokenSpec → Bool
  | .custom s =>
    match s.name?, s.supertypes.toList, s.types.toList, s.subtypes.toList, s.colors,
        s.power?, s.toughness?, s.loyalty?, s.keywords.toList, s.abilities.toList with
    | none, [], [.creature], [sub],
      { white := false, blue := false, black := false, red := true, green := false },
      some (.const 2), some (.const 2), none, [], [] =>
      decide (sub = .rebel)
    | _, _, _, _, _, _, _, _, _, _ => false
  | _ => false

/-- Structural matcher checking whether `mods` is literally the default empty `EnterMods` (`{}`). -/
private def isEmptyEnterModsFm (mods : EnterMods) : Bool :=
  match mods.tapped, mods.attacking, mods.attackingPlayer?, mods.attackingPlayerOnly, mods.mustAttackPlayer?,
      mods.attacksThisCombatIfAble, mods.linkObjects?, mods.goaded, mods.goadIndefinitely,
      mods.attachTo?, mods.attachToPlayer?, mods.counters.toList,
      mods.grantKeywordsUntilEot.toList, mods.grantKeywordsIndefinite.toList,
      mods.delayedAction?, mods.chooseOneCopySource, mods.isEmbalmed, mods.blocking?,
      mods.chooseName with
  | false, false, none, false, none, false, none, false, false, none, none, [], [], [],
    none, false, false, none, false => true
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => false

/-- Recognizer matching exclusively `KeywordAbility.forMirrodinTrigger` (used to establish an exact
bijection between `Keyword.forMirrodin` instances and expanded For Mirrodin! triggers across
arbitrary keyword arrays, distinguishing it from `Job select`, `Living weapon`, and every other
keyword). -/
def isForMirrodinTrigger (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .when,
    .zoneChange (.sameAs .this) (.notIn .battlefield) (.inZones tz) none none none,
    .perOccurrence, none, [.battlefield], .unlimited, [], [],
    .bind ⟨0⟩ (.create (.tokens .you (.const 1) spec mods))
      (.permanent (.attach .this (.stepObjects ⟨0⟩) true)) =>
    match tz.zones.toList, tz.owner with
    | [.battlefield], .any => isForMirrodinRebelSpec spec && isEmptyEnterModsFm mods
    | _, _ => false
  | _, _, _, _, _, _, _, _, _ => false

theorem isForMirrodinTrigger_forMirrodinTrigger :
    isForMirrodinTrigger forMirrodinTrigger = true := by
  simp [isForMirrodinTrigger, forMirrodinTrigger, TriggerPattern.thisEnters,
    TriggerPattern.permanentEnters, ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone,
    TargetSpec.none, forMirrodinBody, forMirrodinCreateInstr, forMirrodinAttachInstr,
    isForMirrodinRebelSpec, TokenSpec.forMirrodinRebel, TokenSpec.creature, ColorSet.singleton,
    isEmptyEnterModsFm]

end KeywordAbility

namespace Game

/-- True when `o` currently has any `For Mirrodin!` keyword ability in Layer 6 (CR 702.163a). -/
def hasForMirrodin (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o (.mechanic .forMirrodin)

/-- Number of `For Mirrodin!` instances currently on `o` in Layer 6 keywords
(CR 113.2c / 702.163a). -/
def forMirrodinCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.forMirrodinCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `Keyword.forMirrodin` -/

private theorem list_countSimple_forMirrodin_filter_eq (p : KeywordAbility → Bool)
    (xs : List KeywordAbility) (init : Nat) :
    (xs.filter p).foldl (fun n k => if k == Keyword.forMirrodin then n + 1 else n) init =
      if p Keyword.forMirrodin then
        xs.foldl (fun n k => if k == Keyword.forMirrodin then n + 1 else n) init
      else init := by
  induction xs generalizing init with
  | nil =>
    cases p Keyword.forMirrodin <;> rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | true =>
      by_cases hk : k = Keyword.forMirrodin
      · subst hk
        have hbeq : (Keyword.forMirrodin == Keyword.forMirrodin) = true :=
          (keyword_beq_simple_iff Keyword.forMirrodin (.mechanic .forMirrodin)).mpr rfl
        simp only [List.foldl_cons, hp, hbeq, ↓reduceIte]
        have h := ih (init + 1)
        simpa [hp] using h
      · have hbeq : (k == Keyword.forMirrodin) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .forMirrodin)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | false =>
      by_cases hk : k = Keyword.forMirrodin
      · subst hk
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        have h := ih init
        simpa [hp] using h
      · have hbeq : (k == Keyword.forMirrodin) = false :=
          Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .forMirrodin)).mp h)
        simp only [List.foldl_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih init

private theorem array_filter_forMirrodinCount_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.forMirrodinCount (ks.filter p) =
      if p Keyword.forMirrodin then KeywordAbility.forMirrodinCount ks else 0 := by
  unfold KeywordAbility.forMirrodinCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, Array.toList_filter, ← Array.foldl_toList]
  exact list_countSimple_forMirrodin_filter_eq p ks.toList 0

private theorem foldl_forMirrodinCount_add_init (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.forMirrodin then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.forMirrodin then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    cases h : (k == Keyword.forMirrodin) with
    | true =>
      simp only [List.foldl_cons, h, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    | false =>
      simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init

/-! ### 1. CR 702.163a — AST, Canonical Name, Parsing, Tag Matching, Expansion, Rebel Token Spec & Layer-3 Invariance -/

namespace MechanicKeyword

/-- CR 702.163a: Canonical Oracle text name of `MechanicKeyword.forMirrodin`. -/
theorem forMirrodin_oracleName : MechanicKeyword.forMirrodin.oracleName = "for Mirrodin!" := rfl

/-- CR 702.163a: `MechanicKeyword.forMirrodin` belongs to `MechanicKeyword.all`. -/
theorem forMirrodin_mem_all : MechanicKeyword.forMirrodin ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .forMirrodin

/-- CR 702.163a: `MechanicKeyword.ofName?` parses `"for mirrodin!"` and `"for Mirrodin!"` to
`some .forMirrodin` and strictly rejects `"for mirrodin"` without its trailing `!`. -/
theorem forMirrodin_ofName? :
    MechanicKeyword.ofName? "for mirrodin!" = some .forMirrodin ∧
    MechanicKeyword.ofName? "for Mirrodin!" = some .forMirrodin ∧
    MechanicKeyword.ofName? "for mirrodin" = none :=
  ⟨rfl, rfl, rfl⟩

/-- CR 113.2c / CR 702.163a: Multiple instances of For Mirrodin! on the same Equipment trigger
separately (`MechanicKeyword.isCumulative = true`). -/
theorem forMirrodin_isCumulative : MechanicKeyword.forMirrodin.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.163a: Canonical Oracle text name of `SimpleKeyword.mechanic .forMirrodin`. -/
theorem forMirrodin_oracleName :
    (SimpleKeyword.mechanic .forMirrodin).oracleName = "for Mirrodin!" := rfl

/-- CR 702.163a: `SimpleKeyword.mechanic .forMirrodin` belongs to `SimpleKeyword.all`. -/
theorem forMirrodin_mem_all : SimpleKeyword.mechanic .forMirrodin ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .forMirrodin)

/-- CR 702.163a: `SimpleKeyword.ofName?` parses lowercase `"for mirrodin!"` to
`some (.mechanic .forMirrodin)`. -/
theorem forMirrodin_ofName? :
    SimpleKeyword.ofName? "for mirrodin!" = some (.mechanic .forMirrodin) := by
  unfold SimpleKeyword.ofName?
  have htr : "for mirrodin!".trimAscii.copy = "for mirrodin!" :=
    trimAscii_copy_eq_self_of_ends_non_ws "for mirrodin!" (by decide) (by decide)
  have hlow : "for mirrodin!".map Char.toLower = "for mirrodin!" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.163a: `SimpleKeyword.ofName?` parses canonical `"for Mirrodin!"` to
`some (.mechanic .forMirrodin)`. -/
theorem forMirrodin_ofName?_canonical :
    SimpleKeyword.ofName? "for Mirrodin!" = some (.mechanic .forMirrodin) := by
  have heq : SimpleKeyword.ofName? "for Mirrodin!" = SimpleKeyword.ofName? "for mirrodin!" := by
    unfold SimpleKeyword.ofName?
    have htr1 : "for Mirrodin!".trimAscii.copy = "for Mirrodin!" :=
      trimAscii_copy_eq_self_of_ends_non_ws "for Mirrodin!" (by decide) (by decide)
    have htr2 : "for mirrodin!".trimAscii.copy = "for mirrodin!" :=
      trimAscii_copy_eq_self_of_ends_non_ws "for mirrodin!" (by decide) (by decide)
    have hlow1 : "for Mirrodin!".map Char.toLower = "for mirrodin!" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    have hlow2 : "for mirrodin!".map Char.toLower = "for mirrodin!" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr1, htr2, hlow1, hlow2]
  exact heq.trans forMirrodin_ofName?

/-- CR 702.163a: `SimpleKeyword.ofName?` parses title-case `"For Mirrodin!"` to
`some (.mechanic .forMirrodin)`. -/
theorem forMirrodin_ofName?_title :
    SimpleKeyword.ofName? "For Mirrodin!" = some (.mechanic .forMirrodin) := by
  have heq : SimpleKeyword.ofName? "For Mirrodin!" = SimpleKeyword.ofName? "for mirrodin!" := by
    unfold SimpleKeyword.ofName?
    have htr1 : "For Mirrodin!".trimAscii.copy = "For Mirrodin!" :=
      trimAscii_copy_eq_self_of_ends_non_ws "For Mirrodin!" (by decide) (by decide)
    have htr2 : "for mirrodin!".trimAscii.copy = "for mirrodin!" :=
      trimAscii_copy_eq_self_of_ends_non_ws "for mirrodin!" (by decide) (by decide)
    have hlow1 : "For Mirrodin!".map Char.toLower = "for mirrodin!" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    have hlow2 : "for mirrodin!".map Char.toLower = "for mirrodin!" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr1, htr2, hlow1, hlow2]
  exact heq.trans forMirrodin_ofName?

/-- CR 702.163a: `SimpleKeyword.ofName?` strictly rejects `"For Mirrodin"` without its trailing `!`. -/
theorem forMirrodin_ofName?_noBang_none :
    SimpleKeyword.ofName? "For Mirrodin" = none := by
  unfold SimpleKeyword.ofName?
  have htr : "For Mirrodin".trimAscii.copy = "For Mirrodin" :=
    trimAscii_copy_eq_self_of_ends_non_ws "For Mirrodin" (by decide) (by decide)
  have hlow : "For Mirrodin".map Char.toLower = "for mirrodin" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 113.2c / CR 702.163a: Multiple instances of For Mirrodin! on the same Equipment trigger
separately (`SimpleKeyword.isCumulative = true`). -/
theorem forMirrodin_isCumulative : (SimpleKeyword.mechanic .forMirrodin).isCumulative = true := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / CR 613.1c / CR 702.163a: Layer-3 text-changing effects (including
color-word changes like red → blue and creature-type changes like Rebel → Elf) leave
`Keyword.forMirrodin` completely unchanged. -/
theorem applyTextChanges_forMirrodin (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.forMirrodin = Keyword.forMirrodin :=
  applyTextChanges_simple (.mechanic .forMirrodin) tcs

/-- CR 612.2 / CR 613.1c / CR 702.163a: Concrete color-word and creature-type text-change immunity
on `Keyword.forMirrodin`. -/
theorem applyTextChanges_forMirrodin_colorAndSubtype (c1 c2 : Color) (s1 s2 : CardSubtype) :
    HasTextChange.applyTextChanges #[.replaceColorWord c1 c2] Keyword.forMirrodin = Keyword.forMirrodin ∧
    HasTextChange.applyTextChanges #[.replaceCreatureType s1 s2] Keyword.forMirrodin = Keyword.forMirrodin :=
  ⟨applyTextChanges_forMirrodin _, applyTextChanges_forMirrodin _⟩

/-- Empty Layer-3 text-change list leaves `forMirrodinTrigger` unchanged. -/
theorem applyTextChanges_empty_forMirrodinTrigger :
    HasTextChange.applyTextChanges (#[] : Array TextChange) KeywordAbility.forMirrodinTrigger =
      KeywordAbility.forMirrodinTrigger := rfl

end HasTextChange

namespace TokenSpec

/-- CR 702.163a / CR 105.1 / CR 105.2a / CR 111.3: `TokenSpec.forMirrodinRebel` defines the exact
custom token specification for a 2/2 red Rebel creature token (`name? := none` leaves the token
unnamed in the spec; `buildCustomTokenPrinted` currently realizes this as the subtype-only default
`"Rebel"`, outside CR 111.4's `"Rebel Token"` naming rule). -/
theorem forMirrodinRebel_spec :
    TokenSpec.forMirrodinRebel = .custom {
      name? := none
      supertypes := #[]
      types := #[.creature]
      subtypes := #[.rebel]
      colors := ColorSet.singleton .red
      power? := some (.const 2)
      toughness? := some (.const 2)
      loyalty? := none
      keywords := #[]
      abilities := #[]
    } := rfl

/-- CR 105.1 / CR 105.2a / CR 702.163a: The For Mirrodin! Rebel token's color set is monocolored
red (`red = true`, all other four colors `false`, `count = 1`, `isColorless = false`,
`isMonocolored = true`, `isMulticolored = false`). -/
theorem forMirrodinRebel_colors :
    (ColorSet.singleton .red).contains .white = false ∧
    (ColorSet.singleton .red).contains .blue = false ∧
    (ColorSet.singleton .red).contains .black = false ∧
    (ColorSet.singleton .red).contains .red = true ∧
    (ColorSet.singleton .red).contains .green = false ∧
    (ColorSet.singleton .red).count = 1 ∧
    (ColorSet.singleton .red).isColorless = false ∧
    (ColorSet.singleton .red).isMonocolored = true ∧
    (ColorSet.singleton .red).isMulticolored = false := by
  decide

end TokenSpec

namespace KeywordAbility

/-- CR 113.2c / CR 702.163a: `Keyword.forMirrodin` is cumulative (`isCumulative = true`). -/
theorem isCumulative_forMirrodin : Keyword.forMirrodin.isCumulative = true := rfl

/-- CR 702.163a: `KeywordAbility.ofSimpleName?` parses lowercase `"for mirrodin!"` to
`some Keyword.forMirrodin`. -/
theorem ofSimpleName?_forMirrodin :
    KeywordAbility.ofSimpleName? "for mirrodin!" = some Keyword.forMirrodin := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "for mirrodin!".trimAscii.copy = "for mirrodin!" :=
    trimAscii_copy_eq_self_of_ends_non_ws "for mirrodin!" (by decide) (by decide)
  have hlow : "for mirrodin!".map Char.toLower = "for mirrodin!" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.forMirrodin_ofName?]
  rfl

/-- CR 702.163a: `KeywordAbility.ofSimpleName?` parses canonical `"for Mirrodin!"` to
`some Keyword.forMirrodin`. -/
theorem ofSimpleName?_forMirrodin_canonical :
    KeywordAbility.ofSimpleName? "for Mirrodin!" = some Keyword.forMirrodin := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "for Mirrodin!".trimAscii.copy = "for Mirrodin!" :=
    trimAscii_copy_eq_self_of_ends_non_ws "for Mirrodin!" (by decide) (by decide)
  have hlow : "for Mirrodin!".map Char.toLower = "for mirrodin!" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.forMirrodin_ofName?]
  rfl

/-- CR 702.163a: `KeywordAbility.ofSimpleName?` parses title-case `"For Mirrodin!"` to
`some Keyword.forMirrodin`. -/
theorem ofSimpleName?_forMirrodin_title :
    KeywordAbility.ofSimpleName? "For Mirrodin!" = some Keyword.forMirrodin := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "For Mirrodin!".trimAscii.copy = "For Mirrodin!" :=
    trimAscii_copy_eq_self_of_ends_non_ws "For Mirrodin!" (by decide) (by decide)
  have hlow : "For Mirrodin!".map Char.toLower = "for mirrodin!" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.forMirrodin_ofName?]
  rfl

/-- CR 702.163a: `KeywordAbility.ofSimpleName?` parses uppercase `"FOR MIRRODIN!"` to
`some Keyword.forMirrodin`. -/
theorem ofSimpleName?_forMirrodin_upper :
    KeywordAbility.ofSimpleName? "FOR MIRRODIN!" = some Keyword.forMirrodin := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "FOR MIRRODIN!".trimAscii.copy = "FOR MIRRODIN!" :=
    trimAscii_copy_eq_self_of_ends_non_ws "FOR MIRRODIN!" (by decide) (by decide)
  have hlow : "FOR MIRRODIN!".map Char.toLower = "for mirrodin!" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.forMirrodin_ofName?]
  rfl

/-- CR 702.163a: `KeywordAbility.ofSimpleName?` strictly rejects `"For Mirrodin"` without its
trailing `!`. -/
theorem ofSimpleName?_forMirrodin_noBang_none :
    KeywordAbility.ofSimpleName? "For Mirrodin" = none := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "For Mirrodin".trimAscii.copy = "For Mirrodin" :=
    trimAscii_copy_eq_self_of_ends_non_ws "For Mirrodin" (by decide) (by decide)
  have hlow : "For Mirrodin".map Char.toLower = "for mirrodin" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  have hnone : SimpleKeyword.ofName? "for mirrodin" = none := by
    unfold SimpleKeyword.ofName?
    have htr2 : "for mirrodin".trimAscii.copy = "for mirrodin" :=
      trimAscii_copy_eq_self_of_ends_non_ws "for mirrodin" (by decide) (by decide)
    have hlow2 : "for mirrodin".map Char.toLower = "for mirrodin" :=
      String.toList_inj.mp (by rw [String.toList_map]; decide)
    rw [htr2, hlow2]
    rfl
  rw [hnone]
  have hend : ("for mirrodin" : String).endsWith "walk" = false := by
    rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_eq_false_iff,
      String.copy_toSlice]
    decide
  simp [hend]

/-- CR 702.163a: `Keyword.forMirrodin` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .forMirrodin`. -/
theorem matchesTag_forMirrodin_simple_iff (sk : SimpleKeyword) :
    Keyword.forMirrodin.matchesTag (.simple sk) = true ↔ sk = .mechanic .forMirrodin :=
  matchesTag_simple_simple_iff (.mechanic .forMirrodin) sk

/-- CR 702.163a: `Keyword.forMirrodin` never matches any parameterized keyword tag. -/
theorem matchesTag_forMirrodin_param (pt : ParamKeywordTag) :
    Keyword.forMirrodin.matchesTag (.param pt) = false :=
  matchesTag_simple_param (.mechanic .forMirrodin) (by decide) pt

/-- CR 702.163a: A `KeywordAbility` matches `KeywordTag.simple (.mechanic .forMirrodin)` if and
only if it is `Keyword.forMirrodin`. -/
theorem matchesTag_eq_simple_forMirrodin_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .forMirrodin)) = true ↔ kw = Keyword.forMirrodin := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .forMirrodin) = true ↔
      KeywordAbility.simple sk = Keyword.forMirrodin
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.163a: `KeywordAbility.hasTag ks (.simple (.mechanic .forMirrodin))` agrees identically
with `KeywordAbility.hasForMirrodin ks`. -/
theorem hasTag_forMirrodin_eq_hasForMirrodin (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .forMirrodin)) =
      KeywordAbility.hasForMirrodin ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag KeywordAbility.hasForMirrodin
  rw [← Array.any_toList, List.any_eq_true, hasSimple_iff_mem]
  constructor
  · rintro ⟨k, hk, hm⟩
    rw [(matchesTag_eq_simple_forMirrodin_iff k).mp hm] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨Keyword.forMirrodin, Array.mem_toList_iff.mpr hmem,
      (matchesTag_eq_simple_forMirrodin_iff Keyword.forMirrodin).mpr rfl⟩

/-- CR 702.163a: `KeywordAbility.expand Keyword.forMirrodin` expands purely to the sole
`"When this Equipment enters, create a 2/2 red Rebel creature token, then attach this Equipment to it."`
triggered ability `forMirrodinTrigger`, with zero static, activated, special-action,
additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_forMirrodin :
    KeywordAbility.expand Keyword.forMirrodin =
      { triggeredAbilities := #[KeywordAbility.forMirrodinTrigger] } := rfl

/-- CR 702.163a: Component projection of `KeywordAbility.expand Keyword.forMirrodin`. -/
theorem expand_forMirrodin_components :
    (KeywordAbility.expand Keyword.forMirrodin).triggeredAbilities = #[KeywordAbility.forMirrodinTrigger] ∧
    (KeywordAbility.expand Keyword.forMirrodin).staticAbilities = #[] ∧
    (KeywordAbility.expand Keyword.forMirrodin).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.forMirrodin).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.forMirrodin).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.forMirrodin).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.forMirrodin).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.163a / CR 113.6 / CR 115.10a / CR 603.2c / CR 603.4 / CR 603.6a / CR 603.10 / CR 605.1b:
Exact structural fields of `KeywordAbility.forMirrodinTrigger` — `.when`, `TriggerPattern.thisEnters`
(`.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield`), non-look-back
(`usesLookBack = false`), non-attack (`isAttackTrigger = false`), `.perOccurrence` grouping, no
intervening-if, battlefield-only `activeZones`, `.unlimited` per-turn limit, not a mana ability,
not a mana-spent-cast scry trigger, untargeted (`TargetSpec.none`), and resolving `forMirrodinBody`. -/
theorem forMirrodinTrigger_fields :
    forMirrodinTrigger.word = .when ∧
    forMirrodinTrigger.pattern = TriggerPattern.thisEnters ∧
    forMirrodinTrigger.pattern = .zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield ∧
    forMirrodinTrigger.pattern.usesLookBack = false ∧
    forMirrodinTrigger.pattern.isAttackTrigger = false ∧
    forMirrodinTrigger.grouping = .perOccurrence ∧
    forMirrodinTrigger.interveningIf? = none ∧
    forMirrodinTrigger.activeZones = #[.battlefield] ∧
    forMirrodinTrigger.limit = .unlimited ∧
    forMirrodinTrigger.isManaAbility = false ∧
    forMirrodinTrigger.isManaSpentCastScry = false ∧
    forMirrodinTrigger.effect.targets = .none ∧
    forMirrodinTrigger.effect.body = forMirrodinBody := by
  have hlb : forMirrodinTrigger.pattern.usesLookBack = false := by
    simp [forMirrodinTrigger, TriggerPattern.thisEnters, TriggerPattern.permanentEnters,
      TriggerPattern.usesLookBack, ZoneEndpointSpec.isBattlefieldOnly,
      ZoneEndpointSpec.isGraveyardOnly, ZoneEndpointSpec.isPublicOnly,
      ZoneEndpointSpec.targetsHandOrLibrary, ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone]
  have hmana : forMirrodinTrigger.isManaAbility = false := by
    simp [forMirrodinTrigger, TriggerPattern.thisEnters, TriggerPattern.permanentEnters,
      TriggeredAbility.isManaAbility, TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, hlb, rfl, rfl, rfl, rfl, rfl, hmana, rfl, rfl, rfl⟩

/-- CR 612.2 / CR 613.1c / CR 702.163a: Layer-3 text-changing effects neither add nor remove
For Mirrodin! from any keyword array. -/
theorem hasForMirrodin_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasForMirrodin (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasForMirrodin ks :=
  hasSimple_applyTextChanges (.mechanic .forMirrodin) tcs ks

/-- CR 612.2 / CR 613.1c / CR 113.2c / CR 702.163a: Layer-3 text-changing effects preserve the
exact number of For Mirrodin! instances in any keyword array. -/
theorem forMirrodinCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.forMirrodinCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.forMirrodinCount ks :=
  countSimple_applyTextChanges (.mechanic .forMirrodin) tcs ks

/-! ### 2. CR 113.2c — Cumulativity & Multiplicity Preservation -/

/-- `KeywordAbility.forMirrodinCount ks` is definitionally
`KeywordAbility.countSimple ks (.mechanic .forMirrodin)`. -/
theorem forMirrodinCount_eq_countSimple (ks : Array KeywordAbility) :
    KeywordAbility.forMirrodinCount ks = KeywordAbility.countSimple ks (.mechanic .forMirrodin) := rfl

/-- `KeywordAbility.hasForMirrodin ks = true` if and only if `Keyword.forMirrodin ∈ ks`. -/
theorem hasForMirrodin_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasForMirrodin ks = true ↔ Keyword.forMirrodin ∈ ks :=
  hasSimple_iff_mem (.mechanic .forMirrodin) ks

/-- `0 < KeywordAbility.forMirrodinCount ks` if and only if
`KeywordAbility.hasForMirrodin ks = true`. -/
theorem forMirrodinCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.forMirrodinCount ks ↔ KeywordAbility.hasForMirrodin ks = true :=
  countSimple_pos_iff (.mechanic .forMirrodin) ks

/-- `KeywordAbility.forMirrodinCount ks = 0` if and only if
`KeywordAbility.hasForMirrodin ks = false`. -/
theorem forMirrodinCount_eq_zero_iff (ks : Array KeywordAbility) :
    KeywordAbility.forMirrodinCount ks = 0 ↔ KeywordAbility.hasForMirrodin ks = false := by
  constructor
  · intro h
    cases hhas : KeywordAbility.hasForMirrodin ks with
    | false => rfl
    | true =>
      have hpos := (forMirrodinCount_pos_iff ks).mpr hhas
      omega
  · exact countSimple_eq_zero_of_not_hasSimple (.mechanic .forMirrodin)

/-- CR 113.2c / CR 702.163a: Adding `Keyword.forMirrodin` always appends a new instance (never
deduplicating). -/
theorem add_forMirrodin (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.forMirrodin = ks.push Keyword.forMirrodin := rfl

/-- CR 113.2c / CR 702.163a: Adding `Keyword.forMirrodin` increments `forMirrodinCount` by
exactly `1`, even when `ks` already contains one or more For Mirrodin! instances. -/
theorem forMirrodinCount_add_forMirrodin (ks : Array KeywordAbility) :
    KeywordAbility.forMirrodinCount (KeywordAbility.add ks Keyword.forMirrodin) =
      KeywordAbility.forMirrodinCount ks + 1 := by
  rw [add_forMirrodin, forMirrodinCount_eq_countSimple, countSimple_push]
  rfl

/-- CR 113.2c / CR 702.163a: `KeywordAbility.add ks k` increases `forMirrodinCount` by `1` when
`k = Keyword.forMirrodin` and leaves `forMirrodinCount` unchanged for every other keyword `k`. -/
theorem forMirrodinCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.forMirrodinCount (KeywordAbility.add ks k) =
      KeywordAbility.forMirrodinCount ks + (if k == Keyword.forMirrodin then 1 else 0) := by
  by_cases hk : k = Keyword.forMirrodin
  · subst hk
    rw [forMirrodinCount_add_forMirrodin]
    rfl
  · have hbeq : (k == KeywordAbility.simple (.mechanic .forMirrodin)) = false :=
      Bool.eq_false_iff.mpr fun h => hk ((keyword_beq_simple_iff k (.mechanic .forMirrodin)).mp h)
    have hbeq' : (k == Keyword.forMirrodin) = false := hbeq
    rw [hbeq']
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold KeywordAbility.add
    split
    · rw [forMirrodinCount_eq_countSimple, countSimple_push, hbeq]
      rfl
    · rfl

/-- CR 113.2c / CR 702.163a: Merging two singleton For Mirrodin! arrays retains both instances
rather than deduplicating. -/
theorem merge_forMirrodin_pair :
    KeywordAbility.merge #[Keyword.forMirrodin] #[Keyword.forMirrodin] =
      #[Keyword.forMirrodin, Keyword.forMirrodin] := rfl

/-- CR 113.2c / CR 702.163a: `KeywordAbility.merge` sums `forMirrodinCount` additively across
both arrays. -/
theorem forMirrodinCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.forMirrodinCount (KeywordAbility.merge a b) =
      KeywordAbility.forMirrodinCount a + KeywordAbility.forMirrodinCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.forMirrodinCount (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.forMirrodinCount acc +
          xs.foldl (fun n k => if k == Keyword.forMirrodin then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), forMirrodinCount_add]
      rw [foldl_forMirrodinCount_add_init rest (if k == Keyword.forMirrodin then 1 else 0)]
      cases (k == Keyword.forMirrodin) <;> simp <;> omega
  have h0 := h b.toList a
  rw [h0]
  unfold KeywordAbility.forMirrodinCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.163a: `KeywordAbility.merge a b` has For Mirrodin! if and only if `a` or `b` has
For Mirrodin!. -/
theorem merge_hasForMirrodin_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasForMirrodin (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasForMirrodin a = true ∨ KeywordAbility.hasForMirrodin b = true :=
  merge_hasSimple_iff (.mechanic .forMirrodin) a b

/-- CR 113.2c / CR 702.163a: `KeywordAbility.mergeAll` sums `forMirrodinCount` additively across
all arrays. -/
theorem forMirrodinCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.forMirrodinCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.forMirrodinCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have h : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.forMirrodinCount (xss.foldl KeywordAbility.merge acc) =
        xss.foldl (fun n ks => n + KeywordAbility.forMirrodinCount ks)
          (KeywordAbility.forMirrodinCount acc) := by
    intro xss
    induction xss with
    | nil => intro acc; rfl
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.merge acc ks), forMirrodinCount_merge]
  exact h kss.toList #[]

/-- CR 702.163a: `KeywordAbility.mergeAll kss` has For Mirrodin! if and only if at least one member
array has For Mirrodin!. -/
theorem mergeAll_hasForMirrodin_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasForMirrodin (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasForMirrodin ks = true :=
  mergeAll_hasSimple_iff (.mechanic .forMirrodin) kss

/-- CR 113.2c / CR 702.163a: `Array.replicate k Keyword.forMirrodin` has exact
`forMirrodinCount = k`. -/
theorem forMirrodinCount_replicate (k : Nat) :
    KeywordAbility.forMirrodinCount (Array.replicate k Keyword.forMirrodin) = k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hrep : Array.replicate (n + 1) Keyword.forMirrodin =
        (Array.replicate n Keyword.forMirrodin).push Keyword.forMirrodin := by
      apply Array.ext'
      simp [List.replicate_succ']
    rw [hrep, forMirrodinCount_eq_countSimple, countSimple_push]
    change KeywordAbility.forMirrodinCount (Array.replicate n Keyword.forMirrodin) + 1 = n + 1
    rw [ih]

/-- CR 113.2c / CR 702.163a: `KeywordAbility.expandAll` on `k` For Mirrodin! instances produces
exactly `k` independent copies of `forMirrodinTrigger` and zero non-trigger components. -/
theorem expandAll_forMirrodin_replicate (k : Nat) :
    KeywordAbility.expandAll (Array.replicate k Keyword.forMirrodin) =
      { triggeredAbilities := Array.replicate k KeywordAbility.forMirrodinTrigger } := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_replicate, List.map_replicate]
  suffices ∀ (n : Nat) (acc : ExpandedKeyword),
      (List.replicate n (KeywordAbility.expand Keyword.forMirrodin)).foldl ExpandedKeyword.merge acc =
        { acc with triggeredAbilities :=
            acc.triggeredAbilities ++ Array.replicate n KeywordAbility.forMirrodinTrigger } by
    have h := this k ExpandedKeyword.empty
    simpa [ExpandedKeyword.empty] using h
  intro n
  induction n with
  | zero =>
    intro acc
    simp
  | succ m ih =>
    intro acc
    simp only [List.replicate_succ, List.foldl_cons]
    rw [ih]
    have hstep :
        ExpandedKeyword.merge acc (KeywordAbility.expand Keyword.forMirrodin) =
          { acc with triggeredAbilities := acc.triggeredAbilities ++ #[KeywordAbility.forMirrodinTrigger] } := by
      simp [ExpandedKeyword.merge, expand_forMirrodin]
    rw [hstep]
    congr 1
    apply Array.ext'
    simp [List.replicate_succ]

end KeywordAbility

namespace EventObject

/-- CR 113.7a / CR 702.163a: `EventObject.hasSimpleKeyword (.mechanic .forMirrodin)` agrees with
`KeywordAbility.hasForMirrodin eo.keywords`. -/
theorem hasSimpleKeyword_forMirrodin_eq_hasForMirrodin (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .forMirrodin) = KeywordAbility.hasForMirrodin eo.keywords := rfl

/-- CR 113.7a / CR 702.163a: `EventObject.hasSimpleKeyword (.mechanic .forMirrodin)` holds if and
only if `Keyword.forMirrodin ∈ eo.keywords`. -/
theorem hasSimpleKeyword_forMirrodin_iff (eo : EventObject) :
    eo.hasSimpleKeyword (.mechanic .forMirrodin) = true ↔ Keyword.forMirrodin ∈ eo.keywords :=
  KeywordAbility.hasForMirrodin_iff_mem eo.keywords

end EventObject

namespace Game

/-- CR 113.7a / CR 702.163a: `staticLkiHasKeyword` for the For Mirrodin! keyword tag checks
`KeywordAbility.hasForMirrodin target.printed.keywords`. -/
theorem staticLkiHasKeyword_forMirrodin (target : GameObject) :
    staticLkiHasKeyword target (.simple (.mechanic .forMirrodin)) =
      KeywordAbility.hasForMirrodin target.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_forMirrodin_eq_hasForMirrodin]
  cases KeywordAbility.hasForMirrodin target.printed.keywords <;> rfl

end Game

namespace EvalExpr

/-- CR 113.7a / CR 702.163a: `viewHasKeywordWith` on an LKI `EventObject` checks
`KeywordAbility.hasForMirrodin eo.keywords`. -/
theorem viewHasKeywordWith_lki_forMirrodin (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.simple (.mechanic .forMirrodin)) =
      KeywordAbility.hasForMirrodin eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_forMirrodin_eq_hasForMirrodin]
  cases KeywordAbility.hasForMirrodin eo.keywords <;> rfl

/-- CR 113.7a / CR 702.163a: `viewHasKeywordWith` on a live LKI-snapshot `GameObject` checks
`KeywordAbility.hasForMirrodin o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_forMirrodin (ops : CharacteristicOps) (st : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.simple (.mechanic .forMirrodin)) =
      KeywordAbility.hasForMirrodin o.printed.keywords := by
  unfold viewHasKeywordWith
  simp only [hlki, ↓reduceIte]
  exact Game.staticLkiHasKeyword_forMirrodin o

end EvalExpr

/-! ### 3. CR 122.1b — Absence of For Mirrodin! Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants For Mirrodin! (For Mirrodin! is not in the CR 122.1b list
of keyword counters). -/
theorem grantedKeyword?_ne_forMirrodin (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.forMirrodin :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.forMirrodin rfl

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters on an object never grant For Mirrodin!. -/
theorem keywordCounterAbilities_hasForMirrodin_false (o : GameObject) :
    KeywordAbility.hasForMirrodin (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .forMirrodin)
    CounterKind.grantedKeyword?_ne_forMirrodin o

/-- CR 122.1b: Keyword counters contribute `0` For Mirrodin! instances. -/
theorem keywordCounterAbilities_forMirrodinCount_zero (o : GameObject) :
    KeywordAbility.forMirrodinCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .forMirrodin)
    CounterKind.grantedKeyword?_ne_forMirrodin o

/-! ### 4. CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 612.2 / 613.1a,c,f / 702.163a / 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot -/

/-- CR 113.6 / CR 702.163a: For Mirrodin! functions exclusively on the battlefield
(`zk == .battlefield`). -/
theorem keywordFunctionsInZone_forMirrodin (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.forMirrodin = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.163a: `expandedKeywordTriggers` expands a single `For Mirrodin!` instance into its
`KeywordAbility.expand` enters-the-battlefield triggered ability. -/
theorem expandedKeywordTriggers_forMirrodin_singleton :
    expandedKeywordTriggers #[Keyword.forMirrodin] =
      (KeywordAbility.expand Keyword.forMirrodin).triggeredAbilities := rfl

/-- CR 113.2c / CR 702.163a: `expandedKeywordTriggers` preserves multiplicity for multiple
`For Mirrodin!` instances so each triggers separately. -/
theorem expandedKeywordTriggers_forMirrodin_pair :
    expandedKeywordTriggers #[Keyword.forMirrodin, Keyword.forMirrodin] =
      (KeywordAbility.expand Keyword.forMirrodin).triggeredAbilities ++
        (KeywordAbility.expand Keyword.forMirrodin).triggeredAbilities := rfl

/-- CR 113.2c / CR 702.163a: Pushing `Keyword.forMirrodin` onto `ks` appends `forMirrodinTrigger`
onto `expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_forMirrodin (ks : Array KeywordAbility) :
    expandedKeywordTriggers (ks.push Keyword.forMirrodin) =
      (expandedKeywordTriggers ks).push KeywordAbility.forMirrodinTrigger := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_shared,
    expandedKeywordTriggers_forMirrodin_singleton, KeywordAbility.expand_forMirrodin]
  rfl

/-- CR 113.2c / CR 702.163a: `expandedKeywordTriggers` on `k` instances of `Keyword.forMirrodin`
produces exactly `k` copies of `forMirrodinTrigger`. -/
theorem expandedKeywordTriggers_forMirrodin_replicate (k : Nat) :
    expandedKeywordTriggers (Array.replicate k Keyword.forMirrodin) =
      Array.replicate k KeywordAbility.forMirrodinTrigger := by
  induction k with
  | zero => exact expandedKeywordTriggers_empty
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_forMirrodin, ih, Array.replicate_succ]

/-- Fast classifier for `.when` ETB triggers whose body is `.bind ⟨0⟩ (.create ..) (.permanent (.attach ..))`
(only `Job select`, `For Mirrodin!`, and `Living weapon` expand to this shape). -/
private def isWhenBindCreateAttachTriggerFm (tr : TriggeredAbility) : Bool :=
  match tr.word, tr.pattern, tr.effect.body with
  | .when, .zoneChange .., .bind ⟨0⟩ (.create ..) (.permanent (.attach ..)) => true
  | _, _, _ => false

private theorem isForMirrodinTrigger_imp_whenBindCreateAttach (tr : TriggeredAbility)
    (h : KeywordAbility.isForMirrodinTrigger tr = true) :
    isWhenBindCreateAttachTriggerFm tr = true := by
  unfold KeywordAbility.isForMirrodinTrigger at h
  cases hw : tr.word with
  | when =>
    cases hp : tr.pattern with
    | zoneChange subj fromZ toZ v a c =>
      cases hb : tr.effect.body with
      | bind vid step body =>
        cases vid with
        | mk idx =>
          cases idx with
          | zero =>
            cases step with
            | create op =>
              cases body with
              | permanent pop =>
                cases pop with
                | attach _ _ _ => simp [isWhenBindCreateAttachTriggerFm, hw, hp, hb]
                | _ => simp [hw, hp, hb] at h
              | _ => simp [hw, hp, hb] at h
            | _ => simp [hw, hp, hb] at h
          | succ _ => simp [hw, hp, hb] at h
      | _ => simp [hw, hp, hb] at h
    | _ => simp [hw, hp] at h
  | _ => simp [hw] at h

private theorem array_filter_eq_empty_of_all_not_fm {α : Type} (xs : Array α) (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = true)
    (hall : xs.toList.all (fun x => !q x) = true) :
    xs.filter p = #[] := by
  apply Array.ext'
  rw [Array.toList_filter]
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  have hnq : (!q x) = true := (List.all_eq_true.mp hall) x hx
  cases hp : p x with
  | false => simp
  | true =>
    have hq := hpq x hp
    rw [hq] at hnq
    exact Bool.noConfusion hnq

private theorem expandKwTrigStep_filter_nonForMirrodin_empty (k : KeywordAbility)
    (hnon : k ≠ Keyword.forMirrodin) :
    (expandKwTrigStep #[] k).filter KeywordAbility.isForMirrodinTrigger = #[] := by
  rcases expandKwTrigStep_eq_or #[] k with h0 | h1
  · rw [h0]; rfl
  · rw [h1, Array.empty_append]
    cases k with
    | simple sk =>
      cases sk with
      | mechanic mk =>
        cases mk with
        | forMirrodin => exact absurd rfl hnon
        | jobSelect =>
          -- `jobSelectHero` is colorless (`red := false`) vs. red (`red := true`), so `rfl` closes it.
          rfl
        | _ =>
          exact array_filter_eq_empty_of_all_not_fm _ KeywordAbility.isForMirrodinTrigger
            isWhenBindCreateAttachTriggerFm isForMirrodinTrigger_imp_whenBindCreateAttach rfl
      | playtest pk =>
        cases pk <;>
          exact array_filter_eq_empty_of_all_not_fm _ KeywordAbility.isForMirrodinTrigger
            isWhenBindCreateAttachTriggerFm isForMirrodinTrigger_imp_whenBindCreateAttach rfl
      | _ =>
        exact array_filter_eq_empty_of_all_not_fm _ KeywordAbility.isForMirrodinTrigger
          isWhenBindCreateAttachTriggerFm isForMirrodinTrigger_imp_whenBindCreateAttach rfl
    | livingWeapon =>
      -- `phyrexianGerm` has two subtypes `[.phyrexian, .germ]` and black color, so `rfl` closes it.
      rfl
    | playtest pk =>
      cases pk <;>
        exact array_filter_eq_empty_of_all_not_fm _ KeywordAbility.isForMirrodinTrigger
          isWhenBindCreateAttachTriggerFm isForMirrodinTrigger_imp_whenBindCreateAttach rfl
    | counted ck _ =>
      cases ck <;>
        exact array_filter_eq_empty_of_all_not_fm _ KeywordAbility.isForMirrodinTrigger
          isWhenBindCreateAttachTriggerFm isForMirrodinTrigger_imp_whenBindCreateAttach rfl
    | gift kind =>
      cases kind <;>
        exact array_filter_eq_empty_of_all_not_fm _ KeywordAbility.isForMirrodinTrigger
          isWhenBindCreateAttachTriggerFm isForMirrodinTrigger_imp_whenBindCreateAttach rfl
    | mayhem cost =>
      have hno : expandKwTrigStep #[] (.mayhem cost) = #[] := rfl
      rw [hno, Array.empty_append] at h1
      rw [← h1]; rfl
    | _ =>
      exact array_filter_eq_empty_of_all_not_fm _ KeywordAbility.isForMirrodinTrigger
        isWhenBindCreateAttachTriggerFm isForMirrodinTrigger_imp_whenBindCreateAttach rfl

/-- CR 113.2c / CR 702.163a: Across ANY keyword array `ks` (containing For Mirrodin! alongside
arbitrary other keywords, including `Job select` and `Living weapon`), filtering
`expandedKeywordTriggers ks` by `isForMirrodinTrigger` yields exactly
`Array.replicate (KeywordAbility.forMirrodinCount ks) KeywordAbility.forMirrodinTrigger` — proving
an exact multiplicity-preserving bijection with zero spurious For Mirrodin! triggers from other
keywords. -/
theorem expandedKeywordTriggers_filter_isForMirrodinTrigger (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filter KeywordAbility.isForMirrodinTrigger =
      Array.replicate (KeywordAbility.forMirrodinCount ks) KeywordAbility.forMirrodinTrigger :=
  expandedKeywordTriggers_filter_of_singleton (.mechanic .forMirrodin)
    KeywordAbility.forMirrodinTrigger KeywordAbility.isForMirrodinTrigger rfl
    KeywordAbility.isForMirrodinTrigger_forMirrodinTrigger
    expandKwTrigStep_filter_nonForMirrodin_empty ks

/-- CR 702.163a: If `Keyword.forMirrodin ∈ ks`, then
`KeywordAbility.forMirrodinTrigger ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_forMirrodin_of_mem {ks : Array KeywordAbility}
    (hmem : Keyword.forMirrodin ∈ ks) :
    KeywordAbility.forMirrodinTrigger ∈ expandedKeywordTriggers ks := by
  have hpos : 0 < KeywordAbility.forMirrodinCount ks :=
    (KeywordAbility.forMirrodinCount_pos_iff ks).mpr ((KeywordAbility.hasForMirrodin_iff_mem ks).mpr hmem)
  have hmemRep : KeywordAbility.forMirrodinTrigger ∈
      Array.replicate (KeywordAbility.forMirrodinCount ks) KeywordAbility.forMirrodinTrigger := by
    rw [← Array.mem_toList_iff, Array.toList_replicate, List.mem_replicate]
    exact ⟨Nat.ne_of_gt hpos, rfl⟩
  rw [← expandedKeywordTriggers_filter_isForMirrodinTrigger] at hmemRep
  exact (Array.mem_filter.mp hmemRep).1

/-- CR 613.1f / CR 702.163a: Resolving dynamic protection placeholders neither adds nor removes
For Mirrodin!. -/
theorem resolveProtectionKeywords_hasForMirrodin (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.hasForMirrodin (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.hasForMirrodin ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .forMirrodin) src ks isLki

/-- CR 113.2c / CR 613.1f / CR 702.163a: Resolving dynamic protection placeholders preserves exact
`forMirrodinCount`. -/
theorem resolveProtectionKeywords_forMirrodinCount (src : GameObject) (ks : Array KeywordAbility)
    (isLki : Bool) :
    KeywordAbility.forMirrodinCount (resolveProtectionKeywords src ks isLki) =
      KeywordAbility.forMirrodinCount ks :=
  resolveProtectionKeywords_countSimple (.mechanic .forMirrodin) src ks isLki

/-- CR 113.7a / CR 702.163a: `baseKeywordsWithCounters` on an LKI snapshot preserves its recorded
For Mirrodin! presence. -/
theorem baseKeywordsWithCounters_lki_hasForMirrodin (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasForMirrodin (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasForMirrodin o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .forMirrodin) g o hlki

/-- CR 113.2c / CR 113.7a / CR 702.163a: `baseKeywordsWithCounters` on an LKI snapshot preserves
its exact `forMirrodinCount`. -/
theorem baseKeywordsWithCounters_lki_forMirrodinCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.forMirrodinCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.forMirrodinCount o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_forMirrodinCount o o.printed.keywords false

/-- CR 708.2a / CR 122.1b / CR 702.163a: A face-down masked non-LKI permanent has no base
For Mirrodin! (printed For Mirrodin! is hidden face down, and no keyword counter grants
For Mirrodin!). -/
theorem baseKeywordsWithCounters_faceDown_hasForMirrodin_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasForMirrodin (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .forMirrodin)
    CounterKind.grantedKeyword?_ne_forMirrodin g o hlki hfd

/-- CR 708.2a / CR 122.1b / CR 113.2c / CR 702.163a: A face-down masked non-LKI permanent has base
`forMirrodinCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_forMirrodinCount_zero (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.forMirrodinCount (g.baseKeywordsWithCounters o) = 0 :=
  (KeywordAbility.forMirrodinCount_eq_zero_iff _).mpr
    (baseKeywordsWithCounters_faceDown_hasForMirrodin_false g o hlki hfd)

/-- CR 613.1a,c / CR 122.1b / CR 702.163a: On a face-up non-LKI object, `baseKeywordsWithCounters`
has For Mirrodin! if and only if its Layer-1 `baseCard` has For Mirrodin! (unaffected by Layer-3
text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasForMirrodin (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasForMirrodin (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasForMirrodin (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .forMirrodin)
    CounterKind.grantedKeyword?_ne_forMirrodin g o hlki hfd

/-- CR 613.1a,c / CR 122.1b / CR 113.2c / CR 702.163a: On a face-up non-LKI object,
`baseKeywordsWithCounters` has the exact `forMirrodinCount` of its Layer-1 `baseCard`. -/
theorem baseKeywordsWithCounters_faceUp_forMirrodinCount (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.forMirrodinCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.forMirrodinCount (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.forMirrodinCount_merge, resolveProtectionKeywords_forMirrodinCount,
    keywordCounterAbilities_forMirrodinCount_zero, Nat.add_zero]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.forMirrodinCount_applyTextChanges]

/-- CR 113.7a / CR 702.163a: `Game.hasForMirrodin` on an LKI snapshot reads `o.printed.keywords`. -/
theorem hasForMirrodin_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasForMirrodin o = KeywordAbility.hasForMirrodin o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .forMirrodin) g o hlki

/-- CR 113.7a / CR 702.163a: `Game.hasForMirrodin` on `lkiEventObjectAsGameObject eo` recovers
`KeywordAbility.hasForMirrodin eo.keywords`. -/
theorem hasForMirrodin_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasForMirrodin (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.hasForMirrodin eo.keywords := by
  rw [hasForMirrodin_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasForMirrodin (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasForMirrodin kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasForMirrodin
      rw [KeywordAbility.hasSimple_push]
      change (KeywordAbility.hasSimple kws (.mechanic .forMirrodin) || false) =
        KeywordAbility.hasSimple kws (.mechanic .forMirrodin)
      exact Bool.or_false _
  have hch : KeywordAbility.hasForMirrodin
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords) =
      KeywordAbility.hasForMirrodin eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasForMirrodin_iff]
      have hnc : KeywordAbility.hasForMirrodin #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasForMirrodin
        rw [KeywordAbility.hasSimple_eq_any_list]
        rfl
      simp [hnc]
  change KeywordAbility.hasForMirrodin (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasForMirrodin eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 708.2a / CR 305.7 / CR 702.163a: `mkLayer6InitState` masks all base For Mirrodin! when face
down or stripped by a Layer-4 basic-land-type change. -/
theorem mkLayer6InitState_masked_hasForMirrodin (mode : Layer6Mode) (trackKw : Bool) (o : GameObject)
    (bc : CardDef) (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasForMirrodin
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .forMirrodin) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 708.2a / CR 305.7 / CR 113.2c / CR 702.163a: `mkLayer6InitState` yields
`forMirrodinCount = 0` when face down or stripped by CR 305.7. -/
theorem mkLayer6InitState_masked_forMirrodinCount (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.forMirrodinCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 :=
  (KeywordAbility.forMirrodinCount_eq_zero_iff _).mpr
    (mkLayer6InitState_masked_hasForMirrodin mode trackKw o bc oTcs intrinsicLandMana
      mappedOwnStatics initBaseTs)

/-- CR 612.2 / CR 613.1a,c,f / CR 702.163a: `mkLayer6InitState` on a face-up unstripped object
preserves base For Mirrodin! presence under arbitrary Layer-3 text changes `oTcs` whenever keywords
are tracked. -/
theorem mkLayer6InitState_faceUp_hasForMirrodin (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.hasForMirrodin
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasForMirrodin bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .forMirrodin) mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 612.2 / CR 613.1a,c,f / CR 113.2c / CR 702.163a: `mkLayer6InitState` on a face-up unstripped
object preserves the exact printed `forMirrodinCount` (including multiple printed For Mirrodin!
instances, under arbitrary Layer-3 text changes `oTcs`) whenever keywords are tracked. -/
theorem mkLayer6InitState_faceUp_forMirrodinCount (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false)) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (initBaseTs : Nat × Nat) :
    KeywordAbility.forMirrodinCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.forMirrodinCount bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (mode == .statics && !trackKw) = false := by
    cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [resolveProtectionKeywords_forMirrodinCount]
  split
  · rfl
  · exact KeywordAbility.forMirrodinCount_applyTextChanges oTcs bc.keywords

/-- CR 613.1f / CR 702.163a: `"loses all abilities"` (`AbilityRemoval.all`) removes all
For Mirrodin!. -/
theorem applyLayer6Removal_all_hasForMirrodin (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasForMirrodin (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .forMirrodin) trackKw isOnBf st

/-- CR 613.1f / CR 113.2c / CR 702.163a: `"loses all abilities"` reduces `forMirrodinCount` to `0`. -/
theorem applyLayer6Removal_all_forMirrodinCount (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.forMirrodinCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 :=
  (KeywordAbility.forMirrodinCount_eq_zero_iff _).mpr
    (applyLayer6Removal_all_hasForMirrodin trackKw isOnBf st)

/-- CR 613.1f / CR 702.163a: `"loses indestructible"` leaves For Mirrodin! presence untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasForMirrodin (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasForMirrodin (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasForMirrodin st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .forMirrodin) (by decide) trackKw isOnBf st

/-- CR 613.1f / CR 113.2c / CR 702.163a: `"loses indestructible"` preserves exact
`forMirrodinCount`. -/
theorem applyLayer6Removal_loseIndestructible_forMirrodinCount (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.forMirrodinCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.forMirrodinCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_forMirrodinCount_eq]
    rfl
  · rfl

/-- CR 613.1f / CR 702.163a: `"loses [keywords]"` removes For Mirrodin! whenever
`Keyword.forMirrodin ∈ ks`. -/
theorem applyLayer6Removal_loseForMirrodin_hasForMirrodin (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.forMirrodin ∈ ks) :
    KeywordAbility.hasForMirrodin (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .forMirrodin) isOnBf ks st hmem

/-- CR 613.1f / CR 113.2c / CR 702.163a: `"loses [keywords]"` zeroes `forMirrodinCount` (removing
every For Mirrodin! instance) whenever `Keyword.forMirrodin ∈ ks`. -/
theorem applyLayer6Removal_loseForMirrodin_forMirrodinCount (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.forMirrodin ∈ ks) :
    KeywordAbility.forMirrodinCount (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = 0 :=
  (KeywordAbility.forMirrodinCount_eq_zero_iff _).mpr
    (applyLayer6Removal_loseForMirrodin_hasForMirrodin isOnBf ks st hmem)

/-- CR 613.1f / CR 702.163a: `"loses [keywords]"` leaves For Mirrodin! presence untouched whenever
`Keyword.forMirrodin ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_forMirrodin (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.forMirrodin ∉ ks) :
    KeywordAbility.hasForMirrodin (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasForMirrodin st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple (.mechanic .forMirrodin) trackKw isOnBf ks st hnot

/-- CR 613.1f / CR 113.2c / CR 702.163a: `"loses [keywords]"` preserves exact `forMirrodinCount`
whenever `Keyword.forMirrodin ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_forMirrodinCount (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.forMirrodin ∉ ks) :
    KeywordAbility.forMirrodinCount (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.forMirrodinCount st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [array_filter_forMirrodinCount_eq]
    split
    · rfl
    · next hfalse =>
      exfalso
      simp only [Bool.not_eq_true', ← Array.any_toList] at hfalse
      have hex : ∃ r ∈ ks.toList,
          (match r, Keyword.forMirrodin with
           | .hexproof none, .hexproof _ => true
           | .protection .any, .protection _ => true
           | .landwalk p1, .landwalk p2 => p1 == .all #[] || p1 == p2
           | .ward c1, .ward c2 => c1.items.isEmpty || c1 == c2
           | .disguise c1, .disguise c2 => c1.items.isEmpty || c1 == c2
           | .outlast c1, .outlast c2 => c1.items.isEmpty || c1 == c2
           | .blitz c1, .blitz c2 => c1.items.isEmpty || c1 == c2
           | .reinforce n1? c1, .reinforce n2? c2 =>
             (n1?.isNone && c1.items.isEmpty) || (n1? == n2? && (c1.items.isEmpty || c1 == c2))
           | .transfigure c1, .transfigure c2 => c1.items.isEmpty || c1 == c2
           | .transmute c1, .transmute c2 => c1.items.isEmpty || c1 == c2
           | .scavenge c1, .scavenge c2 => c1.items.isEmpty || c1 == c2
           | .entwine c1, .entwine c2 => c1.items.isEmpty || c1 == c2
           | .escalate c1, .escalate c2 => c1.items.isEmpty || c1 == c2
           | .buyback c1, .buyback c2 => c1.items.isEmpty || c1 == c2
           | .recover c1, .recover c2 => c1.items.isEmpty || c1 == c2
           | .fortify c1, .fortify c2 => c1.items.isEmpty || c1 == c2
           | .auraSwap c1, .auraSwap c2 => c1.items.isEmpty || c1 == c2
           | .freerunning c1, .freerunning c2 => c1.items.isEmpty || c1 == c2
           | .surge c1, .surge c2 => c1.items.isEmpty || c1 == c2
           | .offspring c1, .offspring c2 => c1.items.isEmpty || c1 == c2
           | .prowl c1, .prowl c2 => c1.items.isEmpty || c1 == c2
           | .emerge c1 q1?, .emerge c2 q2? =>
             (c1.items.isEmpty && q1?.isNone) || (q1? == q2? && (c1.items.isEmpty || c1 == c2))
           | a, b => a == b) = true := by
        cases h : ks.toList.any _ with
        | false => exact absurd h hfalse
        | true => exact List.any_eq_true.mp h
      rcases hex with ⟨r, hr, hmatch⟩
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk' =>
        have hsk : sk' = .mechanic .forMirrodin :=
          (simpleKeyword_beq_iff sk' (.mechanic .forMirrodin)).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? => cases q? <;> exact Bool.noConfusion hmatch
      | protection pq => cases pq <;> exact Bool.noConfusion hmatch
      | ward _ | disguise _ | outlast _ | blitz _ | reinforce _ _ | transfigure _ | transmute _ | scavenge _
      | entwine _ | escalate _ | buyback _ | freerunning _ | surge _ | offspring _ | prowl _ | emerge _ _ =>
        exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / CR 113.2c / CR 702.163a: Layer-6 ability removals never increase
`forMirrodinCount`. -/
theorem applyLayer6Removal_forMirrodinCount_le (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    (st : Layer6State) :
    KeywordAbility.forMirrodinCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.forMirrodinCount st.kw :=
  applyLayer6Removal_countSimple_le (.mechanic .forMirrodin) trackKw isOnBf rem st

/-- CR 613.1f / CR 702.163a: Any Layer-6 entry whose `addKw` contains For Mirrodin! grants
For Mirrodin! to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes
with `trackKw = true`). -/
theorem applyLayer6Entry_hasForMirrodin_of_addForMirrodin (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasForMirrodin e.addKw = true) :
    KeywordAbility.hasForMirrodin (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .forMirrodin) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / CR 113.2c / CR 702.163a: Applying a non-removing Layer-6 entry (`e.rem = .none`)
with `trackKw = true` adds `e.addKw`'s `forMirrodinCount` cumulatively onto `cur.kw`. -/
theorem applyLayer6Entry_forMirrodinCount_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    KeywordAbility.forMirrodinCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.forMirrodinCount cur.kw + KeywordAbility.forMirrodinCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact KeywordAbility.forMirrodinCount_merge cur.kw e.addKw

/-- CR 101.2 / CR 613.1f / CR 113.2c / CR 702.163a: `finalizeLayer6State` (including CR 101.2
`cantHaveKeywords` filtering on the battlefield) never increases `forMirrodinCount`. -/
theorem finalizeLayer6State_forMirrodinCount_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    KeywordAbility.forMirrodinCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.forMirrodinCount st.kw :=
  finalizeLayer6State_countSimple_le (.mechanic .forMirrodin) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 101.2 / CR 612.2 / CR 613.1f / CR 702.163a: In `.full` mode, whenever
`Keyword.forMirrodin ∈ fin.kw` (having survived Layer-6 removals and CR 101.2 `cantHaveKeywords`
filtering), `finalizeLayer6State` includes the unmodified `KeywordAbility.forMirrodinTrigger`
(creating a 2/2 red Rebel creature token regardless of Layer-3 text changes `oTcs`) in
`fin.triggers`. -/
theorem finalizeLayer6State_full_forMirrodin_triggers (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    Keyword.forMirrodin ∈ fin.kw → KeywordAbility.forMirrodinTrigger ∈ fin.triggers := by
  intro fin hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.forMirrodinTrigger ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_forMirrodin_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hkw))))

/-- CR 113.2c / CR 612.2 / CR 613.1f / CR 702.163a: In `.full` mode, the number of
`forMirrodinTrigger` entries in the finalized `triggers` array is always at least
`KeywordAbility.forMirrodinCount fin.kw` (one separate `forMirrodinTrigger` per finalized
For Mirrodin! instance, unaffected by Layer-3 text changes `oTcs`). -/
theorem finalizeLayer6State_full_forMirrodinTriggers_ge (g : Game) (o : GameObject) (bc : CardDef)
    (oTcs : Array TextChange) (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.forMirrodinCount fin.kw ≤
      (fin.triggers.filter KeywordAbility.isForMirrodinTrigger).size := by
  intro fin
  change KeywordAbility.forMirrodinCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filter
      KeywordAbility.isForMirrodinTrigger).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filter KeywordAbility.isForMirrodinTrigger).size =
        (u.filter KeywordAbility.isForMirrodinTrigger).size +
          (v.filter KeywordAbility.isForMirrodinTrigger).size := fun u v => by
    have h : (u ++ v).filter KeywordAbility.isForMirrodinTrigger =
        u.filter KeywordAbility.isForMirrodinTrigger ++
          v.filter KeywordAbility.isForMirrodinTrigger := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfApp]
  rw [expandedKeywordTriggers_filter_isForMirrodinTrigger, Array.size_replicate]
  omega

/-- CR 613.1f / CR 702.163a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasForMirrodin`. -/
theorem evalLayer6Fast_hasForMirrodin_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasForMirrodin (g.evalLayer6Fast o).kw =
      KeywordAbility.hasForMirrodin (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasForMirrodin (g.evalLayer6Fast_kw o)

/-- CR 113.2c / CR 613.1f / CR 702.163a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.forMirrodinCount` over `.kw`. -/
theorem evalLayer6Fast_forMirrodinCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.forMirrodinCount (g.evalLayer6Fast o).kw =
      KeywordAbility.forMirrodinCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.forMirrodinCount (g.evalLayer6Fast_kw o)

/-- CR 113.2c / CR 613.1f / CR 702.163a: `Game.triggeredAbilities g o` agrees with full Layer-6
evaluation `(g.evalLayer6 o).triggers` (preserving all expanded For Mirrodin! triggers). -/
theorem triggeredAbilities_eq_evalLayer6_forMirrodin (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / CR 613.1f / CR 702.163a: `Game.snapshot g o` records the exact Layer-6
For Mirrodin! presence of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasForMirrodin_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasForMirrodin (g.snapshot o).keywords =
      KeywordAbility.hasForMirrodin (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / CR 613.1f / CR 702.163a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on For Mirrodin! presence. -/
theorem snapshot_hasForMirrodin_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasForMirrodin (g.snapshot o).keywords =
      KeywordAbility.hasForMirrodin (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasForMirrodin_eq_evalLayer6 g o

/-- CR 113.2c / CR 113.7a / CR 613.1f / CR 702.163a: `Game.snapshot g o` agrees with full Layer-6
evaluation `g.evalLayer6 o` on keyword-array `forMirrodinCount`. -/
theorem snapshot_forMirrodinCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.forMirrodinCount (g.snapshot o).keywords =
      KeywordAbility.forMirrodinCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_forMirrodinCount_eq_evalLayer6 g o

/-- CR 113.2c / CR 113.7a / CR 613.1f / CR 702.163a: `Game.snapshot g o` records the exact Layer-6
triggered abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_forMirrodin (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / CR 702.163a: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` preserves its Layer-6 For Mirrodin! presence. -/
theorem hasForMirrodin_lkiEventObjectAsGameObject_snapshot (g g' : Game) (o : GameObject) :
    g'.hasForMirrodin (lkiEventObjectAsGameObject (g.snapshot o)) =
      KeywordAbility.hasForMirrodin (g.evalLayer6 o).kw := by
  rw [hasForMirrodin_lkiEventObjectAsGameObject, snapshot_hasForMirrodin_eq_evalLayer6]

end Game
end Mtg.Engine
