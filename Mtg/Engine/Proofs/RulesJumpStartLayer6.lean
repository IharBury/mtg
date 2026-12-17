import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.133 Jump-Start AST, Parsing & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesJumpStartLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the
`Mtg.Engine.GameCore`-tier subrules of **CR 702.133 (Jump-start)**
(`Game/Layers/Snapshot.lean` + `Proofs/RulesSimpleKeywordLayer6.lean`,
completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.133a** (AST, canonical Oracle name `"jump-start"`, `MechanicKeyword.ofName?` /
  `SimpleKeyword.ofName?` / `KeywordAbility.ofSimpleName?`, `KeywordTag` matching and
  `hasTag` equivalence, `CastContextPred.jumpStartPaid` `objRef` / `mapObjRef`,
  `KeywordAbility.expand Keyword.jumpStart` expanding to the two CR 702.133a static
  abilities—graveyard cast permission for instant/sorcery resulting spells with a
  mandatory card-discard additional cost and stack-leave exile replacement—with zero
  triggered/activated/special/alternative/additional/spell components, Layer-3
  text-change invariance of `Keyword.jumpStart` and keyword arrays, and LKI
  `EventObject` / `staticLkiHasKeyword` / `viewHasKeywordWith` consistency)
- **CR 702.133a / 601.2b,f–h / 613.1f** (single-instance deduplication on the same card:
  `isCumulative = false`, `KeywordAbility.add` / `merge` / `mergeAll` deduplication,
  `countSimple ... (.mechanic .jumpStart) ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_jumpStart_count_le_one` / `currentKeywords_jumpStart_count`)
- **CR 122.1b** (absence of jump-start keyword counters:
  `CounterKind.grantedKeyword?_ne_jumpStart`,
  `keywordCounterAbilities_hasJumpStart_false`, and
  `keywordCounterAbilities_jumpStart_count_zero`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.133a / 702.178b / 708.2a**
  (graveyard-and-stack zone scope `keywordFunctionsInZone`—with `.battlefield` coming from the
  shared top-level helper short-circuit, zero expanded triggers,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations for LKI
  snapshots, face-down objects, and face-up objects, `hasJumpStart_lkiSnapshot`,
  `hasJumpStart_lkiEventObjectAsGameObject`, `mkLayer6InitState`, `applyLayer6Removal`,
  `applyLayer6Entry`, `finalizeLayer6State`, `evalLayer6Loop`, `runLayer6Entries`,
  `evalLayer6Aux`, `evalLayer6Fast` vs. `evalLayer6` agreement, and `Game.snapshot`
  consistency).

Re-exported by `Mtg.Engine.Proofs.RulesJumpStart`, which adds the CR 702.133a /
601.2b,f–h / 707.10 graveyard-cast eligibility, instant/sorcery resulting-spell gate,
simultaneous discard-cost payability, cast-history / leave-stack exile eligibility,
and `legalGraveyardCastOptions` contracts.
-/

namespace Mtg.Engine

/-! ### 1. CR 702.133a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.133a: Canonical Oracle text name of `MechanicKeyword.jumpStart`. -/
theorem jumpStart_oracleName : MechanicKeyword.jumpStart.oracleName = "jump-start" := rfl

/-- CR 702.133a: `MechanicKeyword.jumpStart` belongs to `MechanicKeyword.all`. -/
theorem jumpStart_mem_all : MechanicKeyword.jumpStart ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .jumpStart

/-- CR 702.133a: `MechanicKeyword.ofName?` parses `"jump-start"` to `some .jumpStart`. -/
theorem jumpStart_ofName? : MechanicKeyword.ofName? "jump-start" = some .jumpStart := rfl

/-- CR 702.133a / 601.2b,f–h: Jump-start is modeled as non-cumulative
(`MechanicKeyword.isCumulative = false`): casting a card using its jump-start ability uses one
graveyard permission with a single card-discard additional cost. -/
theorem jumpStart_not_cumulative : MechanicKeyword.jumpStart.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.133a: Canonical Oracle text name of `SimpleKeyword.mechanic .jumpStart`. -/
theorem jumpStart_oracleName :
    (SimpleKeyword.mechanic .jumpStart).oracleName = "jump-start" := rfl

/-- CR 702.133a: `SimpleKeyword.mechanic .jumpStart` belongs to `SimpleKeyword.all`. -/
theorem jumpStart_mem_all : SimpleKeyword.mechanic .jumpStart ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .jumpStart)

/-- CR 702.133a: `SimpleKeyword.ofName?` parses `"jump-start"` to
`some (.mechanic .jumpStart)`. -/
theorem jumpStart_ofName? :
    SimpleKeyword.ofName? "jump-start" = some (.mechanic .jumpStart) := by
  unfold SimpleKeyword.ofName?
  have htr : "jump-start".trimAscii.copy = "jump-start" :=
    trimAscii_copy_eq_self_of_no_ws "jump-start" (by decide)
  have hlow : "jump-start".map Char.toLower = "jump-start" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.133a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Jump-start"` to
`some (.mechanic .jumpStart)`. -/
theorem jumpStart_ofName?_title :
    SimpleKeyword.ofName? "Jump-start" = some (.mechanic .jumpStart) := by
  unfold SimpleKeyword.ofName?
  have htr : "Jump-start".trimAscii.copy = "Jump-start" :=
    trimAscii_copy_eq_self_of_no_ws "Jump-start" (by decide)
  have hlow : "Jump-start".map Char.toLower = "jump-start" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.133a / 601.2b,f–h: Jump-start is modeled as non-cumulative
(`SimpleKeyword.isCumulative = false`). -/
theorem jumpStart_not_cumulative :
    (SimpleKeyword.mechanic .jumpStart).isCumulative = false := rfl

end SimpleKeyword

namespace CastContextPred

/-- CR 702.133a: `CastContextPred.jumpStartPaid` projects its `ObjectRef`. -/
theorem jumpStartPaid_objRef (obj : ObjectRef) :
    (CastContextPred.jumpStartPaid obj).objRef = obj := rfl

/-- CR 702.133a: `CastContextPred.jumpStartPaid` maps its `ObjectRef` functorially. -/
theorem jumpStartPaid_mapObjRef (f : ObjectRef → ObjectRef) (obj : ObjectRef) :
    (CastContextPred.jumpStartPaid obj).mapObjRef f = .jumpStartPaid (f obj) := rfl

end CastContextPred

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.133a: Layer-3 text-changing effects leave `Keyword.jumpStart`
unchanged. -/
theorem applyTextChanges_jumpStart (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.jumpStart = Keyword.jumpStart :=
  applyTextChanges_simple (.mechanic .jumpStart) tcs

end HasTextChange

/-- CR 612.1 / 612.2 / 207.2a / 702.1 / 702.133a: Text-changing effects leave
`Keyword.jumpStart` unchanged. -/
theorem jumpStart_textChange_id (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.jumpStart = Keyword.jumpStart :=
  HasTextChange.applyTextChanges_jumpStart tcs

namespace KeywordAbility

/-- CR 702.133a: `KeywordAbility.ofSimpleName?` parses `"jump-start"` to
`some Keyword.jumpStart`. -/
theorem ofSimpleName?_jumpStart :
    KeywordAbility.ofSimpleName? "jump-start" = some Keyword.jumpStart := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "jump-start".trimAscii.copy = "jump-start" :=
    trimAscii_copy_eq_self_of_no_ws "jump-start" (by decide)
  have hlow : "jump-start".map Char.toLower = "jump-start" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.jumpStart_ofName?]
  rfl

/-- CR 702.133a: `KeywordAbility.ofSimpleName?` parses `"Jump-start"` to
`some Keyword.jumpStart`. -/
theorem ofSimpleName?_jumpStart_title :
    KeywordAbility.ofSimpleName? "Jump-start" = some Keyword.jumpStart := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Jump-start".trimAscii.copy = "Jump-start" :=
    trimAscii_copy_eq_self_of_no_ws "Jump-start" (by decide)
  have hlow : "Jump-start".map Char.toLower = "jump-start" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.jumpStart_ofName?]
  rfl

/-- CR 702.133a: `Keyword.jumpStart` matches the `.simple (.mechanic .jumpStart)` tag. -/
theorem matchesTag_jumpStart_self :
    KeywordAbility.matchesTag Keyword.jumpStart (.simple (.mechanic .jumpStart)) = true := rfl

/-- CR 702.133a: A keyword matches `.simple (.mechanic .jumpStart)` iff it equals
`Keyword.jumpStart`. -/
theorem matchesTag_eq_simple_jumpStart_iff (k : KeywordAbility) :
    KeywordAbility.matchesTag k (.simple (.mechanic .jumpStart)) = true ↔
      k = Keyword.jumpStart := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .jumpStart) = true ↔ KeywordAbility.simple sk = Keyword.jumpStart
    rw [simpleKeyword_beq_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.133a: `hasTag ks (.simple (.mechanic .jumpStart))` equals `hasJumpStart ks`. -/
theorem hasTag_jumpStart_eq_hasJumpStart (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .jumpStart)) =
      KeywordAbility.hasJumpStart ks := by
  unfold KeywordAbility.hasTag KeywordAbility.hasJumpStart
  rw [← Array.any_toList, hasSimple_eq_any_list ks (.mechanic .jumpStart)]
  have hfn : (fun k : KeywordAbility => k.matchesTag (.simple (.mechanic .jumpStart))) =
      (fun k : KeywordAbility => k == Keyword.jumpStart) := by
    funext k
    exact Bool.eq_iff_iff.mpr
      ((matchesTag_eq_simple_jumpStart_iff k).trans
        (keyword_beq_simple_iff k (.mechanic .jumpStart)).symm)
  exact congrArg (List.any ks.toList) hfn

/-- CR 702.133a: `KeywordAbility.hasJumpStart ks = true` iff `Keyword.jumpStart ∈ ks`. -/
theorem hasJumpStart_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasJumpStart ks = true ↔ Keyword.jumpStart ∈ ks :=
  hasSimple_iff_mem (.mechanic .jumpStart) ks

/-- CR 702.133a: `KeywordAbility.expand Keyword.jumpStart` represents the two CR 702.133a
static abilities—graveyard casting of instant/sorcery resulting spells with a mandatory card
discard additional cost, and stack-leave exile replacement. -/
theorem expand_jumpStart :
    KeywordAbility.expand Keyword.jumpStart =
      { staticAbilities := #[
          .ruleModifying none (.play (.mayPlayFrom .you .graveyard
            (.any #[.hasType .instant, .hasType .sorcery]) false false false false false none none false false none
            (extraCost? := some (CostSpec.ofItem (.discard (.exact 1) .hand)))
            (thisCardOnly := true))),
          .replacement (some (.castPred (.jumpStartPaid .this))) .exileOnLeaveStack
        ] } := rfl

/-- CR 702.133a: `KeywordAbility.expand Keyword.jumpStart` produces zero triggered, activated,
special-action, alternative-cost, additional-cost, or spell-instruction entries. -/
theorem expand_jumpStart_nonStatic_empty :
    (KeywordAbility.expand Keyword.jumpStart).triggeredAbilities = #[] ∧
    (KeywordAbility.expand Keyword.jumpStart).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.jumpStart).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.jumpStart).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.jumpStart).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.jumpStart).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.133a: Layer-3 text changes preserve `hasJumpStart`. -/
theorem hasJumpStart_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasJumpStart (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasJumpStart ks :=
  hasSimple_applyTextChanges (.mechanic .jumpStart) tcs ks

/-- CR 612.2 / 613.1c / 702.133a: Layer-3 text changes preserve jump-start multiplicity. -/
theorem countSimple_applyTextChanges_jumpStart (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks)
      (.mechanic .jumpStart) =
      KeywordAbility.countSimple ks (.mechanic .jumpStart) :=
  countSimple_applyTextChanges (.mechanic .jumpStart) tcs ks

/-! ### 2. CR 702.133a / 601.2b,f–h — Non-Cumulative Deduplication -/

/-- CR 702.133a / 601.2b,f–h: `Keyword.jumpStart.isCumulative = false`. -/
theorem jumpStart_not_cumulative : Keyword.jumpStart.isCumulative = false := rfl

/-- CR 702.133a: Adding `Keyword.jumpStart` produces an array with `hasJumpStart = true`. -/
theorem add_jumpStart_hasJumpStart (ks : Array KeywordAbility) :
    KeywordAbility.hasJumpStart (KeywordAbility.add ks Keyword.jumpStart) = true :=
  add_simple_hasSimple (.mechanic .jumpStart) rfl ks

/-- CR 702.133a / 601.2b,f–h: Adding a second `Keyword.jumpStart` when already present
leaves the keyword array unchanged. -/
theorem add_jumpStart_of_hasJumpStart {ks : Array KeywordAbility}
    (h : KeywordAbility.hasJumpStart ks = true) :
    KeywordAbility.add ks Keyword.jumpStart = ks :=
  add_simple_of_hasSimple (.mechanic .jumpStart) rfl h

/-- CR 702.133a / 601.2b,f–h: Adding `Keyword.jumpStart` twice equals adding it once. -/
theorem add_jumpStart_twice (ks : Array KeywordAbility) :
    KeywordAbility.add (KeywordAbility.add ks Keyword.jumpStart) Keyword.jumpStart =
      KeywordAbility.add ks Keyword.jumpStart :=
  add_jumpStart_of_hasJumpStart (add_jumpStart_hasJumpStart ks)

/-- CR 702.133a / 601.2b,f–h: Merging duplicate `Keyword.jumpStart` arrays deduplicates
to a single instance. -/
theorem merge_jumpStart_dedup :
    KeywordAbility.merge #[Keyword.jumpStart] #[Keyword.jumpStart] = #[Keyword.jumpStart] :=
  merge_simple_dup (.mechanic .jumpStart) rfl

/-- CR 702.133a: `merge a b` has jump-start iff `a` or `b` has jump-start. -/
theorem merge_hasJumpStart_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasJumpStart (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasJumpStart a = true ∨ KeywordAbility.hasJumpStart b = true :=
  merge_hasSimple_iff (.mechanic .jumpStart) a b

/-- CR 702.133a / 601.2b,f–h: Merging any array into one with `≤ 1` jump-start instance
preserves `countSimple ... (.mechanic .jumpStart) ≤ 1`. -/
theorem countSimple_merge_jumpStart_le_one (a b : Array KeywordAbility)
    (ha : KeywordAbility.countSimple a (.mechanic .jumpStart) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .jumpStart) ≤ 1 :=
  countSimple_merge_le_one (.mechanic .jumpStart) rfl a b ha

/-- CR 702.133a / 601.2b,f–h: Merging arbitrarily many keyword arrays preserves
`countSimple ... (.mechanic .jumpStart) ≤ 1`. -/
theorem countSimple_mergeAll_jumpStart_le_one (groups : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll groups) (.mechanic .jumpStart) ≤ 1 :=
  countSimple_mergeAll_le_one (.mechanic .jumpStart) rfl groups

end KeywordAbility

namespace CardDef

/-- CR 702.133a: `CardDef.hasJumpStart` delegates directly to `KeywordAbility.hasJumpStart`. -/
theorem hasJumpStart_eq (c : CardDef) :
    c.hasJumpStart = KeywordAbility.hasJumpStart c.keywords := rfl

end CardDef

/-! ### 3. CR 113.7a — LKI `EventObject` Consistency & `viewHasKeywordWith` -/

namespace EventObject

/-- CR 113.7a / 702.133a: `EventObject.hasSimpleKeyword o (.mechanic .jumpStart)` agrees with
`KeywordAbility.hasJumpStart o.keywords`. -/
theorem hasSimpleKeyword_jumpStart_eq_hasJumpStart (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .jumpStart) = KeywordAbility.hasJumpStart o.keywords := rfl

/-- CR 113.7a / 702.133a: `o.hasSimpleKeyword (.mechanic .jumpStart) = true` iff
`Keyword.jumpStart ∈ o.keywords`. -/
theorem hasSimpleKeyword_jumpStart_iff_mem (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .jumpStart) = true ↔ Keyword.jumpStart ∈ o.keywords :=
  KeywordAbility.hasJumpStart_iff_mem o.keywords

end EventObject

namespace EvalExpr

/-- CR 113.7a / 702.133a: Evaluating an `ObjectPred.hasKeyword` jump-start test against any LKI
`EventObject` view agrees with `KeywordAbility.hasJumpStart eo.keywords`. -/
theorem viewHasKeywordWith_lki_jumpStart (ops : CharacteristicOps) (g : Game)
    (eo : EventObject) :
    viewHasKeywordWith ops g (.lki eo) (.simple (.mechanic .jumpStart)) =
      KeywordAbility.hasJumpStart eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_jumpStart_eq_hasJumpStart]
  cases KeywordAbility.hasJumpStart eo.keywords <;> rfl

/-- CR 113.7a / 702.133a: Evaluating an `ObjectPred.hasKeyword` jump-start test against any live
LKI-snapshot `GameObject` view (`o.isLkiSnapshot = true`) agrees with
`KeywordAbility.hasJumpStart o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_jumpStart (ops : CharacteristicOps) (g : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops g (.live o) (.simple (.mechanic .jumpStart)) =
      KeywordAbility.hasJumpStart o.printed.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  simp only [hlki, ↓reduceIte]
  unfold Game.staticLkiHasKeyword
  rw [KeywordAbility.hasTag_jumpStart_eq_hasJumpStart]
  cases KeywordAbility.hasJumpStart o.printed.keywords <;> rfl

end EvalExpr

/-! ### 4. CR 122.1b — Absence of Jump-Start Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.133a: No `CounterKind` grants `Keyword.jumpStart`. -/
theorem grantedKeyword?_ne_jumpStart (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.jumpStart :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.jumpStart rfl

end CounterKind

/-! ### 5. CR 702.133a / 113.6 / 702.178b — Zone Scope & Layer-6 / LKI / Snapshot Contracts -/

namespace Game

/-- CR 113.7a / 702.133a: `staticLkiHasKeyword` for the jump-start tag agrees with
`KeywordAbility.hasJumpStart` on the LKI snapshot's frozen keywords. -/
theorem staticLkiHasKeyword_jumpStart (o : GameObject) :
    staticLkiHasKeyword o (.simple (.mechanic .jumpStart)) =
      KeywordAbility.hasJumpStart o.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_jumpStart_eq_hasJumpStart]
  cases KeywordAbility.hasJumpStart o.printed.keywords <;> rfl

/-- CR 122.1b / 702.133a: `Game.keywordCounterAbilities` never includes `Keyword.jumpStart`. -/
theorem keywordCounterAbilities_hasJumpStart_false (o : GameObject) :
    KeywordAbility.hasJumpStart (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .jumpStart)
    CounterKind.grantedKeyword?_ne_jumpStart o

/-- CR 122.1b / 702.133a: `Game.keywordCounterAbilities` contributes `0` jump-start instances. -/
theorem keywordCounterAbilities_jumpStart_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .jumpStart) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .jumpStart)
    CounterKind.grantedKeyword?_ne_jumpStart o

/-- CR 702.133a / 113.6 / 702.178b: Jump-start's two static abilities function while the card
is in a player's graveyard (cast permission, `staticFunctionsInZone`) and while the spell is on
the stack (leave-stack exile replacement, `replFunctionsInZone`), and not in `.hand`, `.exile`,
`.library`, `.command`, `.ante`, or `.outside`. The `.battlefield` disjunct below comes solely
from `keywordFunctionsInZone`'s shared top-level `if zk == .battlefield then true` short-circuit
for all keywords, not from CR 702.133a or CR 702.178b. -/
theorem keywordFunctionsInZone_jumpStart (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.jumpStart =
      (zk == .battlefield || zk == .graveyard || zk == .stack) := by
  cases zk <;> rfl

/-- CR 702.133a / 702.178b: Jump-start functions in `.graveyard`. -/
theorem keywordFunctionsInZone_jumpStart_graveyard :
    keywordFunctionsInZone .graveyard Keyword.jumpStart = true := rfl

/-- CR 702.133a / 702.178b: Jump-start functions on `.stack`. -/
theorem keywordFunctionsInZone_jumpStart_stack :
    keywordFunctionsInZone .stack Keyword.jumpStart = true := rfl

/-- CR 702.133a / 702.178b: Jump-start does not function in `.hand`, `.exile`, `.library`,
`.command`, `.ante`, or `.outside`. -/
theorem keywordFunctionsInZone_jumpStart_other_false :
    keywordFunctionsInZone .hand Keyword.jumpStart = false ∧
    keywordFunctionsInZone .exile Keyword.jumpStart = false ∧
    keywordFunctionsInZone .library Keyword.jumpStart = false ∧
    keywordFunctionsInZone .command Keyword.jumpStart = false ∧
    keywordFunctionsInZone .ante Keyword.jumpStart = false ∧
    keywordFunctionsInZone .outside Keyword.jumpStart = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.133a: Jump-start expands to zero triggered abilities regardless of multiplicity. -/
theorem expandedKeywordTriggers_jumpStart_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.jumpStart) = #[] :=
  expandedKeywordTriggers_replicate_empty Keyword.jumpStart rfl n

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.jumpStart`. -/
theorem resolveProtectionKeywords_hasJumpStart (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasJumpStart (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasJumpStart ks :=
  resolveProtectionKeywords_hasSimple (.mechanic .jumpStart) src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.133a: On an LKI snapshot, `baseKeywordsWithCounters` preserves jump-start. -/
theorem baseKeywordsWithCounters_lki_hasJumpStart (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasJumpStart (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasJumpStart o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple (.mechanic .jumpStart) g o hlki

/-- CR 708.2a / 122.1b / 702.133a: A face-down masked non-LKI object has no jump-start in
`baseKeywordsWithCounters`. -/
theorem baseKeywordsWithCounters_faceDown_hasJumpStart (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasJumpStart (g.baseKeywordsWithCounters o) = false :=
  baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .jumpStart)
    CounterKind.grantedKeyword?_ne_jumpStart g o hlki hfd

/-- CR 613.1a,c / 122.1b / 702.133a: A face-up non-LKI object has jump-start in
`baseKeywordsWithCounters` iff its Layer-1 base card has jump-start. -/
theorem baseKeywordsWithCounters_faceUp_hasJumpStart (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasJumpStart (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasJumpStart (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .jumpStart)
    CounterKind.grantedKeyword?_ne_jumpStart g o hlki hfd

/-- CR 113.7a / 702.133a: On an LKI snapshot (`o.isLkiSnapshot = true`), `hasJumpStart`
reads `o.printed.keywords` directly. -/
theorem hasJumpStart_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasJumpStart o = KeywordAbility.hasJumpStart o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot (.mechanic .jumpStart) g o hlki

/-- CR 113.7a / 702.133a: On `lkiEventObjectAsGameObject eo`, `hasJumpStart` agrees with
`eo.hasSimpleKeyword (.mechanic .jumpStart)`. -/
theorem hasJumpStart_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasJumpStart (lkiEventObjectAsGameObject eo prepared) =
      eo.hasSimpleKeyword (.mechanic .jumpStart) := by
  rw [hasJumpStart_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasJumpStart (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasJumpStart kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      unfold KeywordAbility.hasJumpStart
      rw [KeywordAbility.hasSimple_push kws _ (.mechanic .jumpStart)]
      change (KeywordAbility.hasJumpStart kws || false) = KeywordAbility.hasJumpStart kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasJumpStart
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = KeywordAbility.hasJumpStart eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasJumpStart_iff]
      have hne : KeywordAbility.hasJumpStart #[Keyword.changeling] = false := by
        unfold KeywordAbility.hasJumpStart
        rw [KeywordAbility.hasSimple_eq_any_list _ (.mechanic .jumpStart)]; rfl
      simp [hne]
  change KeywordAbility.hasJumpStart (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasJumpStart eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 613.1f / 702.133a: `"loses all abilities"` (`AbilityRemoval.all`) removes jump-start in
Layer 6. -/
theorem applyLayer6Removal_all_hasJumpStart (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasJumpStart (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple (.mechanic .jumpStart) trackKw isOnBf st

/-- CR 613.1f / 702.133a: `"loses [keywords]"` removes jump-start when `Keyword.jumpStart ∈ ks`. -/
theorem applyLayer6Removal_loseJumpStart_hasJumpStart (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.jumpStart ∈ ks) :
    KeywordAbility.hasJumpStart
      (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple (.mechanic .jumpStart) isOnBf ks st hmem

/-- CR 613.1f / 702.133a: Any Layer-6 entry granting jump-start grants it in `Layer6State.kw`. -/
theorem applyLayer6Entry_hasJumpStart_of_addJumpStart (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasJumpStart e.addKw = true) :
    KeywordAbility.hasJumpStart (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple (.mechanic .jumpStart) mode isOnBf tsOf cur e hadd

/-- CR 613.1f / 702.133a: Fast and full Layer-6 evaluations agree on `hasJumpStart`. -/
theorem evalLayer6Fast_hasJumpStart_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasJumpStart (g.evalLayer6Fast o).kw =
      KeywordAbility.hasJumpStart (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasJumpStart (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f / 702.133a: `mkLayer6InitState` strips printed jump-start when
face-down masked or stripped by a basic land type setting effect. -/
theorem mkLayer6InitState_masked_hasJumpStart (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasJumpStart
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple (.mechanic .jumpStart) mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f / 702.133a: For an unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasJumpStart bc.keywords` regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasJumpStart (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasJumpStart
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasJumpStart bc.keywords :=
  mkLayer6InitState_faceUp_hasSimple (.mechanic .jumpStart) mode true
    (fun h => Bool.noConfusion h.2) o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 101.2 / 613.1f / 702.133a: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of jump-start instances. -/
theorem finalizeLayer6State_countSimple_jumpStart_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      (.mechanic .jumpStart) ≤
      KeywordAbility.countSimple st.kw (.mechanic .jumpStart) :=
  finalizeLayer6State_countSimple_le (.mechanic .jumpStart) g mode trackKw o bc oTcs
    intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f / 702.133a / 601.2b,f–h: `evalLayer6Loop` preserves
`countSimple ... (.mechanic .jumpStart) ≤ 1`. -/
theorem evalLayer6Loop_countSimple_jumpStart_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .jumpStart) ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      (.mechanic .jumpStart) ≤ 1 :=
  evalLayer6Loop_countSimple_le_one (.mechanic .jumpStart) rfl mode trackKw isOnBf tsOf
    entryApplies fuel rem cur hle

/-- CR 613.1f / 702.133a / 601.2b,f–h: `runLayer6Entries` preserves
`countSimple ... (.mechanic .jumpStart) ≤ 1`. -/
theorem runLayer6Entries_countSimple_jumpStart_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw (.mechanic .jumpStart) ≤
      KeywordAbility.countSimple s.kw (.mechanic .jumpStart))
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw (.mechanic .jumpStart) ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw (.mechanic .jumpStart) ≤ 1 :=
  runLayer6Entries_countSimple_le_one (.mechanic .jumpStart) rfl needStaticsTs mode trackKw
    isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f / 702.133a / 601.2b,f–h: `evalLayer6Aux` produces at most one jump-start
instance whenever the base card (or LKI snapshot) has at most one printed jump-start instance. -/
theorem evalLayer6Aux_countSimple_jumpStart_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .jumpStart) ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      (.mechanic .jumpStart) ≤ 1 :=
  evalLayer6Aux_countSimple_le_one (.mechanic .jumpStart) rfl g needStaticsTs mode fuel o hle

/-- CR 613.1f / 702.133a / 601.2b,f–h: `Game.currentKeywords g o` contains at most one
`Keyword.jumpStart` instance whenever the base card (or LKI snapshot) has at most one printed
jump-start instance. -/
theorem currentKeywords_jumpStart_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .jumpStart) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .jumpStart) ≤ 1 :=
  currentKeywords_countSimple_le_one (.mechanic .jumpStart) rfl g o hle

/-- CR 613.1f / 702.133a / 601.2b,f–h: Exact jump-start instance count in
`Game.currentKeywords g o` (`1` if `g.hasJumpStart o = true` and `0` otherwise). -/
theorem currentKeywords_jumpStart_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .jumpStart) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .jumpStart) =
      if g.hasJumpStart o then 1 else 0 :=
  currentKeywords_countSimple (.mechanic .jumpStart) rfl g o hle

/-- CR 113.7a / 613.1f / 702.133a: `Game.snapshot g o` records the exact Layer-6 jump-start
status of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasJumpStart_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .jumpStart) =
      KeywordAbility.hasJumpStart (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.133a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on jump-start. -/
theorem snapshot_hasJumpStart_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .jumpStart) =
      KeywordAbility.hasJumpStart (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasJumpStart_eq_evalLayer6 g o

end Game

end Mtg.Engine
