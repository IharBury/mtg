import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Game.Layers.Layer56
import Mtg.Engine.Proofs.LayersLayer6Agreement
import Mtg.Engine.Proofs.RulesHarnessCore
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.186 `∞` (Infinity) Core, Lexer & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesInfinityCore`)

Non-precompiled `Mtg.Engine.GameCore`-tier Tier-B formal proof suite (compiling off
`Mtg.Engine.Game:shared`, `Mtg.Engine.OracleParser`, and `Mtg.Engine.CardPrint`) covering
**CR 702.186 (`∞` Infinity)** (subrules **CR 702.186a–b** on the 6 November 2026 Comprehensive
Rules) and its interactions with CR 101.2, CR 110.1, CR 113.6, CR 122.1b,
CR 400.7, CR 604.1–604.2, CR 605.1a, CR 612.2 / 613.1c, CR 613.1a,f,
CR 613.8, CR 701.27c / 701.28c / 712.15, CR 701.64a–b, CR 702.26b,d, CR 702.178a,
CR 707.2, and CR 708.2a:

- **CR 702.186a–b / CR 122.1b** (Lexer label classification, canonical AST & non-counter nature):
  - `Parser.classifyMechanicLabel?` maps `"∞"` (official CR 702.186a) and `"origin"` /
    `"Origin"` / `"ORIGIN"` (Arena Universes-Within alias from *Through the Omenpaths*) to
    `some .infinity`.
  - Canonical static-ability representation
    `infinityStatic mod := .continuous (some TriggeredAbility.condSourceHarnessed) StaticAbility.scopeSelf mod`
    coincides definitionally with the explicit CR 702.186b AST
    `.continuous (some (Condition.thisMatches (.hasDesignation .harnessed))) StaticAbility.scopeSelf mod`,
    is distinct from CR 702.178a `StaticAbility.condMaxSpeed`, carries zero keyword-dependency
    or graveyard-active predicates (`condMentionsKeyword = false`, `condMentionsGraveyard = false`,
    `isGraveyardActiveL6Static = false`), restricts `staticMayAffectZone` to `.battlefield`,
    and is a static ability rather than a CR 122.1b keyword counter.
- **CR 702.186a–b / CR 612.2 / CR 613.1c** (`AstFold`, `AstTransform`, & Layer-3 `HasTextChange`):
  - Empty Layer-3 text changes leave `infinityStatic mod` unchanged (`HasTextChange.applyTextChanges`
    and `TextChange.applyStaticAbility`), and `AstTransform.mapStaticAbility` /
    `AstFold.foldStaticAbility` traverse `infinityStatic mod` structurally.
- **CR 702.186b / CR 701.64b / CR 110.1 / CR 604.2 / CR 702.26b** (Scope & harnessed
  condition evaluation in Layer 5/6):
  - `matchesStaticScopeL5` / `matchesStaticScopeCore` for `StaticAbility.scopeSelf` holds
    iff `target.id = src.id ∧ target.isOnBattlefield = true` (rejecting peer permanents,
    all non-battlefield zones, and phased-out permanents).
  - `evalStaticCondL5` / `evalStaticCondCore` for `TriggeredAbility.condSourceHarnessed`
    evaluates unconditionally to `src.status.harnessed`.
- **CR 702.186a–b / CR 110.1 / CR 113.6 / CR 604.2 / CR 605.1a / CR 613.1f /
  CR 701.64b / CR 702.26b** (Layer-6 extraction `extractNonBattlefieldSelfL6` &
  `extractContinuousL6`):
  - `extractNonBattlefieldSelfL6` unconditionally returns `none` for `infinityStatic mod`
    in every non-battlefield zone (hand, graveyard, exile, library, stack, and command-zone
    emblems), even when `o.status.harnessed = true` (contrasting with CR 702.178b `Max speed —`).
  - `extractContinuousL6` returns `none` whenever `target.id ≠ src.id`,
    `target.isOnBattlefield = false` (non-battlefield or phased out), or
    `src.status.harnessed = false`.
  - When `o.isOnBattlefield = true` and `o.status.harnessed = true`,
    `extractContinuousL6 g o oCtrl o (infinityStatic mod)` equals
    `extractContinuousL6 g o oCtrl o (.continuous none StaticAbility.scopeSelf mod)` for
    every `mod`, with exact payload theorems across keyword, triggered, activated (including
    mana abilities and Equip), static, and compound `.all` ability grants.
- **CR 702.186a–b / CR 101.2 / CR 400.7 / CR 604.2 / CR 613.1f / CR 613.8 /
  CR 701.27c / CR 701.28c / CR 701.64b / CR 702.26b,d / CR 707.2 / CR 708.2a / CR 712.15**
  (Layer-6 loop, ability-removal dependence, `cantHaveKeywords`, end-to-end
  `evalLayer6` / `evalLayer6Fast` / accessors across off-battlefield, face-down, unharnessed,
  and harnessed battlefield states, plus copy / zone-change / phasing / transform interactions):
  - Because own printed `∞ — [Ability]` deltas enter Layer 6 with `requiresRetainsBase = true`,
    both `#[eRem, eInf]` and `#[eInf, eRem]` orderings with `AbilityRemoval.all` suppress the
    granted abilities in `evalLayer6Loop` through the `requiresRetainsBase` gate / CR 613.8
    dependence (CR 604.2), while `applyChange_loseAllAbilities_preserves_harnessed` preserves
    the `status.harnessed = true` designation itself (CR 701.64b).
  - `finalizeLayer6State` strips keywords forbidden by CR 101.2 `cantHaveKeywords` while
    preserving granted static abilities.
  - End-to-end `evalLayer6Aux` / `evalLayer6Fast` / `evalLayer6` / `currentKeywords` /
    `triggeredAbilities` / `activatedAbilitiesOf` / `grantedManaAbilities` / `staticAbilities`
    theorems prove:
    - off-battlefield objects (hand, graveyard, exile, library, stack, command/emblems),
      phased-out permanents, and face-down masked permanents gain zero `∞` abilities even if
      `status.harnessed = true`;
    - on a real battlefield containing `o`, unharnessed `o` (`status.harnessed = false`) gains
      zero `∞` keywords, triggers, activated abilities, or granted static abilities;
    - on a real battlefield containing `o`, harnessed `o` (`status.harnessed = true`) gains
      the exact `∞` keyword, triggered ability, activated ability (incl. fixed mana ability),
      or static ability (with `evalLayer6Fast` agreeing with `evalLayer6`).
  - Layer 1a copies copy `infinityStatic mod` without copying `status.harnessed` (CR 707.2 /
    701.64b); zone changes reset `status.harnessed = false` and deactivate `infinityStatic mod`
    (CR 400.7 / 701.64b); phasing out suspends `infinityStatic mod` (CR 702.26b) while
    preserving `status.harnessed` so phasing back in restores it (CR 702.26d); and
    transforming/converting preserves `status.harnessed` (CR 712.15).
-/

namespace Mtg.Engine

/-- Canonical CR 702.186a–b `∞ — [Ability]` static ability (`"As long as this permanent is
harnessed, it has [ability]."`), definitionally identical to the AST built by
`Parser.parsePrefixedSelfGrantStatic?` (`StaticGrammar.lean`) for `"∞ — [Ability]"`,
`"Origin — [Ability]"`, and explicit `"As long as this permanent is harnessed, it has ..."`. -/
abbrev infinityStatic (mod : ContinuousModification) : StaticAbility :=
  .continuous (some TriggeredAbility.condSourceHarnessed) StaticAbility.scopeSelf mod

private theorem objectId_beq_iff_inf (a b : ObjectId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ ObjectId.mk r1 = ObjectId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem objectId_beq_self_inf (a : ObjectId) : (a == a) = true :=
  (objectId_beq_iff_inf a a).mpr rfl

/-! ### 1. CR 702.186a–b & CR 122.1b — Lexer Labels, AST Representation & Non-Counter Semantics -/

namespace Parser

/-- CR 702.186a: The mathematical infinity symbol `"∞"` classifies as `MechanicLabel.infinity`. -/
theorem classifyMechanicLabel?_infinity :
    classifyMechanicLabel? "∞" = some .infinity := by
  unfold classifyMechanicLabel? OracleNorm.lowerAscii
  have htr : "∞".trimAscii.copy = "∞" :=
    trimAscii_copy_eq_self_of_no_ws "∞" (by decide)
  have hlow : "∞".map Char.toLower = "∞" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.186a (Arena Universes-Within alias): `"origin"` classifies as `MechanicLabel.infinity`. -/
theorem classifyMechanicLabel?_origin :
    classifyMechanicLabel? "origin" = some .infinity := by
  unfold classifyMechanicLabel? OracleNorm.lowerAscii
  have htr : "origin".trimAscii.copy = "origin" :=
    trimAscii_copy_eq_self_of_no_ws "origin" (by decide)
  have hlow : "origin".map Char.toLower = "origin" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.186a (Arena Universes-Within alias): `"Origin"` classifies as `MechanicLabel.infinity`. -/
theorem classifyMechanicLabel?_origin_title :
    classifyMechanicLabel? "Origin" = some .infinity := by
  unfold classifyMechanicLabel? OracleNorm.lowerAscii
  have htr : "Origin".trimAscii.copy = "Origin" :=
    trimAscii_copy_eq_self_of_no_ws "Origin" (by decide)
  have hlow : "Origin".map Char.toLower = "origin" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.186a (Arena Universes-Within alias): `"ORIGIN"` classifies as `MechanicLabel.infinity`. -/
theorem classifyMechanicLabel?_origin_upper :
    classifyMechanicLabel? "ORIGIN" = some .infinity := by
  unfold classifyMechanicLabel? OracleNorm.lowerAscii
  have htr : "ORIGIN".trimAscii.copy = "ORIGIN" :=
    trimAscii_copy_eq_self_of_no_ws "ORIGIN" (by decide)
  have hlow : "ORIGIN".map Char.toLower = "origin" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.186a / CR 702.178a: `"max speed"` classifies as `some .maxSpeed`, distinct from
`some .infinity`. -/
theorem classifyMechanicLabel?_maxSpeed_ne_infinity :
    classifyMechanicLabel? "Max speed" = some .maxSpeed := by
  unfold classifyMechanicLabel? OracleNorm.lowerAscii
  have hhd : ("Max speed".toList).head? = some 'M' := by decide
  have hlt : ("Max speed".toList).getLast? = some 'd' := by decide
  have htr : "Max speed".trimAscii.copy = "Max speed" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Max speed"
      (by intro c hc; rw [hhd] at hc; cases hc; decide)
      (by intro c hc; rw [hlt] at hc; cases hc; decide)
  have hlow : "Max speed".map Char.toLower = "max speed" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end Parser

/-- CR 702.186b: `TriggeredAbility.condSourceHarnessed` is definitionally
`Condition.thisMatches (.hasDesignation .harnessed)`. -/
theorem condSourceHarnessed_eq_thisMatches :
    TriggeredAbility.condSourceHarnessed = Condition.thisMatches (.hasDesignation .harnessed) := rfl

/-- CR 702.186b: `infinityStatic mod` is definitionally identical to the explicit
`"As long as this permanent is harnessed, it has [ability]."` continuous static ability AST. -/
theorem infinityStatic_eq_explicit_harnessed (mod : ContinuousModification) :
    infinityStatic mod =
      .continuous (some (Condition.thisMatches (.hasDesignation .harnessed)))
        StaticAbility.scopeSelf mod := rfl

/-- CR 702.186b / CR 702.178a: The harnessed condition of `∞ —` is distinct from the
speed-4 condition of `Max speed —` (`StaticAbility.condMaxSpeed`). -/
theorem condSourceHarnessed_ne_condMaxSpeed :
    TriggeredAbility.condSourceHarnessed ≠ StaticAbility.condMaxSpeed := by
  intro h
  unfold TriggeredAbility.condSourceHarnessed Condition.thisMatches StaticAbility.condMaxSpeed at h
  cases h

/-- CR 702.186b: `StaticAbility.scopeSelf` is classified as a self-only battlefield scope. -/
theorem StaticAbility.isScopeSelf_scopeSelf :
    StaticAbility.isScopeSelf StaticAbility.scopeSelf = true := rfl

/-- CR 702.186b / CR 110.1 / CR 113.6: `StaticAbility.scopeSelf` targets only `.battlefield`. -/
theorem StaticAbility.scopeSelf_zones :
    StaticAbility.scopeSelf.zones = ZoneSetSpec.battlefield := rfl

/-- CR 702.186a / CR 122.1b: Infinity is a static ability rather than a keyword counter; every
CR 122.1b keyword counter maps exclusively to one of the 15 listed keyword abilities
(`KeywordAbility.simple sk` or `KeywordAbility.hexproof none`). -/
theorem CounterKind.grantedKeyword?_only_cr122_1b (ck : CounterKind) (kw : KeywordAbility)
    (h : ck.grantedKeyword? = some kw) :
    (∃ sk : SimpleKeyword, kw = .simple sk) ∨ kw = .hexproof none := by
  cases ck <;> simp [CounterKind.grantedKeyword?] at h
  all_goals first | exact Or.inl ⟨_, h.symm⟩ | exact Or.inr h.symm

/-! ### 2. CR 702.186a–b / CR 612.2 / CR 613.1c — `AstFold`, `AstTransform` & Layer-3 `HasTextChange` -/

/-- CR 702.186a–b / CR 612.2 / CR 613.1c: Empty Layer-3 text changes leave `infinityStatic mod`
unchanged. -/
theorem infinityStatic_applyTextChanges_empty (mod : ContinuousModification) :
    HasTextChange.applyTextChanges #[] (infinityStatic mod) = infinityStatic mod := rfl

/-- `AstTransform.mapStaticAbility` transforms `infinityStatic mod` structurally. -/
theorem mapStaticAbility_infinity (tr : AstTransform) (mod : ContinuousModification) :
    tr.mapStaticAbility (infinityStatic mod) =
      .continuous (some (tr.expr.mapCondition TriggeredAbility.condSourceHarnessed))
        (tr.expr.mapObjectFilter StaticAbility.scopeSelf)
        (tr.mapContinuousModification mod) := by
  rw [AstTransform.mapStaticAbility.eq_def]
  rfl

namespace Game

@[local simp] private theorem l6mode_beq_full_full : (Layer6Mode.full == Layer6Mode.full) = true := rfl
@[local simp] private theorem l6mode_beq_full_kw : (Layer6Mode.full == Layer6Mode.keywords) = false := rfl
@[local simp] private theorem l6mode_beq_full_st : (Layer6Mode.full == Layer6Mode.statics) = false := rfl
@[local simp] private theorem l6mode_beq_kw_full : (Layer6Mode.keywords == Layer6Mode.full) = false := rfl
@[local simp] private theorem l6mode_beq_kw_kw : (Layer6Mode.keywords == Layer6Mode.keywords) = true := rfl
@[local simp] private theorem l6mode_beq_kw_st : (Layer6Mode.keywords == Layer6Mode.statics) = false := rfl
@[local simp] private theorem l6mode_beq_st_full : (Layer6Mode.statics == Layer6Mode.full) = false := rfl
@[local simp] private theorem l6mode_beq_st_kw : (Layer6Mode.statics == Layer6Mode.keywords) = false := rfl
@[local simp] private theorem l6mode_beq_st_st : (Layer6Mode.statics == Layer6Mode.statics) = true := rfl
@[local simp] private theorem l6mode_bne (a b : Layer6Mode) : (a != b) = !(a == b) := rfl
@[local simp] private theorem abrem_beq_none_none : (AbilityRemoval.none == AbilityRemoval.none) = true := rfl
@[local simp] private theorem abrem_bne (a b : AbilityRemoval) : (a != b) = !(a == b) := rfl
@[local simp] private theorem zone_beq_bf_bf : (Zone.battlefield == Zone.battlefield) = true := rfl
@[local simp] private theorem zone_bne (a b : Zone) : (a != b) = !(a == b) := rfl

private theorem array_nil_isEmpty {α : Type} : (#[] : Array α).isEmpty = true := rfl
private theorem array_push_nil {α : Type} (x : α) : (#[] : Array α).push x = #[x] := rfl
private theorem array_foldl_nil {α β : Type} (f : β → α → β) (init : β) :
    (#[] : Array α).foldl f init = init := rfl
private theorem id_bind_eq {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x.run := rfl
private theorem id_pure_eq {α : Type} (x : α) : (pure x : Id α) = x := rfl
private theorem id_map_eq {α β : Type} (f : α → β) (x : Id α) : (f <$> x) = f x.run := rfl
private theorem array_singleton_isEmpty {α : Type} (x : α) : (#[x]).isEmpty = false := rfl
private theorem array_singleton_size {α : Type} (x : α) : (#[x]).size = 1 := rfl
private theorem array_singleton_get0 {α : Type} (x : α) (h : 0 < (#[x]).size) : (#[x])[0]'h = x := rfl
private theorem array_foldl_singleton {α β : Type} (f : β → α → β) (init : β) (x : α) :
    (#[x].foldl f init) = f init x := rfl
private theorem array_any_singleton {α : Type} (p : α → Bool) (x : α) :
    (#[x].any p) = p x := by
  rw [← Array.any_toList]
  simp
private theorem forIn_empty_id {α σ : Type} (init : σ) (f : α → σ → Id (ForInStep σ)) :
    (ForIn.forIn (m := Id) (#[] : Array α) init f) = init := rfl
private theorem forIn_singleton_id {α σ : Type} (x : α) (init : σ)
    (f : α → σ → Id (ForInStep σ)) :
    (ForIn.forIn (m := Id) #[x] init f) =
      match (f x init).run with | .done r => r | .yield r => r := rfl
private theorem array_ne_empty_of_isEmpty_false {α : Type} {xs : Array α}
    (h : xs.isEmpty = false) : xs ≠ #[] :=
  fun heq => by subst heq; exact Bool.noConfusion h

private theorem fastBaseCard_false_notRoom (g : Game) (o : GameObject)
    (hfd : o.status.faceDown = false) (hnotRoom : o.printed.isRoomCard = false) :
    g.fastBaseCard false o = o.printed := by
  unfold fastBaseCard
  simp [hfd, hnotRoom]

private theorem zone_beq_battlefield (z : Zone) :
    (z == Zone.battlefield) = (z.kind == .battlefield) := by
  cases z <;> rfl

private theorem zone_eq_battlefield_of_isOnBattlefield (o : GameObject)
    (h : o.isOnBattlefield = true) : o.zone = .battlefield := by
  unfold GameObject.isOnBattlefield at h
  cases hz : o.zone with
  | battlefield => rfl
  | library _ | hand _ | graveyard _ | stack | exile | command | ante | outside _ =>
    rw [hz] at h
    exact Bool.noConfusion h

private theorem array_contains_battlefield (zk : ZoneKind) :
    (#[ZoneKind.battlefield].contains zk) = (zk == .battlefield) := by
  unfold Array.contains
  rw [← Array.any_toList]
  cases zk <;> rfl

/-- CR 702.186a–b / CR 612.2 / CR 613.1c: Empty Layer-3 `TextChange.applyStaticAbility` leaves
`infinityStatic mod` unchanged. -/
theorem applyStaticAbility_infinity_empty (mod : ContinuousModification) :
    TextChange.applyStaticAbility #[] (infinityStatic mod) = infinityStatic mod := rfl

/-- CR 702.186b / CR 613.8: `TriggeredAbility.condSourceHarnessed` mentions no keywords, so
`infinityStatic mod` has no condition-level keyword dependency in Layer 6. -/
theorem condMentionsKeyword_condSourceHarnessed :
    condMentionsKeyword TriggeredAbility.condSourceHarnessed = false := by
  unfold condMentionsKeyword TriggeredAbility.condSourceHarnessed Condition.thisMatches
  rw [ExprFold.foldCondition.eq_def]
  dsimp only
  apply ExprFold.foldArrayAttach_rel (R := fun a b => a = false → b = false)
    (hrefl := fun _ h => h) (htrans := fun _ _ _ h1 h2 ha => h2 (h1 ha))
  · intro a x hx ha
    subst ha
    have hmem : x = .exists .this ∨ x = .forAll .this (.hasDesignation .harnessed) := by
      have hx' : x ∈ [Condition.exists .this, Condition.forAll .this (.hasDesignation .harnessed)] :=
        Array.mem_def.mp hx
      simpa using hx'
    rcases hmem with rfl | rfl
    · rw [ExprFold.foldCondition.eq_def]
      dsimp only [ExprFold.foldConditionLeaf]
      rw [ExprFold.foldObjectExpr.eq_def]
      rfl
    · rw [ExprFold.foldCondition.eq_def]
      dsimp only [ExprFold.foldConditionLeaf]
      rw [ExprFold.foldObjectExpr.eq_def]
      dsimp only [ExprFold.foldObjectExprLeaf]
      rw [ExprFold.foldObjectPred.eq_def]
      rfl
  · rfl

/-- CR 702.186b / CR 613.8: `StaticAbility.scopeSelf` mentions no keywords. -/
theorem objFilterMentionsKeyword_scopeSelf :
    objFilterMentionsKeyword StaticAbility.scopeSelf = false := by
  unfold objFilterMentionsKeyword StaticAbility.scopeSelf ZoneSetSpec.battlefield
  rw [ExprFold.foldObjectFilter.eq_def]
  dsimp only
  rw [ExprFold.foldZoneSetSpec.eq_def]
  dsimp only
  simp only [ExprFold.foldZoneOwnerSpec.eq_def]
  rw [ExprFold.foldObjectPred.eq_def]
  rfl

/-- CR 702.186b / CR 113.6: `TriggeredAbility.condSourceHarnessed` does not reference a graveyard. -/
theorem condMentionsGraveyard_condSourceHarnessed :
    condMentionsGraveyard TriggeredAbility.condSourceHarnessed = false := by
  unfold TriggeredAbility.condSourceHarnessed Condition.thisMatches
  rw [condMentionsGraveyard.eq_def]
  simp only [Array.attach, Array.attachWith, ← Array.any_toList, List.attachWith, List.pmap,
    List.any_cons, List.any_nil]
  have h1 : condMentionsGraveyard (.exists .this) = false := by
    rw [condMentionsGraveyard.eq_def]
  have h2 : condMentionsGraveyard (.forAll .this (.hasDesignation .harnessed)) = false := by
    rw [condMentionsGraveyard.eq_def]
  rw [h1, h2]
  rfl

/-- CR 702.186b / CR 113.6: `infinityStatic mod` is never a graveyard-active static ability. -/
theorem isGraveyardActiveL6Static_infinity (mod : ContinuousModification) :
    isGraveyardActiveL6Static (infinityStatic mod) = false := by
  dsimp only [isGraveyardActiveL6Static]
  rw [condMentionsGraveyard_condSourceHarnessed]
  rfl

/-- CR 702.186b / CR 110.1 / CR 113.6: `staticMayAffectZone` restricts `infinityStatic mod`
strictly to `.battlefield`. -/
theorem staticMayAffectZone_infinity (zk : ZoneKind) (mod : ContinuousModification) :
    staticMayAffectZone zk (infinityStatic mod) = (zk == .battlefield) := by
  dsimp only [staticMayAffectZone, StaticAbility.scopeSelf, ZoneSetSpec.battlefield]
  exact array_contains_battlefield zk

/-- CR 702.186a: `infinityStatic mod` is a `.continuous` static ability, so it is never
directly a `.ruleModifying` `cantHaveKeywords` static (`staticHasCantHaveKeywords = false`). -/
theorem staticHasCantHaveKeywords_infinity (mod : ContinuousModification) :
    staticHasCantHaveKeywords (infinityStatic mod) = false := rfl

/-- CR 702.186a: Keyword-, triggered-, and activated-ability `∞` static abilities never satisfy
`staticIsBasicLandSet`. -/
theorem staticIsBasicLandSet_infinity_grantKeywords (fuel : Nat)
    (ks : Array KeywordAbility) (keep : Bool) :
    staticIsBasicLandSet fuel (infinityStatic (.grantKeywords ks keep)) = false := by
  cases fuel with
  | zero => rfl
  | succ f =>
    dsimp only [staticIsBasicLandSet]
    rw [modAnyLeaf.eq_def]

theorem staticIsBasicLandSet_infinity_grantTriggered (fuel : Nat)
    (trs : Array TriggeredAbility) :
    staticIsBasicLandSet fuel (infinityStatic (.grantTriggered trs)) = false := by
  cases fuel with
  | zero => rfl
  | succ f =>
    dsimp only [staticIsBasicLandSet]
    rw [modAnyLeaf.eq_def]

theorem staticIsBasicLandSet_infinity_grantActivated (fuel : Nat)
    (abs : Array ActivatedAbility) :
    staticIsBasicLandSet fuel (infinityStatic (.grantActivated abs)) = false := by
  cases fuel with
  | zero => rfl
  | succ f =>
    dsimp only [staticIsBasicLandSet]
    rw [modAnyLeaf.eq_def]

theorem staticTransitivelyGrants_infinity_grantKeywords (pred : StaticAbility → Bool) (fuel : Nat)
    (ks : Array KeywordAbility) (keep : Bool) :
    staticTransitivelyGrants pred fuel (infinityStatic (.grantKeywords ks keep)) = false := by
  dsimp only [staticTransitivelyGrants]; rw [modAnyLeaf.eq_def]

theorem staticTransitivelyGrants_infinity_grantTriggered (pred : StaticAbility → Bool) (fuel : Nat)
    (trs : Array TriggeredAbility) :
    staticTransitivelyGrants pred fuel (infinityStatic (.grantTriggered trs)) = false := by
  dsimp only [staticTransitivelyGrants]; rw [modAnyLeaf.eq_def]

theorem staticTransitivelyGrants_infinity_grantActivated (pred : StaticAbility → Bool) (fuel : Nat)
    (abs : Array ActivatedAbility) :
    staticTransitivelyGrants pred fuel (infinityStatic (.grantActivated abs)) = false := by
  dsimp only [staticTransitivelyGrants]; rw [modAnyLeaf.eq_def]

/-- CR 702.186a / CR 613.1f: Exact Layer-6 relevance classification of `infinityStatic` across
keyword, triggered, activated, and static grants. -/
theorem staticAffectsAnyL6_infinity_grantKeywords (ks : Array KeywordAbility) (keep : Bool) :
    staticAffectsAnyL6 (infinityStatic (.grantKeywords ks keep)) = !ks.isEmpty := by
  dsimp only [staticAffectsAnyL6]; rw [modAnyLeaf.eq_def]

theorem staticAffectsAnyL6_infinity_grantTriggered (trs : Array TriggeredAbility) :
    staticAffectsAnyL6 (infinityStatic (.grantTriggered trs)) = !trs.isEmpty := by
  dsimp only [staticAffectsAnyL6]; rw [modAnyLeaf.eq_def]

theorem staticAffectsAnyL6_infinity_grantActivated (abs : Array ActivatedAbility) :
    staticAffectsAnyL6 (infinityStatic (.grantActivated abs)) = !abs.isEmpty := by
  dsimp only [staticAffectsAnyL6]; rw [modAnyLeaf.eq_def]

theorem staticAffectsAnyL6_infinity_grantStatic (sas : Array StaticAbility) :
    staticAffectsAnyL6 (infinityStatic (.grantStatic sas)) = !sas.isEmpty := by
  dsimp only [staticAffectsAnyL6]; rw [modAnyLeaf.eq_def]

theorem staticAffectsKeywordsL6_infinity_grantKeywords (ks : Array KeywordAbility) (keep : Bool) :
    staticAffectsKeywordsL6 (infinityStatic (.grantKeywords ks keep)) = !ks.isEmpty := by
  dsimp only [staticAffectsKeywordsL6]; rw [modAnyLeaf.eq_def]

theorem staticAffectsKeywordsL6_infinity_grantTriggered (trs : Array TriggeredAbility) :
    staticAffectsKeywordsL6 (infinityStatic (.grantTriggered trs)) = false := by
  dsimp only [staticAffectsKeywordsL6]; rw [modAnyLeaf.eq_def]

theorem staticAffectsKeywordsL6_infinity_grantActivated (abs : Array ActivatedAbility) :
    staticAffectsKeywordsL6 (infinityStatic (.grantActivated abs)) = abs.any (·.isEquip) := by
  dsimp only [staticAffectsKeywordsL6]; rw [modAnyLeaf.eq_def]

theorem staticAffectsKeywordsL6_infinity_grantStatic (sas : Array StaticAbility) :
    staticAffectsKeywordsL6 (infinityStatic (.grantStatic sas)) = !sas.isEmpty := by
  dsimp only [staticAffectsKeywordsL6]; rw [modAnyLeaf.eq_def]

theorem staticGrantsOrStripsStatic_infinity_grantKeywords (ks : Array KeywordAbility) (keep : Bool) :
    staticGrantsOrStripsStatic (infinityStatic (.grantKeywords ks keep)) = false := by
  dsimp only [staticGrantsOrStripsStatic]; rw [modAnyLeaf.eq_def]

theorem staticGrantsOrStripsStatic_infinity_grantTriggered (trs : Array TriggeredAbility) :
    staticGrantsOrStripsStatic (infinityStatic (.grantTriggered trs)) = false := by
  dsimp only [staticGrantsOrStripsStatic]; rw [modAnyLeaf.eq_def]

theorem staticGrantsOrStripsStatic_infinity_grantActivated (abs : Array ActivatedAbility) :
    staticGrantsOrStripsStatic (infinityStatic (.grantActivated abs)) = false := by
  dsimp only [staticGrantsOrStripsStatic]; rw [modAnyLeaf.eq_def]

theorem staticGrantsOrStripsStatic_infinity_grantStatic (sas : Array StaticAbility) :
    staticGrantsOrStripsStatic (infinityStatic (.grantStatic sas)) = !sas.isEmpty := by
  dsimp only [staticGrantsOrStripsStatic]; rw [modAnyLeaf.eq_def]

/-! ### 3. CR 702.186b / CR 701.64b / CR 110.1 / CR 604.2 / CR 702.26b — Scope & Condition Evaluation -/

/-- CR 702.186b / CR 110.1 / CR 604.2 / CR 702.26b: `matchesStaticScopeCore` for
`StaticAbility.scopeSelf` evaluates exactly to `target.id == src.id && target.isOnBattlefield`. -/
theorem matchesStaticScopeCore_scopeSelf (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (colorOf : GameObject → ColorSet)
    (ptOf? : Option (GameObject → Int × Int))
    (kwOf? : Option (GameObject → Array KeywordAbility))
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool))
    (hasNoAbilities? : Option (Game → GameObject → Bool))
    (hasManaAbility? : Option (Game → GameObject → Bool)) :
    g.matchesStaticScopeCore src srcCtrl target StaticAbility.scopeSelf colorOf
      ptOf? kwOf? hasKwExtra? hasNoAbilities? hasManaAbility? =
      (target.id == src.id && target.isOnBattlefield) := by
  unfold matchesStaticScopeCore
  have his : StaticAbility.isScopeSelf StaticAbility.scopeSelf = true := rfl
  rw [his]
  simp only [↓reduceIte]
  unfold GameObject.isOnBattlefield StaticAbility.scopeSelf ZoneSetSpec.battlefield
  dsimp only
  rw [array_contains_battlefield, ← zone_beq_battlefield]
  cases hzb : (target.zone == .battlefield) <;> cases target.status.phasedOut <;> simp [zone_bne, hzb]

/-- CR 702.186b / CR 110.1 / CR 604.2 / CR 702.26b: `matchesStaticScopeL5` for
`StaticAbility.scopeSelf` holds iff `target.id = src.id` and `target.isOnBattlefield = true`. -/
theorem matchesStaticScopeL5_scopeSelf_iff (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject)
    (ptOf? : Option (GameObject → Int × Int))
    (kwOf? : Option (GameObject → Array KeywordAbility))
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool))
    (hasNoAbilities? : Option (Game → GameObject → Bool))
    (hasManaAbility? : Option (Game → GameObject → Bool)) :
    g.matchesStaticScopeL5 src srcCtrl target StaticAbility.scopeSelf
      ptOf? kwOf? hasKwExtra? hasNoAbilities? hasManaAbility? = true ↔
      target.id = src.id ∧ target.isOnBattlefield = true := by
  unfold matchesStaticScopeL5
  rw [matchesStaticScopeCore_scopeSelf]
  simp [Bool.and_eq_true, objectId_beq_iff_inf]

/-- CR 702.186b: On a phased-in battlefield permanent `o`, `StaticAbility.scopeSelf` matches `o`. -/
theorem matchesStaticScopeL5_scopeSelf_self (g : Game) (o : GameObject) (oCtrl : PlayerId)
    (hbf : o.isOnBattlefield = true)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) :
    g.matchesStaticScopeL5 o oCtrl o StaticAbility.scopeSelf
      ptOf? kwOf? hasKwExtra? hasNoAbilities? hasManaAbility? = true :=
  (matchesStaticScopeL5_scopeSelf_iff g o oCtrl o ptOf? kwOf? hasKwExtra? hasNoAbilities?
    hasManaAbility?).mpr ⟨rfl, hbf⟩

/-- CR 702.186b: `StaticAbility.scopeSelf` never matches a distinct object (`target.id ≠ src.id`). -/
theorem matchesStaticScopeL5_scopeSelf_other (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (hne : target.id ≠ src.id)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) :
    g.matchesStaticScopeL5 src srcCtrl target StaticAbility.scopeSelf
      ptOf? kwOf? hasKwExtra? hasNoAbilities? hasManaAbility? = false := by
  cases h : g.matchesStaticScopeL5 src srcCtrl target StaticAbility.scopeSelf
      ptOf? kwOf? hasKwExtra? hasNoAbilities? hasManaAbility? with
  | false => rfl
  | true =>
    have ⟨heq, _⟩ := (matchesStaticScopeL5_scopeSelf_iff g src srcCtrl target
      ptOf? kwOf? hasKwExtra? hasNoAbilities? hasManaAbility?).mp h
    exact absurd heq hne

/-- CR 702.186b / CR 110.1 / CR 702.26b: `StaticAbility.scopeSelf` never matches a non-battlefield
or phased-out object (`target.isOnBattlefield = false`). -/
theorem matchesStaticScopeL5_scopeSelf_notOnBattlefield (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (target : GameObject) (hnonBf : target.isOnBattlefield = false)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (hasNoAbilities? : Option (Game → GameObject → Bool) := none)
    (hasManaAbility? : Option (Game → GameObject → Bool) := none) :
    g.matchesStaticScopeL5 src srcCtrl target StaticAbility.scopeSelf
      ptOf? kwOf? hasKwExtra? hasNoAbilities? hasManaAbility? = false := by
  cases h : g.matchesStaticScopeL5 src srcCtrl target StaticAbility.scopeSelf
      ptOf? kwOf? hasKwExtra? hasNoAbilities? hasManaAbility? with
  | false => rfl
  | true =>
    have ⟨_, hbf⟩ := (matchesStaticScopeL5_scopeSelf_iff g src srcCtrl target
      ptOf? kwOf? hasKwExtra? hasNoAbilities? hasManaAbility?).mp h
    rw [hnonBf] at hbf
    exact Bool.noConfusion hbf

/-- CR 702.186b / CR 701.64b: `evalStaticCondCore` evaluates
`TriggeredAbility.condSourceHarnessed` directly to `src.status.harnessed`. -/
theorem evalStaticCondCore_condSourceHarnessed (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (colorOf : GameObject → ColorSet)
    (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int))
    (kwOf? : Option (GameObject → Array KeywordAbility))
    (triggerSubject? : Option GameObject)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool))
    (eventIdx? : Option Nat)
    (hasNoAbilities? : Option (Game → GameObject → Bool))
    (hasManaAbility? : Option (Game → GameObject → Bool)) :
    g.evalStaticCondCore src srcCtrl TriggeredAbility.condSourceHarnessed colorOf
      ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility? =
      src.status.harnessed := by
  unfold evalStaticCondCore
  exact EvalExpr.evalConditionWith_condSourceHarnessed_live _ g _ src rfl

/-- CR 702.186b / CR 701.64b: `evalStaticCondL5` evaluates
`TriggeredAbility.condSourceHarnessed` directly to `src.status.harnessed`. -/
theorem evalStaticCondL5_condSourceHarnessed (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int))
    (kwOf? : Option (GameObject → Array KeywordAbility))
    (triggerSubject? : Option GameObject)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool))
    (eventIdx? : Option Nat)
    (hasNoAbilities? : Option (Game → GameObject → Bool))
    (hasManaAbility? : Option (Game → GameObject → Bool)) :
    g.evalStaticCondL5 src srcCtrl TriggeredAbility.condSourceHarnessed
      ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility? =
      src.status.harnessed :=
  evalStaticCondCore_condSourceHarnessed g src srcCtrl g.colors
    ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx? hasNoAbilities? hasManaAbility?

/-! ### 4. CR 702.186a–b / CR 110.1 / CR 113.6 / CR 604.2 / CR 613.1f — Layer-6 Extraction -/

/-- CR 702.186b / CR 701.64b / CR 110.1 / CR 113.6:
`extractNonBattlefieldSelfL6` unconditionally returns `none` for `infinityStatic mod` in every
non-battlefield zone (hand, graveyard, exile, library, stack, and command-zone emblems),
regardless of `o.status.harnessed` or `o.status.faceDown`. Unlike `Max speed —` (CR 702.178b),
`∞ — [Ability]` never functions off the battlefield. -/
theorem extractNonBattlefieldSelfL6_infinity_none (g : Game) (o : GameObject) (oCtrl : PlayerId)
    (mod : ContinuousModification) (mode : Layer6Mode := .full)
    (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) :
    g.extractNonBattlefieldSelfL6 o oCtrl (infinityStatic mod) mode trackKw
      peerKwOf? peerHasKwExtra? = none := by
  unfold extractNonBattlefieldSelfL6
  cases o.status.faceDown <;> rfl

/-- CR 702.186b: `extractContinuousL6` for `infinityStatic mod` returns `none` for any other
object (`target.id ≠ src.id`)—an Infinity static ability grants abilities only to itself. -/
theorem extractContinuousL6_infinity_other_none (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (mod : ContinuousModification)
    (hne : target.id ≠ src.id)
    (mode : Layer6Mode := .full) (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false) :
    g.extractContinuousL6 src srcCtrl target (infinityStatic mod) mode trackKw
      peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy = none := by
  unfold extractContinuousL6
  have his : StaticAbility.isScopeSelf StaticAbility.scopeSelf = true := rfl
  have hsc := matchesStaticScopeL5_scopeSelf_other g src srcCtrl target hne none peerKwOf? peerHasKwExtra?
  simp [his, hsc]

/-- CR 702.186b / CR 110.1 / CR 113.6 / CR 604.2 / CR 702.26b: `extractContinuousL6` for
`infinityStatic mod` returns `none` whenever `target` is not phased in on the battlefield
(non-battlefield zones or phased-out permanents). -/
theorem extractContinuousL6_infinity_notOnBattlefield_none (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (target : GameObject) (mod : ContinuousModification)
    (hnonBf : target.isOnBattlefield = false)
    (mode : Layer6Mode := .full) (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false) :
    g.extractContinuousL6 src srcCtrl target (infinityStatic mod) mode trackKw
      peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy = none := by
  unfold extractContinuousL6
  have his : StaticAbility.isScopeSelf StaticAbility.scopeSelf = true := rfl
  have hsc := matchesStaticScopeL5_scopeSelf_notOnBattlefield g src srcCtrl target hnonBf
    none peerKwOf? peerHasKwExtra?
  simp [his, hsc]

/-- CR 702.186b / CR 701.64b: `extractContinuousL6` for `infinityStatic mod` returns `none`
whenever `src` is not harnessed (`src.status.harnessed = false`), matching the official ruling
that an unharnessed Infinity permanent does not have its `∞` ability. -/
theorem extractContinuousL6_infinity_unharnessed_none (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (target : GameObject) (mod : ContinuousModification)
    (hunhar : src.status.harnessed = false)
    (mode : Layer6Mode := .full) (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false) :
    g.extractContinuousL6 src srcCtrl target (infinityStatic mod) mode trackKw
      peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy = none := by
  unfold extractContinuousL6
  have his : StaticAbility.isScopeSelf StaticAbility.scopeSelf = true := rfl
  simp only [his, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  cases hsc : g.matchesStaticScopeL5 src srcCtrl target StaticAbility.scopeSelf
      none peerKwOf? peerHasKwExtra? with
  | false => rfl
  | true =>
    have hcond : g.evalStaticCondL5 src srcCtrl TriggeredAbility.condSourceHarnessed
        (fun _ => true) none peerKwOf? none peerHasKwExtra? = false := by
      rw [evalStaticCondL5_condSourceHarnessed, hunhar]
    simp only [Option.any_some, Option.all_some, condMentionsKeyword_condSourceHarnessed, hcond,
      Bool.false_or, Bool.not_false, ↓reduceIte]

/-- CR 702.186b / CR 701.64b: Whenever `extractContinuousL6` produces a `Layer6Delta` for
`infinityStatic mod`, the target must be `src` itself, phased in on the battlefield, and
harnessed (`target.id = src.id ∧ target.isOnBattlefield = true ∧ src.status.harnessed = true`). -/
theorem extractContinuousL6_infinity_some_implies (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (target : GameObject) (mod : ContinuousModification)
    (mode : Layer6Mode) (trackKw : Bool)
    (peerKwOf? : Option (GameObject → Array KeywordAbility))
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool))
    (d : Layer6Delta)
    (hsome : g.extractContinuousL6 src srcCtrl target (infinityStatic mod) mode trackKw
      peerKwOf? peerHasKwExtra? = some d) :
    target.id = src.id ∧ target.isOnBattlefield = true ∧ src.status.harnessed = true := by
  have hid : target.id = src.id :=
    Classical.byContradiction fun hne => by
      rw [extractContinuousL6_infinity_other_none g src srcCtrl target mod hne mode trackKw
        peerKwOf? peerHasKwExtra?] at hsome
      cases hsome
  have hbf : target.isOnBattlefield = true := by
    cases h : target.isOnBattlefield with
    | true => rfl
    | false =>
      rw [extractContinuousL6_infinity_notOnBattlefield_none g src srcCtrl target mod h mode
        trackKw peerKwOf? peerHasKwExtra?] at hsome
      cases hsome
  have hhar : src.status.harnessed = true := by
    cases h : src.status.harnessed with
    | true => rfl
    | false =>
      rw [extractContinuousL6_infinity_unharnessed_none g src srcCtrl target mod h mode
        trackKw peerKwOf? peerHasKwExtra?] at hsome
      cases hsome
  exact ⟨hid, hbf, hhar⟩

/-- CR 702.186b / CR 701.64b / CR 613.1f: Once `o` is harnessed (`o.status.harnessed = true`),
`extractContinuousL6` evaluates `infinityStatic mod` identically to an unconditional
`.continuous none StaticAbility.scopeSelf mod` static ability on `o` for every `mod`. -/
theorem extractContinuousL6_infinity_harnessed_eq_unconditional (g : Game) (o : GameObject)
    (oCtrl : PlayerId) (target : GameObject) (mod : ContinuousModification)
    (hhar : o.status.harnessed = true)
    (mode : Layer6Mode := .full) (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) :
    g.extractContinuousL6 o oCtrl target (infinityStatic mod) mode trackKw
      peerKwOf? peerHasKwExtra? =
      g.extractContinuousL6 o oCtrl target (.continuous none StaticAbility.scopeSelf mod)
        mode trackKw peerKwOf? peerHasKwExtra? := by
  unfold extractContinuousL6
  have his : StaticAbility.isScopeSelf StaticAbility.scopeSelf = true := rfl
  simp only [his, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
  cases hsc : g.matchesStaticScopeL5 o oCtrl target StaticAbility.scopeSelf
      none peerKwOf? peerHasKwExtra? with
  | false => rfl
  | true =>
    have hcond : g.evalStaticCondL5 o oCtrl TriggeredAbility.condSourceHarnessed
        (fun _ => true) none peerKwOf? none peerHasKwExtra? = true := by
      rw [evalStaticCondL5_condSourceHarnessed, hhar]
    simp only [Option.any_some, Option.all_some, Option.any_none, Option.all_none,
      condMentionsKeyword_condSourceHarnessed, hcond,
      Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem flatten_grantKeywords (ks : Array KeywordAbility) (keep : Bool) :
    (ContinuousModification.grantKeywords ks keep).flatten = #[.grantKeywords ks keep] := by
  rw [ContinuousModification.flatten.eq_def]

private theorem flatten_grantTriggered (trs : Array TriggeredAbility) :
    (ContinuousModification.grantTriggered trs).flatten = #[.grantTriggered trs] := by
  rw [ContinuousModification.flatten.eq_def]

private theorem flatten_grantStatic (sas : Array StaticAbility) :
    (ContinuousModification.grantStatic sas).flatten = #[.grantStatic sas] := by
  rw [ContinuousModification.flatten.eq_def]

private theorem flatten_grantActivated (abs : Array ActivatedAbility) :
    (ContinuousModification.grantActivated abs).flatten = #[.grantActivated abs] := by
  rw [ContinuousModification.flatten.eq_def]

private theorem flatten_all_act_trig (ab : ActivatedAbility) (trs : Array TriggeredAbility) :
    (ContinuousModification.all #[.grantActivated #[ab], .grantTriggered trs]).flatten =
      #[.grantActivated #[ab], .grantTriggered trs] := by
  rw [ContinuousModification.flatten.eq_def]
  simp only [Array.attach, Array.attachWith]
  change (#[] ++ (ContinuousModification.grantActivated #[ab]).flatten) ++
      (ContinuousModification.grantTriggered trs).flatten = _
  rw [flatten_grantActivated, flatten_grantTriggered]
  rfl

/-- Helper: unfolding `extractContinuousL6` on a harnessed battlefield permanent `o` for
`infinityStatic mod`. -/
private theorem extractContinuousL6_infinity_harnessed_self_core (g : Game) (o : GameObject)
    (oCtrl : PlayerId) (mod : ContinuousModification)
    (hbf : o.isOnBattlefield = true) (hhar : o.status.harnessed = true)
    (mode : Layer6Mode) (trackKw : Bool)
    (peerKwOf? : Option (GameObject → Array KeywordAbility))
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool))
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false) :
    g.extractContinuousL6 o oCtrl o (infinityStatic mod) mode trackKw peerKwOf? peerHasKwExtra?
      peerLoyaltyActsOf? skipLoyaltyCopy =
      let isFull := mode == .full
      let d := mod.flatten.foldl (fun (acc : Layer6Delta) m =>
        match m with
        | .loseAllAbilities => { acc with rem := .all }
        | .loseKeywords ks =>
          if !trackKw || ks.isEmpty then acc
          else
            let nextRem : AbilityRemoval :=
              match acc.rem with
              | .all => .all
              | .none =>
                if ks == #[Keyword.indestructible] then .loseIndestructible
                else .loseKeywords ks
              | .loseIndestructible =>
                if ks == #[Keyword.indestructible] then .loseIndestructible
                else .loseKeywords (#[Keyword.indestructible] ++ ks)
              | .loseKeywords prev => .loseKeywords (prev ++ ks)
            { acc with rem := nextRem }
        | .grantKeywords ks keepSourceAura =>
          if !trackKw then acc
          else
            let srcCmdId? : Option ColorSet :=
              (g.findPlayer? oCtrl).bind fun pl =>
                if pl.hasCommander then some pl.commanderColorIdentity else none
            let effKs := resolveProtectionKeywords o ks (dropUnchosen := true) (cmdId? := srcCmdId?)
            if effKs.isEmpty then acc
            else
              let keep? :=
                if keepSourceAura then
                  let protKs := effKs.filter fun | .protection _ => true | _ => false
                  if protKs.isEmpty then acc.keepProtSrc?
                  else some (o.id, protKs)
                else acc.keepProtSrc?
              { acc with addKw := KeywordAbility.merge acc.addKw effKs, keepProtSrc? := keep? }
        | .grantEmbalmEqualManaCost =>
          if !trackKw then acc
          else
            let mc := (g.copiableValues o).manaCost
            if mc.symbols.isEmpty then acc
            else
              let kw := KeywordAbility.embalm (CostSpec.ofMana mc)
              { acc with addKw := KeywordAbility.merge acc.addKw #[kw] }
        | .grantScavengeEqualManaCost =>
          if !trackKw then acc
          else
            let mc := (g.copiableValues o).manaCost
            if mc.symbols.isEmpty then acc
            else
              let scavengeMc :=
                if mc.containsX then
                  let sub := mc.substituteX 0
                  if sub.symbols.isEmpty then ManaCost.zero else sub
                else mc
              let kw := KeywordAbility.scavenge (CostSpec.ofMana scavengeMc)
              { acc with addKw := KeywordAbility.merge acc.addKw #[kw] }
        | .grantEncoreEqualManaValue =>
          if !trackKw then acc
          else
            let mv := (g.copiableValues o).manaValue
            let encoreMc := if mv == 0 then ManaCost.zero else ManaCost.ofGeneric mv
            let kw := KeywordAbility.encore (CostSpec.ofMana encoreMc)
            { acc with addKw := KeywordAbility.merge acc.addKw #[kw] }
        | .grantEncoreEqualManaCost =>
          if !trackKw then acc
          else
            let mc := (g.copiableValues o).manaCost
            if mc.symbols.isEmpty then acc
            else
              let kw := KeywordAbility.encore (CostSpec.ofMana mc)
              { acc with addKw := KeywordAbility.merge acc.addKw #[kw] }
        | .grantStatic sas =>
          if sas.isEmpty then acc
          else { acc with addStatics := acc.addStatics ++ sas }
        | .grantTriggered trs =>
          if !isFull || trs.isEmpty then acc
          else { acc with addTriggers := acc.addTriggers ++ trs }
        | .grantActivated abs =>
          if abs.isEmpty || (!isFull && !trackKw) then acc
          else if !isFull then
            let eqAbs := abs.filter (·.isEquip)
            if eqAbs.isEmpty then acc
            else { acc with addActivated := acc.addActivated ++ eqAbs }
          else
            let (mAdd, lAdd) := abs.foldl (fun (ms, lt) act =>
              match act.manaProduction? with
              | some mp =>
                match mp.spec with
                | .oneOf .anyColor (.const 1) => (ms ++ anyColorMana, lt)
                | .oneOf (.explicit ts) (.const 1) => (ms ++ ts, lt)
                | .sequence items =>
                  let fixedTs := items.filterMap fun (t, v) =>
                    match v with | .const 1 => some t | _ => none
                  (ms ++ fixedTs, lt)
                | _ => (ms, lt)
              | none => (ms, lt)) (#[], false)
            { acc with
              addActivated := acc.addActivated ++ abs
              addMana := acc.addMana ++ mAdd
              addLantern := acc.addLantern || lAdd }
        | .copyActivatedFrom filter includeTriggered loyaltyOnly excludeMana spendAnyColor =>
          let usePeerLayered := loyaltyOnly || (!includeTriggered && (excludeMana || filter.zones == .battlefield))
          if (skipLoyaltyCopy && usePeerLayered) || (usePeerLayered && !isFull) ||
              !o.isOnBattlefield || (!isFull && !trackKw) then acc
          else
            let objs := g.evalStaticObjsL5 o oCtrl filter.toExpr (fun _ => true) none peerKwOf? none peerHasKwExtra?
            let (copiedAct, copiedMana, copiedTrig, copiedTrigKw) := objs.foldl
              (fun (aAct, aMana, aTrig, aKw) card =>
                if loyaltyOnly then
                  let acts :=
                    match (if card.isOnBattlefield then peerLoyaltyActsOf? else none) with
                    | some peerFn => (peerFn card).filter (·.isLoyaltyAbility)
                    | none => (g.baseCard card).allActivatedAbilities.filter (·.isLoyaltyAbility)
                  (aAct ++ acts, aMana, aTrig, aKw)
                else if !includeTriggered && (excludeMana || filter.zones == .battlefield) then
                  let rawActs :=
                    match (if card.isOnBattlefield then peerLoyaltyActsOf? else none) with
                    | some peerFn => peerFn card
                    | none => (g.baseCard card).allActivatedAbilities
                  let acts := if excludeMana then rawActs.filter (!·.isManaAbility) else rawActs
                  let aMana' :=
                    if !isFull || excludeMana then aMana
                    else
                      acts.foldl (fun ms act =>
                        if act.cost.items != #[.tapSelf] then ms
                        else
                          match act.manaProduction? with
                          | some mp =>
                            match mp.spec with
                            | .oneOf .anyColor (.const 1) => ms ++ anyColorMana
                            | .oneOf (.explicit ts) (.const 1) => ms ++ ts
                            | .sequence items =>
                              let fixedTs := items.filterMap fun (t, v) =>
                                match v with | .const 1 => some t | _ => none
                              ms ++ fixedTs
                            | _ => ms
                          | none => ms) aMana
                  (aAct ++ acts, aMana', aTrig, aKw)
                else
                  let bc := g.baseCard card
                  let baseActs0 := bc.allActivatedAbilities
                  let baseActs :=
                    if excludeMana then baseActs0.filter (!·.isManaAbility) else baseActs0
                  let intrinsicLandMana : Array ActivatedAbility :=
                    if excludeMana then #[]
                    else
                      bc.subtypes.filterMap fun sub =>
                        sub.basicLandManaColor?.map ActivatedAbility.intrinsicBasicLandMana
                  let acts := baseActs ++ intrinsicLandMana.filter fun ab => !baseActs.contains ab
                  let aAct' := aAct ++ (if isFull then acts else acts.filter (·.isEquip))
                  let aMana' :=
                    if !isFull || excludeMana then aMana
                    else
                      acts.foldl (fun ms act =>
                        if act.cost.items != #[.tapSelf] then ms
                        else
                          match act.manaProduction? with
                          | some mp =>
                            match mp.spec with
                            | .oneOf .anyColor (.const 1) => ms ++ anyColorMana
                            | .oneOf (.explicit ts) (.const 1) => ms ++ ts
                            | .sequence items =>
                              let fixedTs := items.filterMap fun (t, v) =>
                                match v with | .const 1 => some t | _ => none
                              ms ++ fixedTs
                            | _ => ms
                          | none => ms) aMana
                  let aTrig' :=
                    if isFull && includeTriggered then
                      aTrig ++ bc.triggeredAbilities ++ expandedKeywordTriggers bc.keywords
                    else aTrig
                  let aKw' :=
                    if includeTriggered then
                      aKw ++ bc.keywords.filter (fun | .simple .prowess | .ward _ => true | _ => false)
                    else aKw
                  (aAct', aMana', aTrig', aKw')) (#[], #[], #[], #[])
            let copiedAct := copiedAct.map fun ab => { ab with spendManaAsAnyColor := spendAnyColor }
            let acc1 :=
              if copiedAct.isEmpty && copiedMana.isEmpty then acc
              else { acc with addActivated := acc.addActivated ++ copiedAct, addMana := acc.addMana ++ copiedMana }
            let acc2 := if copiedTrig.isEmpty then acc1 else { acc1 with addTriggers := acc1.addTriggers ++ copiedTrig }
            if copiedTrigKw.isEmpty then acc2 else { acc2 with addKw := KeywordAbility.merge acc2.addKw copiedTrigKw }
        | .copyActivatedFromExpr srcExpr onceEachTurn =>
          if !o.isOnBattlefield || (!isFull && !trackKw) then acc
          else
            let objs := g.evalStaticObjsL5 o oCtrl srcExpr (fun _ => true) none peerKwOf? none peerHasKwExtra?
            let (copiedAct, copiedMana) := objs.foldl
              (fun (aAct, aMana) card =>
                let bc := g.baseCard card
                let baseActs := bc.allActivatedAbilities
                let intrinsicLandMana : Array ActivatedAbility :=
                  bc.subtypes.filterMap fun sub =>
                    sub.basicLandManaColor?.map ActivatedAbility.intrinsicBasicLandMana
                let rawActs := baseActs ++ intrinsicLandMana.filter fun ab => !baseActs.contains ab
                let acts :=
                  if onceEachTurn then
                    rawActs.map fun ab => { ab with turnLimit? := some (min (ab.turnLimit?.getD 1) 1) }
                  else rawActs
                let aAct' := aAct ++ (if isFull then acts else acts.filter (·.isEquip))
                let aMana' :=
                  if !isFull || onceEachTurn then aMana
                  else
                    acts.foldl (fun ms act =>
                      if act.cost.items != #[.tapSelf] then ms
                      else
                        match act.manaProduction? with
                        | some mp =>
                          match mp.spec with
                          | .oneOf .anyColor (.const 1) => ms ++ anyColorMana
                          | .oneOf (.explicit ts) (.const 1) => ms ++ ts
                          | .sequence items =>
                            let fixedTs := items.filterMap fun (t, v) =>
                              match v with | .const 1 => some t | _ => none
                            ms ++ fixedTs
                          | _ => ms
                        | none => ms) aMana
                (aAct', aMana')) (#[], #[])
            if copiedAct.isEmpty && copiedMana.isEmpty then acc
            else { acc with addActivated := acc.addActivated ++ copiedAct, addMana := acc.addMana ++ copiedMana }
        | .setEnchantRestriction slot =>
          { acc with enchantRestrictionOverride? := some slot }
        | .shareKeywordsFrom srcExpr tags =>
          if !trackKw || tags.isEmpty then acc
          else
            let objs := g.evalStaticObjsL5 o oCtrl srcExpr (fun _ => true) none peerKwOf? none peerHasKwExtra?
            let shared : Array KeywordAbility := objs.foldl (fun kAcc card =>
              (g.baseCard card).keywords.foldl (fun a kw =>
                if tags.any kw.matchesTag then KeywordAbility.merge a #[kw] else a) kAcc) #[]
            if shared.isEmpty then acc
            else { acc with addKw := KeywordAbility.merge acc.addKw shared }
        | _ => acc) ({} : Layer6Delta)
      if d.isEmpty then none else some d := by
  unfold extractContinuousL6
  have his : StaticAbility.isScopeSelf StaticAbility.scopeSelf = true := rfl
  have hsc := matchesStaticScopeL5_scopeSelf_self g o oCtrl hbf none peerKwOf? peerHasKwExtra?
  have hcond : g.evalStaticCondL5 o oCtrl TriggeredAbility.condSourceHarnessed
      (fun _ => true) none peerKwOf? none peerHasKwExtra? = true := by
    rw [evalStaticCondL5_condSourceHarnessed, hhar]
  have hne : (o.id != o.id) = false := by
    simp [bne, objectId_beq_self_inf]
  conv =>
    lhs
    simp only [his, hsc, condMentionsKeyword_condSourceHarnessed, hcond, hne,
      Bool.true_or, Bool.or_true, Bool.and_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.any_some, Option.all_some, Option.isNone_some]
    dsimp only [StaticAbility.scopeSelf]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- CR 702.186a–b / CR 613.1f: On a harnessed battlefield permanent `o`,
`infinityStatic (.grantKeywords ks false)` extracts the exact resolved keyword delta when
`trackKw = true` and the merged keyword array is non-empty. -/
theorem extractContinuousL6_infinity_harnessed_grantKeywords (g : Game) (o : GameObject)
    (oCtrl : PlayerId) (ks : Array KeywordAbility)
    (hbf : o.isOnBattlefield = true) (hhar : o.status.harnessed = true)
    (mode : Layer6Mode := .full)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false)
    (hnonEmpty : (KeywordAbility.merge #[]
      (resolveProtectionKeywords o ks (dropUnchosen := true)
        (cmdId? := (g.findPlayer? oCtrl).bind fun pl =>
          if pl.hasCommander then some pl.commanderColorIdentity else none))).isEmpty = false) :
    g.extractContinuousL6 o oCtrl o (infinityStatic (.grantKeywords ks false)) mode true
      peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy =
      some ({ addKw := (KeywordAbility.merge #[]
        (resolveProtectionKeywords o ks (dropUnchosen := true)
          (cmdId? := (g.findPlayer? oCtrl).bind fun pl =>
            if pl.hasCommander then some pl.commanderColorIdentity else none))) } : Layer6Delta) := by
  rw [extractContinuousL6_infinity_harnessed_self_core g o oCtrl (.grantKeywords ks false)
    hbf hhar mode true peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy, flatten_grantKeywords]
  dsimp only
  rw [← Array.foldl_toList]
  dsimp only [List.foldl_cons, List.foldl_nil]
  have heffNe : (resolveProtectionKeywords o ks (dropUnchosen := true)
      (cmdId? := (g.findPlayer? oCtrl).bind fun pl =>
        if pl.hasCommander then some pl.commanderColorIdentity else none)).isEmpty = false := by
    cases h : (resolveProtectionKeywords o ks (dropUnchosen := true)
        (cmdId? := (g.findPlayer? oCtrl).bind fun pl =>
          if pl.hasCommander then some pl.commanderColorIdentity else none)).isEmpty with
    | false => rfl
    | true =>
      have hemp := Array.isEmpty_iff.mp h
      rw [hemp] at hnonEmpty
      simp [KeywordAbility.merge] at hnonEmpty
  simp [heffNe, Layer6Delta.isEmpty, hnonEmpty]

/-- CR 702.186a–b / CR 613.1f: Specialization for granting a single `SimpleKeyword` `sk`
(`"∞ — Flying"`, `"∞ — Vigilance"`, etc.): extracts `some { addKw := #[.simple sk] }` directly
in both `.full` and `.keywords` modes. -/
theorem extractContinuousL6_infinity_harnessed_grantSimpleKeyword (g : Game) (o : GameObject)
    (oCtrl : PlayerId) (sk : SimpleKeyword)
    (hbf : o.isOnBattlefield = true) (hhar : o.status.harnessed = true)
    (mode : Layer6Mode := .full)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false) :
    g.extractContinuousL6 o oCtrl o (infinityStatic (.grantKeywords #[.simple sk] false)) mode true
      peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy =
      some ({ addKw := #[.simple sk] } : Layer6Delta) := by
  have hres : resolveProtectionKeywords o #[.simple sk] (dropUnchosen := true)
      (cmdId? := (g.findPlayer? oCtrl).bind fun pl =>
        if pl.hasCommander then some pl.commanderColorIdentity else none) = #[.simple sk] := by
    unfold resolveProtectionKeywords
    simp
  have hmerge : KeywordAbility.merge #[] #[KeywordAbility.simple sk] = #[.simple sk] := by
    unfold KeywordAbility.merge KeywordAbility.add
    cases sk.isCumulative <;> simp
  have hne : (KeywordAbility.merge #[]
      (resolveProtectionKeywords o #[.simple sk] (dropUnchosen := true)
        (cmdId? := (g.findPlayer? oCtrl).bind fun pl =>
          if pl.hasCommander then some pl.commanderColorIdentity else none))).isEmpty = false := by
    rw [hres, hmerge]; rfl
  have h := extractContinuousL6_infinity_harnessed_grantKeywords g o oCtrl #[.simple sk]
    hbf hhar mode peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy hne
  rw [hres, hmerge] at h
  exact h

/-- CR 702.186a–b / CR 613.1f: On a harnessed battlefield permanent `o`,
`infinityStatic (.grantTriggered trs)` (the exact form of *The Soul Stone*, *The Mind Stone*,
and *The Terminus of Return*) extracts `some { addTriggers := trs }` in `.full` mode whenever
`trs` is non-empty. -/
theorem extractContinuousL6_infinity_harnessed_grantTriggered (g : Game) (o : GameObject)
    (oCtrl : PlayerId) (trs : Array TriggeredAbility) (hne : trs.isEmpty = false)
    (hbf : o.isOnBattlefield = true) (hhar : o.status.harnessed = true)
    (trackKw : Bool := true)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false) :
    g.extractContinuousL6 o oCtrl o (infinityStatic (.grantTriggered trs)) .full trackKw
      peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy =
      some ({ addTriggers := trs } : Layer6Delta) := by
  rw [extractContinuousL6_infinity_harnessed_self_core g o oCtrl (.grantTriggered trs)
    hbf hhar .full trackKw peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy, flatten_grantTriggered]
  dsimp only
  rw [← Array.foldl_toList]
  have hne' := array_ne_empty_of_isEmpty_false hne
  simp [hne', Layer6Delta.isEmpty]

/-- CR 702.186a–b / CR 613.1f: On a harnessed battlefield permanent `o`,
`infinityStatic (.grantStatic sas)` extracts `some { addStatics := sas }` across ALL Layer-6
modes (`.full`, `.keywords`, `.statics`) whenever `sas` is non-empty. -/
theorem extractContinuousL6_infinity_harnessed_grantStatic (g : Game) (o : GameObject)
    (oCtrl : PlayerId) (sas : Array StaticAbility) (hne : sas.isEmpty = false)
    (hbf : o.isOnBattlefield = true) (hhar : o.status.harnessed = true)
    (mode : Layer6Mode := .full) (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false) :
    g.extractContinuousL6 o oCtrl o (infinityStatic (.grantStatic sas)) mode trackKw
      peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy =
      some ({ addStatics := sas } : Layer6Delta) := by
  rw [extractContinuousL6_infinity_harnessed_self_core g o oCtrl (.grantStatic sas)
    hbf hhar mode trackKw peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy, flatten_grantStatic]
  dsimp only
  rw [← Array.foldl_toList]
  have hne' := array_ne_empty_of_isEmpty_false hne
  simp [hne', Layer6Delta.isEmpty]

/-- CR 702.186a–b / CR 613.1f: On a harnessed battlefield permanent `o`,
`infinityStatic (.grantActivated abs)` in `.full` mode extracts `some d` with
`d.addActivated = abs` (plus any granted mana production), `d.rem = .none`, and
`d.kwDepCheck? = none` whenever `abs` is non-empty. -/
theorem extractContinuousL6_infinity_harnessed_grantActivated (g : Game) (o : GameObject)
    (oCtrl : PlayerId) (abs : Array ActivatedAbility) (hne : abs.isEmpty = false)
    (hbf : o.isOnBattlefield = true) (hhar : o.status.harnessed = true)
    (trackKw : Bool := true)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) :
    ∃ d : Layer6Delta,
      g.extractContinuousL6 o oCtrl o (infinityStatic (.grantActivated abs)) .full trackKw
        peerKwOf? peerHasKwExtra? = some d ∧
      d.addActivated = abs ∧ d.rem = .none ∧ d.kwDepCheck? = none ∧
      d.addKw = #[] ∧ d.addStatics = #[] ∧ d.addTriggers = #[] ∧ d.grantorId? = none := by
  rw [extractContinuousL6_infinity_harnessed_self_core g o oCtrl (.grantActivated abs)
    hbf hhar .full trackKw peerKwOf? peerHasKwExtra?, flatten_grantActivated]
  dsimp only
  rw [← Array.foldl_toList]
  dsimp only [List.foldl_cons, List.foldl_nil]
  simp only [l6mode_beq_full_full, Bool.not_true, Bool.false_and, Bool.or_false, hne,
    Bool.false_eq_true, ↓reduceIte, Array.empty_append, Bool.false_or]
  let res := abs.foldl (fun (ms, lt) act =>
    match act.manaProduction? with
    | some mp =>
      match mp.spec with
      | .oneOf .anyColor (.const 1) => (ms ++ anyColorMana, lt)
      | .oneOf (.explicit ts) (.const 1) => (ms ++ ts, lt)
      | .sequence items =>
        let fixedTs := items.filterMap fun (t, v) =>
          match v with | .const 1 => some t | _ => none
        (ms ++ fixedTs, lt)
      | _ => (ms, lt)
    | none => (ms, lt)) (#[], false)
  refine ⟨({ addActivated := abs, addMana := res.1, addLantern := res.2 } : Layer6Delta),
    ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hne' := array_ne_empty_of_isEmpty_false hne
  simp [Layer6Delta.isEmpty, hne', res]

/-- CR 702.186a–b / CR 605.1a / CR 613.1f: On a harnessed battlefield permanent `o`,
`infinityStatic (.grantActivated #[ab])` for a non-mana activated ability (`ab.manaProduction? = none`)
extracts `some { addActivated := #[ab] }` directly. -/
theorem extractContinuousL6_infinity_harnessed_grantActivated_nonMana (g : Game) (o : GameObject)
    (oCtrl : PlayerId) (ab : ActivatedAbility) (hnoMana : ab.manaProduction? = none)
    (hbf : o.isOnBattlefield = true) (hhar : o.status.harnessed = true)
    (trackKw : Bool := true)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false) :
    g.extractContinuousL6 o oCtrl o (infinityStatic (.grantActivated #[ab])) .full trackKw
      peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy =
      some ({ addActivated := #[ab] } : Layer6Delta) := by
  rw [extractContinuousL6_infinity_harnessed_self_core g o oCtrl (.grantActivated #[ab])
    hbf hhar .full trackKw peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy, flatten_grantActivated]
  dsimp only
  rw [← Array.foldl_toList]
  simp [hnoMana, Layer6Delta.isEmpty]

/-- CR 702.186a–b / CR 605.1a / CR 613.1f: On a harnessed battlefield permanent `o`,
`infinityStatic (.grantActivated #[ActivatedAbility.manaAbility (.fixed #[mt])])` extracts
both `addActivated := #[...]` and `addMana := #[mt]` in `.full` mode. -/
theorem extractContinuousL6_infinity_harnessed_grantActivated_fixedMana (g : Game) (o : GameObject)
    (oCtrl : PlayerId) (mt : ManaType)
    (hbf : o.isOnBattlefield = true) (hhar : o.status.harnessed = true)
    (trackKw : Bool := true)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false) :
    let ab := ActivatedAbility.manaAbility (.fixed #[mt])
    g.extractContinuousL6 o oCtrl o (infinityStatic (.grantActivated #[ab])) .full trackKw
      peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy =
      some ({ addActivated := #[ab], addMana := #[mt] } : Layer6Delta) := by
  intro ab
  rw [extractContinuousL6_infinity_harnessed_self_core g o oCtrl (.grantActivated #[ab])
    hbf hhar .full trackKw peerKwOf? peerHasKwExtra? peerLoyaltyActsOf? skipLoyaltyCopy, flatten_grantActivated]
  dsimp only
  rw [← Array.foldl_toList]
  have hmp : ab.manaProduction? = some { spec := .sequence #[(mt, .const 1)] } := by
    simp only [ab, ActivatedAbility.manaAbility, ManaSpec.fixed, ActivatedAbility.manaProduction?,
      Effect.manaProduction?]
    rw [Instruction.manaProduction?.eq_def]
    simp
  have hfold : (#[ab].foldl (fun (ms, lt) act =>
      match act.manaProduction? with
      | some mp =>
        match mp.spec with
        | .oneOf .anyColor (.const 1) => (ms ++ anyColorMana, lt)
        | .oneOf (.explicit ts) (.const 1) => (ms ++ ts, lt)
        | .sequence items =>
          let fixedTs := items.filterMap fun (t, v) =>
            match v with | .const 1 => some t | _ => none
          (ms ++ fixedTs, lt)
        | _ => (ms, lt)
      | none => (ms, lt)) (#[], false)) = (#[mt], false) := by
    rw [← Array.foldl_toList]
    dsimp only [List.foldl_cons, List.foldl_nil]
    rw [hmp]
    rfl
  dsimp only [List.foldl_cons, List.foldl_nil]
  simp only [l6mode_beq_full_full, array_singleton_isEmpty, Bool.not_true, Bool.false_and,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, hfold, Array.empty_append]
  simp [Layer6Delta.isEmpty]

/-- CR 702.186a–b / CR 613.1f: On a harnessed battlefield permanent `o`, a compound
`infinityStatic (.all #[.grantActivated #[ab], .grantTriggered trs])` (such as `"∞ — {T}: Add ...
When that mana is spent ..."`) extracts both `addActivated = #[ab]` and `addTriggers = trs`
in `.full` mode. -/
theorem extractContinuousL6_infinity_harnessed_grantActivatedAndTriggered (g : Game)
    (o : GameObject) (oCtrl : PlayerId) (ab : ActivatedAbility) (trs : Array TriggeredAbility)
    (hbf : o.isOnBattlefield = true) (hhar : o.status.harnessed = true)
    (trackKw : Bool := true)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) :
    ∃ d : Layer6Delta,
      g.extractContinuousL6 o oCtrl o
        (infinityStatic (.all #[.grantActivated #[ab], .grantTriggered trs])) .full trackKw
        peerKwOf? peerHasKwExtra? = some d ∧
      d.addActivated = #[ab] ∧ d.addTriggers = trs ∧ d.rem = .none ∧ d.kwDepCheck? = none := by
  rw [extractContinuousL6_infinity_harnessed_self_core g o oCtrl
    (.all #[.grantActivated #[ab], .grantTriggered trs]) hbf hhar .full trackKw
    peerKwOf? peerHasKwExtra?, flatten_all_act_trig]
  dsimp only
  rw [← Array.foldl_toList]
  dsimp only [List.foldl_cons, List.foldl_nil]
  simp only [l6mode_beq_full_full, Bool.not_true, Bool.false_and, Bool.or_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, Array.empty_append]
  let res := #[ab].foldl (fun (ms, lt) act =>
    match act.manaProduction? with
    | some mp =>
      match mp.spec with
      | .oneOf .anyColor (.const 1) => (ms ++ anyColorMana, lt)
      | .oneOf (.explicit ts) (.const 1) => (ms ++ ts, lt)
      | .sequence items =>
        let fixedTs := items.filterMap fun (t, v) =>
          match v with | .const 1 => some t | _ => none
        (ms ++ fixedTs, lt)
      | _ => (ms, lt)
    | none => (ms, lt)) (#[], false)
  cases htr : trs.isEmpty with
  | true =>
    have hemp : trs = #[] := Array.isEmpty_iff.mp htr
    subst hemp
    refine ⟨({ addActivated := #[ab], addMana := res.1, addLantern := res.2 } : Layer6Delta),
      ?_, rfl, rfl, rfl, rfl⟩
    simp [Layer6Delta.isEmpty, res]
  | false =>
    refine ⟨({ addTriggers := trs, addActivated := #[ab], addMana := res.1, addLantern := res.2 } : Layer6Delta),
      ?_, rfl, rfl, rfl, rfl⟩
    simp [Layer6Delta.isEmpty, res]

/-! ### 5. CR 604.2 / CR 613.1f / CR 613.8 / CR 101.2 — Layer-6 Loop, Ability Removal & `cantHaveKeywords` -/

/-- Canonical Layer-6 unified entry produced for a permanent's own printed `∞ — [Ability]`
delta (`requiresRetainsBase = true`, `scope = .objects #[oid]`, `rem = .none`). -/
abbrev infinityL6Entry (idx : Nat) (oid : ObjectId) (isKwMode : Bool) (d : Layer6Delta) :
    Layer6UnifiedEntry :=
  { idx := idx
    scope := .objects #[oid]
    kwDepCheck? := none
    requiresRetainsBase := true
    requiresGrantedIdx? := none
    setsGrantedIdx := false
    rem := .none
    addKw := d.addKw
    addStaticsRaw := if !isKwMode then d.addStatics else #[]
    addTriggers := d.addTriggers
    addActivated := d.addActivated
    addMana := d.addMana
    addLantern := d.addLantern }

/-- CR 702.186a–b / CR 604.2 / CR 613.1f / CR 613.8: Any own-printed `∞ — [Ability]` Layer-6
entry (`requiresRetainsBase = true`) applies iff `cur.retainsBase = true`. -/
theorem layer6EntryApplies_infinity_iff (g : Game) (o : GameObject)
    (oIsCr : Bool) (l4Subs : Array CardSubtype) (cur : Layer6State)
    (idx : Nat) (isKwMode : Bool) (d : Layer6Delta) :
    layer6EntryApplies g o oIsCr l4Subs cur (infinityL6Entry idx o.id isKwMode d) =
      cur.retainsBase := by
  unfold layer6EntryApplies infinityL6Entry
  simp [objectId_beq_self_inf]

/-- CR 702.186a–b / CR 613.1f: Applying an `infinityL6Entry` grants its keywords,
triggered abilities, activated abilities, and (outside `.keywords` mode) static abilities
paired with `tsOf e`. -/
theorem applyLayer6Entry_infinity_grants (mode : Layer6Mode) (trackKw isKwMode isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (idx : Nat) (oid : ObjectId) (d : Layer6Delta) :
    let e := infinityL6Entry idx oid isKwMode d
    let res := applyLayer6Entry mode trackKw isOnBf tsOf cur e
    res.retainsBase = cur.retainsBase ∧
    res.kw = (if mode == .statics && !trackKw then cur.kw else KeywordAbility.merge cur.kw d.addKw) ∧
    res.triggers = (if mode == .full then cur.triggers ++ d.addTriggers else #[]) ∧
    res.activated = (if mode == .statics && !trackKw then cur.activated else cur.activated ++ d.addActivated) ∧
    res.staticsWithTs = (if mode == .keywords then #[]
      else if isKwMode || d.addStatics.isEmpty then cur.staticsWithTs
      else cur.staticsWithTs ++ d.addStatics.map (·, tsOf e)) := by
  intro e res
  unfold res applyLayer6Entry applyLayer6Removal
  dsimp only [e, infinityL6Entry]
  cases hst : d.addStatics.isEmpty with
  | true =>
    have hemp := Array.isEmpty_iff.mp hst
    cases mode <;> cases trackKw <;> cases isKwMode <;> simp [hemp]
  | false =>
    have hst' := array_ne_empty_of_isEmpty_false hst
    cases mode <;> cases trackKw <;> cases isKwMode <;> simp [hst']

/-- CR 702.186a–b / CR 604.2 / CR 613.1f / CR 613.8: When an `AbilityRemoval.all` entry precedes
an own-printed `infinityL6Entry` in `evalLayer6Loop` (`#[eRem, eInf]`), applying `eRem` clears
all abilities and sets `retainsBase = false`, disabling `eInf.requiresRetainsBase` (the same
CR 604.2 / CR 613.8 dependence as the reversed order)—leaving empty `kw`, `staticsWithTs`,
`triggers`, and `activated`. -/
theorem evalLayer6Loop_loseAll_before_infinity (g : Game) (o : GameObject)
    (oIsCr : Bool) (l4Subs : Array CardSubtype) (mode : Layer6Mode)
    (trackKw isKwMode isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (s : Layer6State) (idxRem idxInf : Nat) (hne : idxRem ≠ idxInf) (d : Layer6Delta) :
    let eRem : Layer6UnifiedEntry := { idx := idxRem, scope := .objects #[o.id], rem := .all }
    let eInf := infinityL6Entry idxInf o.id isKwMode d
    let res := evalLayer6Loop (layer6EntryApplies g o oIsCr l4Subs)
      (applyLayer6Entry mode trackKw isOnBf tsOf) 2 #[eRem, eInf] s
    res.retainsBase = false ∧ res.kw = #[] ∧ res.staticsWithTs = #[] ∧
    res.triggers = #[] ∧ res.activated = #[] := by
  intro eRem eInf res
  have hremApp : ∀ st, layer6EntryApplies g o oIsCr l4Subs st eRem = true := fun st => by
    simp [layer6EntryApplies, eRem, objectId_beq_self_inf]
  have hinfApp : ∀ st, layer6EntryApplies g o oIsCr l4Subs st eInf = st.retainsBase := fun st =>
    layer6EntryApplies_infinity_iff g o oIsCr l4Subs st idxInf isKwMode d
  have hremStep : ∀ st, applyLayer6Entry mode trackKw isOnBf tsOf st eRem =
      { strippedAllAbilities := true } := fun st => by
    unfold applyLayer6Entry applyLayer6Removal
    dsimp only [eRem]
    cases mode <;> cases trackKw <;> rfl
  have hneB' : (idxInf != idxRem) = true := bne_iff_ne.mpr hne.symm
  have hremFilt : (#[eRem, eInf].filter (fun e => e.idx != eRem.idx)) = #[eInf] := by
    simp [eRem, eInf, infinityL6Entry, hneB']
  have hfiltEmpty : (#[eInf].filter (fun e => layer6EntryApplies g o oIsCr l4Subs
      { strippedAllAbilities := true } e)) = #[] := by
    simp [hinfApp]
  cases hrb : s.retainsBase with
  | false =>
    have hfilt : (#[eRem, eInf].filter (fun e => layer6EntryApplies g o oIsCr l4Subs s e)) = #[eRem] := by
      simp [hremApp, hinfApp, hrb]
    have hsz1 : 0 < (#[eRem] : Array Layer6UnifiedEntry).size := by simp
    unfold res evalLayer6Loop
    simp only [hfilt, hsz1, ↓reduceDIte]
    have hchosen :
        (#[eRem].find? (fun a => !#[eRem].any (fun b =>
          a.idx != b.idx &&
            (layer6EntryApplies g o oIsCr l4Subs s a !=
              layer6EntryApplies g o oIsCr l4Subs
                (applyLayer6Entry mode trackKw isOnBf tsOf s b) a)))).getD (#[eRem][0]'hsz1) = eRem := by
      simp
    rw [hchosen, hremFilt, hremStep]
    unfold evalLayer6Loop
    rw [hfiltEmpty]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    have hfilt : (#[eRem, eInf].filter (fun e => layer6EntryApplies g o oIsCr l4Subs s e)) = #[eRem, eInf] := by
      simp [hremApp, hinfApp, hrb]
    have hsz2 : 0 < (#[eRem, eInf] : Array Layer6UnifiedEntry).size := by simp
    unfold res evalLayer6Loop
    simp only [hfilt, hsz2, ↓reduceDIte]
    have hchosen :
        (#[eRem, eInf].find? (fun a => !#[eRem, eInf].any (fun b =>
          a.idx != b.idx &&
            (layer6EntryApplies g o oIsCr l4Subs s a !=
              layer6EntryApplies g o oIsCr l4Subs
                (applyLayer6Entry mode trackKw isOnBf tsOf s b) a)))).getD (#[eRem, eInf][0]'hsz2) = eRem := by
      simp [hremApp]
    rw [hchosen, hremFilt, hremStep]
    unfold evalLayer6Loop
    rw [hfiltEmpty]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.186a–b / CR 604.2 / CR 613.1f / CR 613.8: Even when an own-printed `infinityL6Entry`
precedes an `AbilityRemoval.all` entry in timestamp order (`#[eInf, eRem]`), `eInf` depends on
`eRem` under CR 613.8 (because applying `eRem` sets `retainsBase = false`, disabling
`eInf.requiresRetainsBase` per CR 604.2), so `evalLayer6Loop` applies `eRem` first and suppresses
`eInf`—leaving empty `kw`, `staticsWithTs`, `triggers`, and `activated`. -/
theorem evalLayer6Loop_infinity_before_loseAll_dep (g : Game) (o : GameObject)
    (oIsCr : Bool) (l4Subs : Array CardSubtype) (mode : Layer6Mode)
    (trackKw isKwMode isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (s : Layer6State) (idxInf idxRem : Nat) (hne : idxInf ≠ idxRem) (d : Layer6Delta) :
    let eInf := infinityL6Entry idxInf o.id isKwMode d
    let eRem : Layer6UnifiedEntry := { idx := idxRem, scope := .objects #[o.id], rem := .all }
    let res := evalLayer6Loop (layer6EntryApplies g o oIsCr l4Subs)
      (applyLayer6Entry mode trackKw isOnBf tsOf) 2 #[eInf, eRem] s
    res.retainsBase = false ∧ res.kw = #[] ∧ res.staticsWithTs = #[] ∧
    res.triggers = #[] ∧ res.activated = #[] := by
  intro eInf eRem res
  have hremApp : ∀ st, layer6EntryApplies g o oIsCr l4Subs st eRem = true := fun st => by
    simp [layer6EntryApplies, eRem, objectId_beq_self_inf]
  have hinfApp : ∀ st, layer6EntryApplies g o oIsCr l4Subs st eInf = st.retainsBase := fun st =>
    layer6EntryApplies_infinity_iff g o oIsCr l4Subs st idxInf isKwMode d
  have hremStep : ∀ st, applyLayer6Entry mode trackKw isOnBf tsOf st eRem =
      { strippedAllAbilities := true } := fun st => by
    unfold applyLayer6Entry applyLayer6Removal
    dsimp only [eRem]
    cases mode <;> cases trackKw <;> rfl
  have hneB : (idxInf != idxRem) = true := bne_iff_ne.mpr hne
  have hremFilt : (#[eInf, eRem].filter (fun e => e.idx != eRem.idx)) = #[eInf] := by
    simp [eRem, eInf, infinityL6Entry, hneB]
  have hfiltEmpty : (#[eInf].filter (fun e => layer6EntryApplies g o oIsCr l4Subs
      { strippedAllAbilities := true } e)) = #[] := by
    simp [hinfApp]
  cases hrb : s.retainsBase with
  | false =>
    have hfilt : (#[eInf, eRem].filter (fun e => layer6EntryApplies g o oIsCr l4Subs s e)) = #[eRem] := by
      simp [hremApp, hinfApp, hrb]
    have hsz1 : 0 < (#[eRem] : Array Layer6UnifiedEntry).size := by simp
    unfold res evalLayer6Loop
    simp only [hfilt, hsz1, ↓reduceDIte]
    have hchosen :
        (#[eRem].find? (fun a => !#[eRem].any (fun b =>
          a.idx != b.idx &&
            (layer6EntryApplies g o oIsCr l4Subs s a !=
              layer6EntryApplies g o oIsCr l4Subs
                (applyLayer6Entry mode trackKw isOnBf tsOf s b) a)))).getD (#[eRem][0]'hsz1) = eRem := by
      simp
    rw [hchosen, hremFilt, hremStep]
    unfold evalLayer6Loop
    rw [hfiltEmpty]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    have hfilt : (#[eInf, eRem].filter (fun e => layer6EntryApplies g o oIsCr l4Subs s e)) = #[eInf, eRem] := by
      simp [hremApp, hinfApp, hrb]
    have hsz2 : 0 < (#[eInf, eRem] : Array Layer6UnifiedEntry).size := by simp
    unfold res evalLayer6Loop
    simp only [hfilt, hsz2, ↓reduceDIte]
    have hdepInfOnRem :
        (eInf.idx != eRem.idx &&
          (layer6EntryApplies g o oIsCr l4Subs s eInf !=
            layer6EntryApplies g o oIsCr l4Subs
              (applyLayer6Entry mode trackKw isOnBf tsOf s eRem) eInf)) = true := by
      rw [hinfApp s, hrb, hremStep s, hinfApp { strippedAllAbilities := true }]
      simp [eInf, eRem, hneB]
    have hchosen :
        (#[eInf, eRem].find? (fun a => !#[eInf, eRem].any (fun b =>
          a.idx != b.idx &&
            (layer6EntryApplies g o oIsCr l4Subs s a !=
              layer6EntryApplies g o oIsCr l4Subs
                (applyLayer6Entry mode trackKw isOnBf tsOf s b) a)))).getD (#[eInf, eRem][0]'hsz2) = eRem := by
      have h1 : (#[eInf, eRem].any (fun b =>
          eInf.idx != b.idx &&
            (layer6EntryApplies g o oIsCr l4Subs s eInf !=
              layer6EntryApplies g o oIsCr l4Subs
                (applyLayer6Entry mode trackKw isOnBf tsOf s b) eInf))) = true := by
        simp [hdepInfOnRem]
      have h2 : (#[eInf, eRem].any (fun b =>
          eRem.idx != b.idx &&
            (layer6EntryApplies g o oIsCr l4Subs s eRem !=
              layer6EntryApplies g o oIsCr l4Subs
                (applyLayer6Entry mode trackKw isOnBf tsOf s b) eRem))) = false := by
        simp [hremApp]
      have hfind : (#[eInf, eRem].find? (fun a => !#[eInf, eRem].any (fun b =>
          a.idx != b.idx &&
            (layer6EntryApplies g o oIsCr l4Subs s a !=
              layer6EntryApplies g o oIsCr l4Subs
                (applyLayer6Entry mode trackKw isOnBf tsOf s b) a)))) = some eRem := by
        rw [← Array.find?_toList]
        simp only [List.find?_cons, List.find?_nil, h1, h2]
        rfl
      rw [hfind]
      rfl
    rw [hchosen, hremFilt, hremStep]
    unfold evalLayer6Loop
    rw [hfiltEmpty]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CR 101.2 / CR 613.1f / CR 702.186b: When a `"can't have [keyword]"` rule forbids keyword
`.simple sk` on battlefield permanent `o`, `finalizeLayer6State` removes `.simple sk` from
`st.kw` while leaving `st.staticsWithTs` intact (so `∞ —` granted static abilities are
unaffected by keyword prohibitions). -/
theorem finalizeLayer6State_cantHave_strips_keyword_keeps_statics (g : Game) (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) (sk : SimpleKeyword)
    (hbf : o.isOnBattlefield = true)
    (hforb : KeywordAbility.simple sk ∈ cantHaveForbiddenKeywords g peerStaticsOf? o) :
    KeywordAbility.hasSimple
      (finalizeLayer6State g mode true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw sk = false ∧
    (finalizeLayer6State g mode true o bc oTcs intrinsicLandMana peerStaticsOf? st).staticsWithTs =
      st.staticsWithTs := by
  have hforbNe : (cantHaveForbiddenKeywords g peerStaticsOf? o).isEmpty = false := by
    cases h : (cantHaveForbiddenKeywords g peerStaticsOf? o).isEmpty with
    | false => rfl
    | true =>
      have hemp := Array.isEmpty_iff.mp h
      rw [hemp] at hforb
      simp at hforb
  unfold finalizeLayer6State
  dsimp only
  simp only [hbf, Bool.true_and, hforbNe, Bool.false_eq_true, ↓reduceIte]
  cases hemp : st.kw.isEmpty with
  | true =>
    have hkw0 : st.kw = #[] := Array.isEmpty_iff.mp hemp
    have hno : KeywordAbility.hasSimple st.kw sk = false := by
      rw [hkw0]; simp [KeywordAbility.hasSimple]
    cases mode <;> exact ⟨hno, rfl⟩
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have hremKw : KeywordAbility.hasSimple
        (applyLayer6Removal true true
          (.loseKeywords (cantHaveForbiddenKeywords g peerStaticsOf? o)) st).kw sk = false :=
      applyLayer6Removal_loseSimple_hasSimple sk true
        (cantHaveForbiddenKeywords g peerStaticsOf? o) st hforb
    have hremStat :
        (applyLayer6Removal true true
          (.loseKeywords (cantHaveForbiddenKeywords g peerStaticsOf? o)) st).staticsWithTs =
          st.staticsWithTs := rfl
    cases mode <;> exact ⟨hremKw, hremStat⟩

/-! ### 6. CR 702.186a–b / CR 110.1 / CR 113.6 / CR 702.26b / CR 708.2a — End-to-End `evalLayer6` & Accessor Proofs -/

private theorem forIn_list_inv_inf {α σ : Type} (xs : List α) (P : σ → Prop)
    (f : α → σ → Id (ForInStep σ))
    (hf : ∀ x ∈ xs, ∀ s, P s → ∃ s', f x s = pure (ForInStep.yield s') ∧ P s')
    (s0 : σ) (h0 : P s0) :
    P (ForIn.forIn (m := Id) xs s0 f) := by
  induction xs generalizing s0 with
  | nil => exact h0
  | cons a rest ih =>
    rw [List.forIn_cons]
    rcases hf a List.mem_cons_self s0 h0 with ⟨s1, hstep, hs1⟩
    simp only [hstep, Bind.bind, Pure.pure]
    exact ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) s1 hs1

private theorem forIn_array_inv_inf {α σ : Type} (arr : Array α) (P : σ → Prop)
    (f : α → σ → Id (ForInStep σ))
    (hf : ∀ x ∈ arr, ∀ s, P s → ∃ s', f x s = pure (ForInStep.yield s') ∧ P s')
    (s0 : σ) (h0 : P s0) :
    P (ForIn.forIn (m := Id) arr s0 f) := by
  rw [← Array.forIn_toList]
  exact forIn_list_inv_inf arr.toList P f
    (fun x hx => hf x (Array.mem_def.mpr hx)) s0 h0

private theorem forIn_players_empty_gy_id {σ : Type} (g : Game) (init : σ)
    (body : ObjectId → σ → Id (ForInStep σ))
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[]) :
    ForIn.forIn (m := Id) g.players init
      (fun pl r => do
        let r' ← ForIn.forIn (m := Id) pl.graveyard r body
        pure (ForInStep.yield r')) = init := by
  exact forIn_array_inv_inf g.players (· = init) _
    (fun pl hpl s hs => by
      subst hs
      refine ⟨s, ?_, rfl⟩
      rw [hgy pl hpl]
      rfl) init rfl

private theorem scanLayer6Board_nonBattlefield_clean (g : Game) (mode : Layer6Mode)
    (o : GameObject) (isStackAb : Bool)
    (hnonBf : o.isOnBattlefield = false) :
    let sc := scanLayer6Board g {} #[] #[] mode o isStackAb
    sc.hasBoardBasicLandSet = false ∧ sc.hasBoardStaticGrant = false ∧
    sc.hasBoardStripOrGrant = false ∧ sc.hasBoardKwDepL6 = false ∧
    sc.hasBoardAnyL6 = false ∧ sc.hasBoardKwL6 = false ∧
    sc.oAttachments = #[] ∧ sc.emblems = #[] ∧ sc.gySources = #[] := by
  unfold scanLayer6Board
  cases isStackAb with
  | true => simp
  | false =>
    simp [hnonBf]

/-- CR 702.186b / CR 701.64b / CR 110.1 / CR 113.6 / CR 702.26b:
On a clean board (`battlefield = #[]`, empty command zone, empty `activeEffects`), any
non-battlefield or phased-out object `o` (`o.isOnBattlefield = false`) whose printed static
abilities are `#[infinityStatic mod]` (even if `o.status.harnessed = true`!) has `pending = #[]`
in `evalLayer6Prepare`, so `∞ — [Ability]` grants ZERO keywords, ZERO triggers, ZERO activated
abilities, and ZERO extra static abilities in `evalLayer6Aux`, `evalLayer6Fast`, `evalLayer6`,
`currentKeywords`, `staticAbilities`, and `triggeredAbilities`. -/
theorem evalLayer6Aux_infinity_notOnBattlefield (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject) (mod : ContinuousModification)
    (hlki : o.isLkiSnapshot = false)
    (hnonBf : o.isOnBattlefield = false)
    (hfd : o.status.faceDown = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic mod])
    (hcnts : o.status.counters = #[])
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    let st := g.evalLayer6Aux needStaticsTs mode fuel o
    st.kw = (if mode == .statics then #[] else resolveProtectionKeywords o o.printed.keywords false) ∧
    st.staticsWithTs.map Prod.fst = (if mode == .keywords then #[] else #[infinityStatic mod]) := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hfdm : isFaceDownMasked o = false := by simp [isFaceDownMasked, hfd]
  have hfde : isFaceDownExiled o = false := by simp [isFaceDownExiled, hfd]
  have hbc : g.baseCard o = o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hbcTs : (g.baseCardWithTs o).1 = o.printed := by
    unfold baseCardWithTs copiableValuesWithTs unmaskedCopiableValuesWithTs
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hbcSel : (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 = o.printed := by
    cases needStaticsTs <;> simp [hbc, hbcTs]
  have hstep : ∀ evalPeer?,
      let st := evalLayer6Step g needStaticsTs mode evalPeer? o
      st.kw = (if mode == .statics then #[] else resolveProtectionKeywords o o.printed.keywords false) ∧
      st.staticsWithTs.map Prod.fst = (if mode == .keywords then #[] else #[infinityStatic mod]) := by
    intro evalPeer?
    unfold evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbcSel]
    have hsc := scanLayer6Board_nonBattlefield_clean g mode o (isStackAbilityObj o) hnonBf
    rcases hsc with ⟨hbas, hstGr, hstripGr, hkwDep, hanyL6, hkwL6, _, _, _⟩
    have hselfEmpty : ∀ isFull isKwMode trackKw isStackAb isMaskedOrStripped,
        evalLayer6SelfPending g o isFull isKwMode trackKw isStackAb isMaskedOrStripped #[] = #[] := by
      intro isFull isKwMode trackKw isStackAb isMaskedOrStripped
      unfold evalLayer6SelfPending
      simp [hnonBf, hcnts]
    have hprepPending : (evalLayer6Prepare g mode evalPeer? o o.printed).pending = #[] := by
      unfold evalLayer6Prepare evalLayer6PrepareCore
      dsimp only
      simp only [hbf, hcmd, hls, hnonBf, hbas, hstGr, hstripGr, hkwDep, hanyL6, hkwL6,
        Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_false,
        Bool.or_true, Bool.false_eq_true, ↓reduceIte,
        hfdm, hostat, evalLayer3, array_nil_isEmpty, array_singleton_isEmpty]
      cases hstAb : isStackAbilityObj o with
      | true =>
        simp [hselfEmpty]
      | false =>
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          array_foldl_singleton, extractNonBattlefieldSelfL6_infinity_none,
          ite_self, array_foldl_nil, hselfEmpty]
    have hprepMasked : (evalLayer6Prepare g mode evalPeer? o o.printed).isMaskedOrStripped = false := by
      unfold evalLayer6Prepare evalLayer6PrepareCore
      dsimp only
      simp [hbf, hcmd, hls, hnonBf, hbas, hfdm]
    have hprepTcs : (evalLayer6Prepare g mode evalPeer? o o.printed).oTcs = #[] := by
      unfold evalLayer6Prepare evalLayer6PrepareCore evalLayer3
      simp [hls]
    have hprepMapped : (evalLayer6Prepare g mode evalPeer? o o.printed).mappedOwnStatics =
        #[infinityStatic mod] := by
      unfold evalLayer6Prepare evalLayer6PrepareCore evalLayer3
      simp [hbf, hcmd, hls, hnonBf, hbas, hfdm, hostat]
    have hprepTrack : (evalLayer6Prepare g mode evalPeer? o o.printed).trackKw = (mode != .statics) := by
      unfold evalLayer6Prepare evalLayer6PrepareCore
      dsimp only
      simp [hbf, hcmd, hls, hkwDep]
    unfold runLayer6Entries
    rw [hprepPending]
    simp only [Array.isEmpty_empty, ↓reduceIte]
    have hfin : ∀ st,
        (finalizeLayer6State g mode (evalLayer6Prepare g mode evalPeer? o o.printed).trackKw o o.printed
          (evalLayer6Prepare g mode evalPeer? o o.printed).oTcs
          (evalLayer6Prepare g mode evalPeer? o o.printed).intrinsicLandMana
          (some (evalLayer6Prepare g mode evalPeer? o o.printed).peerStaticsOf) st).kw = st.kw ∧
        (finalizeLayer6State g mode (evalLayer6Prepare g mode evalPeer? o o.printed).trackKw o o.printed
          (evalLayer6Prepare g mode evalPeer? o o.printed).oTcs
          (evalLayer6Prepare g mode evalPeer? o o.printed).intrinsicLandMana
          (some (evalLayer6Prepare g mode evalPeer? o o.printed).peerStaticsOf) st).staticsWithTs =
          st.staticsWithTs := by
      intro st
      unfold finalizeLayer6State
      simp only [hnonBf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
    rw [(hfin _).1, (hfin _).2]
    have hcv : (g.copiableValues o).isRoomCard = false := by
      unfold copiableValues unmaskedCopiableValues
      simp [hlki, hls, hfdm, hfde, hnotRoom]
    simp only [hcv, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hprepMasked, hprepTcs, hprepMapped, hprepTrack]
    unfold mkLayer6InitState
    cases mode <;> simp
  cases fuel with
  | zero => exact hstep none
  | succ fuel' => exact hstep _

/-- CR 702.186a–b / CR 708.2a: On a clean board, a face-down masked battlefield permanent `o`
(`o.status.faceDown = true`) with printed `infinityStatic mod` has `mappedOwnStatics = #[]` and
empty `kw`, `staticsWithTs`, `triggers`, and `activated`—even if `o.status.harnessed = true`. -/
theorem evalLayer6Aux_infinity_faceDown (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hfd : o.status.faceDown = true)
    (hnoWard : o.status.faceDownWard = false)
    (hbfOn : o.isOnBattlefield = true)
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let st := g.evalLayer6Aux needStaticsTs mode fuel o
    st.kw = #[] ∧ st.staticsWithTs = #[] := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hfdm : isFaceDownMasked o = true := by
    unfold isFaceDownMasked
    have hz : o.zone = .battlefield := zone_eq_battlefield_of_isOnBattlefield o hbfOn
    simp [hz, hfd]
  have hbcFd : ∀ (bc : CardDef), bc = (if o.status.faceDownForest then
      ({ name := "", types := #[.land], subtypes := #[.forest] } : CardDef)
    else if o.status.faceDownCyberman then
      ({ name := "", types := #[.artifact, .creature], subtypes := #[CardSubtype.ofName "Cyberman"],
         power := some (.fixed 2), toughness := some (.fixed 2) } : CardDef)
    else ({ name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) } : CardDef)) →
    bc.staticAbilities = #[] ∧ bc.isRoomCard = false := by
    intro bc hEq; subst hEq
    cases o.status.faceDownForest <;> cases o.status.faceDownCyberman <;>
      simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
  have hcv : g.copiableValues o =
      (if o.status.faceDownForest then
        { name := "", types := #[.land], subtypes := #[.forest] }
      else if o.status.faceDownCyberman then
        { name := "", types := #[.artifact, .creature], subtypes := #[CardSubtype.ofName "Cyberman"],
          power := some (.fixed 2), toughness := some (.fixed 2) }
      else { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }) := by
    unfold copiableValues unmaskedCopiableValues
    simp [hfdm, hnoWard]
  have hbc : g.baseCard o = g.copiableValues o := by
    unfold baseCard
    have hnr := (hbcFd _ hcv).2
    simp [hlki, hfd, hnr]
  have hbcTs : (g.baseCardWithTs o).1 = g.copiableValues o := by
    unfold baseCardWithTs copiableValuesWithTs unmaskedCopiableValuesWithTs
    simp [hfdm, hfd, hnoWard, hcv]
  have hbcSel : (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 = g.copiableValues o := by
    cases needStaticsTs <;> simp [hbc, hbcTs]
  have hscFd :
      let sc := scanLayer6Board g {} #[o] #[] mode o (isStackAbilityObj o)
      sc.hasBoardBasicLandSet = false ∧ sc.hasBoardStaticGrant = false ∧
      sc.hasBoardStripOrGrant = false ∧ sc.hasBoardKwDepL6 = false ∧
      sc.hasBoardAnyL6 = false ∧ sc.hasBoardKwL6 = false := by
    unfold scanLayer6Board
    cases isStackAbilityObj o with
    | true => simp
    | false =>
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, hbfOn, hfd, Bool.not_true,
        forIn_singleton_id, forIn_empty_id, Bool.and_false, Bool.false_and,
        forIn_players_empty_gy_id g _ _ hgy]
      cases o.attachedTo <;> simp [bne, objectId_beq_self_inf, id_bind_eq, id_pure_eq, Id.run]
  have hstep : ∀ evalPeer?,
      let st := evalLayer6Step g needStaticsTs mode evalPeer? o
      st.kw = #[] ∧ st.staticsWithTs = #[] := by
    intro evalPeer?
    unfold evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbcSel]
    rcases hscFd with ⟨hbas, hstGr, hstripGr, hkwDep, hanyL6, hkwL6⟩
    have hselfEmpty : ∀ isFull isKwMode trackKw isStackAb,
        evalLayer6SelfPending g o isFull isKwMode trackKw isStackAb true #[] = #[] := by
      intro isFull isKwMode trackKw isStackAb
      unfold evalLayer6SelfPending
      have hblFast : castForBlitzFast g o.id = false := by
        unfold castForBlitzFast; dsimp only; split
        · rfl
        · exact hblitz
      have hdaFast : castForDashFast g o.id = false := by
        unfold castForDashFast; dsimp only; split
        · rfl
        · exact hdash
      simp [hnoWard, hblFast, hdaFast, hcnts, hsus]
    have hprepPending : (evalLayer6Prepare g mode evalPeer? o (g.copiableValues o)).pending = #[] := by
      unfold evalLayer6Prepare evalLayer6PrepareCore
      dsimp only
      simp only [hbf, hcmd, hls, hbas, hstGr, hstripGr, hkwDep, hanyL6, hkwL6,
        Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        ite_self, hfdm, Bool.true_or, array_nil_isEmpty, array_foldl_nil, hselfEmpty]
    have hprepMasked : (evalLayer6Prepare g mode evalPeer? o (g.copiableValues o)).isMaskedOrStripped = true := by
      unfold evalLayer6Prepare evalLayer6PrepareCore
      dsimp only
      simp [hbf, hcmd, hls, hbas, hfdm]
    unfold runLayer6Entries
    rw [hprepPending]
    simp only [array_nil_isEmpty, ↓reduceIte]
    have hforb : cantHaveForbiddenKeywords g
        (some (evalLayer6Prepare g mode evalPeer? o (g.copiableValues o)).peerStaticsOf) o = #[] := by
      unfold cantHaveForbiddenKeywords
      simp [hbfOn, hls, hbf, hcmd, hfd]
    simp only [hfd, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hprepMasked]
    unfold finalizeLayer6State mkLayer6InitState
    simp only [hnoWard, array_nil_isEmpty, Bool.and_false, Bool.false_and, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    cases mode <;> simp
    split <;> exact ⟨rfl, rfl⟩
  cases fuel with
  | zero => exact hstep none
  | succ fuel' => exact hstep _

private theorem modAnyLeaf_false_of_imp {p q : ContinuousModification → Bool}
    (himp : ∀ m, p m = true → q m = true) (m : ContinuousModification)
    (hq : modAnyLeaf q m = false) : modAnyLeaf p m = false := by
  suffices ∀ n m, sizeOf m ≤ n → modAnyLeaf q m = false → modAnyLeaf p m = false from
    this (sizeOf m) m (Nat.le_refl _) hq
  intro n
  induction n with
  | zero =>
    intro m hle _
    cases m <;> simp at hle
  | succ k ih =>
    intro m hle hq
    cases m with
    | all ms =>
      unfold modAnyLeaf at hq ⊢
      rw [Array.any_eq_false] at hq ⊢
      intro i hi
      have hqi : modAnyLeaf q ms.attach[i].1 = false := Bool.eq_false_iff.mpr (hq i hi)
      have hlt : sizeOf ms.attach[i].1 < sizeOf ms := Array.sizeOf_lt_of_mem ms.attach[i].2
      have hms : sizeOf ms < sizeOf (ContinuousModification.all ms) := by simp
      have hsub := ih ms.attach[i].1 (by omega) hqi
      rw [Bool.not_eq_true]
      exact hsub
    | _ =>
      unfold modAnyLeaf at hq ⊢
      cases hp : p _ with
      | false => rfl
      | true => rw [himp _ hp] at hq; cases hq

/-- Helper: on a single-permanent battlefield `g.battlefield = #[o]` with clean command zone,
graveyards, and `activeEffects`, `scanLayer6Board` never detects basic-land-type setting,
attachments, emblems, or graveyard sources when `o` has `o.printed.staticAbilities = #[infinityStatic mod]`
and `staticIsBasicLandSet 3 (infinityStatic mod) = false`. -/
private theorem scanLayer6Board_singleton_infinity (g : Game) (mode : Layer6Mode)
    (o : GameObject) (mod : ContinuousModification)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic mod])
    (hnoBasic : staticIsBasicLandSet 3 (infinityStatic mod) = false)
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[]) :
    let sc := scanLayer6Board g {} #[o] #[] mode o false
    sc.hasBoardBasicLandSet = false ∧ sc.oAttachments = #[] ∧
    sc.emblems = #[] ∧ sc.gySources = #[] := by
  have hne : (o.id != o.id) = false := by simp [bne, objectId_beq_self_inf]
  have hfb := fastBaseCard_false_notRoom g o hfd hnotRoom
  have hnoExtBasic : staticIsExternalBasicLandSet 3 (infinityStatic mod) = false := by
    unfold infinityStatic at hnoBasic ⊢
    unfold staticIsExternalBasicLandSet
    unfold staticIsBasicLandSet at hnoBasic
    refine modAnyLeaf_false_of_imp (fun m hm => ?_) mod hnoBasic
    cases m with
    | modifyTypes tm => exact (Bool.and_eq_true _ _ |>.mp hm).2
    | setChosenBasicLandType => rfl
    | grantStatic sas => exact hm
    | _ => exact hm
  unfold scanLayer6Board
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hbfOn, hfd, Bool.not_false,
    forIn_singleton_id, forIn_empty_id, hfb,
    hostat, array_singleton_isEmpty, hnoExtBasic, Bool.and_false, Bool.false_or, hne,
    forIn_players_empty_gy_id g _ _ hgy]
  cases o.attachedTo <;> simp [id_bind_eq, id_pure_eq, Id.run]

/-- Helper: on a single-permanent battlefield `g.battlefield = #[o]` with clean command zone
and graveyards, `appendLayer6BoardPending` leaves `pending0` unchanged (because `o.id != o.id`
is `false`, `oAttachments = #[]`, `emblems = #[]`, and `gySources = #[]`). -/
private theorem appendLayer6BoardPending_singleton_self (g : Game) (hasCopy : Bool)
    (mode : Layer6Mode) (o : GameObject) (trackKw : Bool)
    (scan : Layer6BoardScan)
    (hoAtt : scan.oAttachments = #[]) (hemb : scan.emblems = #[]) (hgy : scan.gySources = #[])
    (hbfOn : o.isOnBattlefield = true)
    (srcRelPred : StaticAbility → Bool) (hasStaticEff hasAnyStaticGrant : Bool)
    (peerKwOf : GameObject → Array KeywordAbility)
    (peerHasKwExtra : GameObject → KeywordTag → Bool)
    (peerStaticsWithTs : GameObject → Array (StaticAbility × (Nat × Nat)))
    (peerStaticsOf : GameObject → Array StaticAbility)
    (pushDeltaObj : Array (L6TsSource × Layer6UnifiedEntry) → L6TsSource → Layer6Delta →
      Array (L6TsSource × Layer6UnifiedEntry))
    (pending0 : Array (L6TsSource × Layer6UnifiedEntry))
    (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility) := none)
    (skipLoyaltyCopy : Bool := false)
    (l4AppliedPeerStatics : Array (ObjectId × StaticAbility) := #[]) :
    appendLayer6BoardPending g hasCopy #[o] mode o trackKw scan srcRelPred
      hasStaticEff hasAnyStaticGrant peerKwOf peerHasKwExtra peerStaticsWithTs peerStaticsOf
      pushDeltaObj pending0 peerLoyaltyActsOf? skipLoyaltyCopy l4AppliedPeerStatics = pending0 := by
  have hne : (o.id != o.id) = false := by simp [bne, objectId_beq_self_inf]
  unfold appendLayer6BoardPending
  simp only [hbfOn, hoAtt, hemb, hgy, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    forIn_singleton_id, forIn_empty_id, id_bind_eq, id_pure_eq, Id.run]

/-- Helper: on a single-permanent battlefield `g.battlefield = #[o]` with clean command zone
and `activeEffects`, `cantHaveForbiddenKeywords` is `#[]` whenever `o`'s `infinityStatic mod`
does not transitively grant a `cantHaveKeywords` rule. -/
private theorem cantHaveForbiddenKeywords_singleton_infinity_empty (g : Game)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (o : GameObject) (mod : ContinuousModification)
    (hbf : g.battlefield = #[o]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[])
    (hfd : o.status.faceDown = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic mod])
    (hnoCant : staticTransitivelyGrants staticHasCantHaveKeywords 3 (infinityStatic mod) = false) :
    cantHaveForbiddenKeywords g peerStaticsOf? o = #[] := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  unfold cantHaveForbiddenKeywords
  cases hbfOn : o.isOnBattlefield with
  | false => simp
  | true =>
    have hfb := fastBaseCard_false_notRoom g o hfd hnotRoom
    have hany1 : (#[infinityStatic mod].any fun a =>
        staticTransitivelyGrants staticHasCantHaveKeywords 3 a) = false := by
      rw [← Array.any_toList]; simp [hnoCant]
    have hany2 : (#[infinityStatic mod].any fun a => staticHasCantHaveKeywords a) = false := by
      rw [← Array.any_toList]; simp [staticHasCantHaveKeywords_infinity]
    simp only [hls, hbf, hcmd, hfd, hfb, hostat, hany1, hany2,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
      forIn_singleton_id, forIn_empty_id, array_singleton_isEmpty,
      id_bind_eq, id_pure_eq, Id.run]

/-- Core `evalLayer6Prepare` reduction on a single-permanent battlefield `g.battlefield = #[o]`
where `o` is a face-up non-Room permanent with `o.printed.staticAbilities = #[infinityStatic mod]`.
- When `o.status.harnessed = false`, `prep.pending = #[]`.
- When `o.status.harnessed = true`, `prep.pending` contains solely the `pushDelta` of `o`'s
  `infinityStatic mod` delta (when `srcRelPred (infinityStatic mod) = true`). -/
private theorem evalLayer6Prepare_singleton_infinity_unharnessed (g : Game) (mode : Layer6Mode)
    (evalPeer? : Option (Bool → Layer6Mode → GameObject → Layer6State))
    (o : GameObject) (mod : ContinuousModification)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hhar : o.status.harnessed = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic mod])
    (hnoBasic : staticIsBasicLandSet 3 (infinityStatic mod) = false)
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let prep := evalLayer6Prepare g mode evalPeer? o o.printed
    prep.pending = #[] ∧ prep.isMaskedOrStripped = false ∧ prep.oTcs = #[] ∧
    prep.mappedOwnStatics = #[infinityStatic mod] := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hfdm : isFaceDownMasked o = false := by simp [isFaceDownMasked, hfd]
  have hnotStack : isStackAbilityObj o = false := by
    have hz : o.zone = .battlefield := zone_eq_battlefield_of_isOnBattlefield o hbfOn
    unfold isStackAbilityObj
    rw [hz]; rfl
  have hsc := scanLayer6Board_singleton_infinity g mode o mod hbfOn hfd hnotRoom hostat hnoBasic hgy
  rcases hsc with ⟨hbas, hoAtt, hemb, hgyS⟩
  have hselfEmpty : ∀ isFull isKwMode trackKw,
      evalLayer6SelfPending g o isFull isKwMode trackKw false false #[] = #[] := by
    intro isFull isKwMode trackKw
    unfold evalLayer6SelfPending
    have hblFast : castForBlitzFast g o.id = false := by
      unfold castForBlitzFast; dsimp only; split
      · rfl
      · exact hblitz
    have hdaFast : castForDashFast g o.id = false := by
      unfold castForDashFast; dsimp only; split
      · rfl
      · exact hdash
    simp [hfdm, hblFast, hdaFast, hcnts, hsus]
  have hunharExt : ∀ (oCtrl : PlayerId) (m : Layer6Mode) (tk : Bool)
      (pk : Option (GameObject → Array KeywordAbility))
      (pe : Option (GameObject → KeywordTag → Bool))
      (pl : Option (GameObject → Array ActivatedAbility)) (sk : Bool),
      g.extractContinuousL6 o oCtrl o (infinityStatic mod) m tk pk pe pl sk = none :=
    fun oCtrl m tk pk pe pl sk =>
      extractContinuousL6_infinity_unharnessed_none g o oCtrl o mod hhar m tk pk pe pl sk
  have hanyNoBasic : (#[infinityStatic mod].any fun a => staticIsBasicLandSet 3 a) = false := by
    rw [← Array.any_toList]; simp [hnoBasic]
  unfold evalLayer6Prepare evalLayer6PrepareCore
  dsimp only
  simp only [hbf, hcmd, hls, hnotStack, hbfOn, hbas, hfdm, hostat, evalLayer3,
    array_nil_isEmpty, array_singleton_isEmpty, hanyNoBasic, Bool.not_false, Bool.or_true,
    Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false,
    ↓reduceIte, array_foldl_singleton, hunharExt, ite_self, array_foldl_nil, hselfEmpty]
  refine ⟨?_, trivial, trivial, trivial⟩
  rw [appendLayer6BoardPending_singleton_self g false mode o _ _ hoAtt hemb hgyS hbfOn _ _ _ _ _ _ _ _ #[] _ _ _]
  simp

/-- CR 702.186b / CR 701.64b / CR 613.1f: End-to-end unharnessed battlefield characterization.
On a battlefield `g.battlefield = #[o]` (clean command zone, graveyards, and `activeEffects`),
an unharnessed face-up non-Room permanent `o` with `o.printed.staticAbilities = #[infinityStatic mod]`
(no counters, not suspected, not Blitz/Dash) has:
- `g.currentKeywords o` = printed keywords (no `∞` keywords),
- `g.staticAbilities o = #[infinityStatic mod]` (no `∞` granted static abilities),
- `g.triggeredAbilities o` = printed triggers (when no keyword/evoke/offspring triggers — no `∞` triggers),
- `g.activatedAbilitiesOf o` = printed activated abilities (when no keyword/land/equip-norm abilities — no `∞` activated abilities),
- `g.grantedManaAbilities o = #[]`. -/
theorem evalLayer6_singleton_infinity_unharnessed (g : Game) (o : GameObject)
    (mod : ContinuousModification)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hhar : o.status.harnessed = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic mod])
    (hnoBasic : staticIsBasicLandSet 3 (infinityStatic mod) = false)
    (hnoCant : staticTransitivelyGrants staticHasCantHaveKeywords 3 (infinityStatic mod) = false)
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    g.currentKeywords o = resolveProtectionKeywords o o.printed.keywords false ∧
    g.staticAbilities o = #[infinityStatic mod] ∧
    g.grantedManaAbilities o = #[] ∧
    (o.printed.keywords = #[] → GameEvent.castForEvoke g.events o.id = false →
      g.triggeredAbilities o = o.printed.triggeredAbilities) ∧
    (o.printed.keywords = #[] → (g.evalLayer4Full o (some {})).types.contains .land = false →
      (g.evalLayer6Fast o).activated = o.printed.activatedAbilities) := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hfdm : isFaceDownMasked o = false := by simp [isFaceDownMasked, hfd]
  have hfde : isFaceDownExiled o = false := by simp [isFaceDownExiled, hfd]
  have hbc : g.baseCard o = o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hcvNotRoom : (g.copiableValues o).isRoomCard = false := by
    unfold copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hforb : ∀ peerStaticsOf?, cantHaveForbiddenKeywords g peerStaticsOf? o = #[] :=
    fun peerStaticsOf? =>
      cantHaveForbiddenKeywords_singleton_infinity_empty g peerStaticsOf? o mod hbf hcmd heff hfd hnotRoom hostat hnoCant
  have hprep : ∀ mode evalPeer?,
      let prep := evalLayer6Prepare g mode evalPeer? o o.printed
      prep.pending = #[] ∧ prep.isMaskedOrStripped = false ∧ prep.oTcs = #[] ∧
      prep.mappedOwnStatics = #[infinityStatic mod] :=
    fun mode evalPeer? =>
      evalLayer6Prepare_singleton_infinity_unharnessed g mode evalPeer? o mod
        hbfOn hfd hnotRoom hhar hostat hnoBasic hcnts hsus hblitz hdash hbf hcmd hgy heff
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- currentKeywords
    unfold currentKeywords evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbc]
    rcases hprep .keywords (some (fun need m x => evalLayer6Aux g need m 1 x)) with ⟨hp, hm, ht, hmap⟩
    generalize evalLayer6Prepare g .keywords (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed = prep at hp hm ht hmap ⊢
    unfold runLayer6Entries
    rw [hp]
    simp only [Array.isEmpty_empty, ↓reduceIte, hcvNotRoom, Bool.and_false, Bool.false_eq_true]
    unfold finalizeLayer6State mkLayer6InitState
    simp [hforb, hm, ht, hmap]
  · -- staticAbilities
    unfold staticAbilities evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbc]
    rcases hprep .statics (some (fun need m x => evalLayer6Aux g need m 1 x)) with ⟨hp, hm, ht, hmap⟩
    generalize evalLayer6Prepare g .statics (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed = prep at hp hm ht hmap ⊢
    unfold runLayer6Entries
    rw [hp]
    simp only [Array.isEmpty_empty, ↓reduceIte, hcvNotRoom, Bool.and_false, Bool.false_eq_true]
    unfold finalizeLayer6State mkLayer6InitState
    cases htr : prep.trackKw <;> simp [hforb, hm, ht, hmap]
  · -- grantedManaAbilities
    unfold grantedManaAbilities evalLayer6Fast evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hbfOn, hlki, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hbc]
    rcases hprep .full (some (fun need m x => evalLayer6Aux g need m 1 x)) with ⟨hp, hm, ht, hmap⟩
    generalize evalLayer6Prepare g .full (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed = prep at hp hm ht hmap ⊢
    unfold runLayer6Entries
    rw [hp]
    simp only [Array.isEmpty_empty, ↓reduceIte, hcvNotRoom, Bool.and_false, Bool.false_eq_true]
    unfold finalizeLayer6State mkLayer6InitState
    simp [hforb, hm, ht, hmap]
  · -- triggeredAbilities (when printed keywords = #[] and not cast for Evoke)
    intro hkw0 hevoke
    unfold triggeredAbilities evalLayer6Fast evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbc]
    rcases hprep .full (some (fun need m x => evalLayer6Aux g need m 1 x)) with ⟨hp, hm, ht, hmap⟩
    generalize evalLayer6Prepare g .full (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed = prep at hp hm ht hmap ⊢
    unfold runLayer6Entries
    rw [hp]
    simp only [Array.isEmpty_empty, ↓reduceIte, hcvNotRoom, Bool.and_false, Bool.false_eq_true]
    unfold finalizeLayer6State mkLayer6InitState
    have hres0 : resolveProtectionKeywords o #[] false = #[] := rfl
    have hevFast : castForEvokeFast g o.id = false := by
      unfold castForEvokeFast; dsimp only; split
      · rfl
      · exact hevoke
    simp [hm, ht, hmap, hkw0, hres0, hevFast, hostat,
      StaticAbility.anyReplacement, offspringTriggersFor, extractOffspringInstances,
      expandedKeywordTriggers, backupTriggersFor]
  · -- activated (when printed keywords = #[] and not a land)
    intro hkw0 hnotL
    unfold evalLayer6Fast evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbc]
    rcases hprep .full (some (fun need m x => evalLayer6Aux g need m 1 x)) with ⟨hp, hm, ht, hmap⟩
    have hlandEmpty : (evalLayer6Prepare g .full
        (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).intrinsicLandMana = #[] := by
      unfold evalLayer6Prepare evalLayer6PrepareCore
      dsimp only
      have hsc := scanLayer6Board_singleton_infinity g .full o mod hbfOn hfd hnotRoom hostat hnoBasic hgy
      rcases hsc with ⟨hbas, _, _, _⟩
      simp [hbf, hcmd, hls, hbfOn, hnotL]
    generalize evalLayer6Prepare g .full (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed = prep at hp hm ht hmap hlandEmpty ⊢
    unfold runLayer6Entries
    rw [hp]
    simp only [Array.isEmpty_empty, ↓reduceIte, hcvNotRoom, Bool.and_false, Bool.false_eq_true]
    unfold finalizeLayer6State mkLayer6InitState
    have hres0 : resolveProtectionKeywords o #[] false = #[] := rfl
    simp [hm, ht, hmap, hkw0, hres0, hlandEmpty]

/-- Core `evalLayer6Prepare` reduction on a harnessed single-permanent battlefield
`g.battlefield = #[o]` when `o.printed.staticAbilities = #[infinityStatic mod]`,
`srcRelPred (infinityStatic mod) = true`, and `extractContinuousL6` yields a non-empty delta `d`
with `d.addStatics = #[]` (or whose added statics do not recursively trigger self-deltas). -/
private theorem evalLayer6Prepare_singleton_infinity_harnessed (g : Game) (mode : Layer6Mode)
    (evalPeer? : Option (Bool → Layer6Mode → GameObject → Layer6State))
    (o : GameObject) (mod : ContinuousModification) (d : Layer6Delta)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic mod])
    (hnoBasic : staticIsBasicLandSet 3 (infinityStatic mod) = false)
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[])
    (hrel : (if mode == .full then staticAffectsAnyL6
             else if (mode != .statics || (scanLayer6Board g {} #[o] #[] mode o false).hasBoardKwDepL6) then
               staticAffectsKeywordsL6
             else staticGrantsOrStripsStatic) (infinityStatic mod) = true)
    (hext : ∀ (peerKwOf : GameObject → Array KeywordAbility)
              (peerHasKwExtra : GameObject → KeywordTag → Bool)
              (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility)),
      g.extractContinuousL6 o ((g.controllerOf o).getD o.owner) o (infinityStatic mod) mode
        (mode != .statics || (scanLayer6Board g {} #[o] #[] mode o false).hasBoardKwDepL6)
        (some peerKwOf) (some peerHasKwExtra) peerLoyaltyActsOf? false = some d)
    (hnoSelf : ∀ (peerKwOf : GameObject → Array KeywordAbility)
                 (peerHasKwExtra : GameObject → KeywordTag → Bool)
                 (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility)),
      (mode = .statics → peerLoyaltyActsOf? = none) →
      (d.addStatics.filterMap fun ab =>
        if (if mode == .full then staticAffectsAnyL6
            else if (mode != .statics || (scanLayer6Board g {} #[o] #[] mode o false).hasBoardKwDepL6) then
              staticAffectsKeywordsL6
            else staticGrantsOrStripsStatic) ab then
          g.extractContinuousL6 o ((g.controllerOf o).getD o.owner) o ab mode
            (mode != .statics || (scanLayer6Board g {} #[o] #[] mode o false).hasBoardKwDepL6)
            (some peerKwOf) (some peerHasKwExtra) peerLoyaltyActsOf? false
        else none) = #[])
    (hdirect : (d.rem != .none || !d.addKw.isEmpty || (!(mode == .keywords) && !d.addStatics.isEmpty) ||
      !d.addTriggers.isEmpty || !d.addActivated.isEmpty || !d.addMana.isEmpty ||
      d.addLantern || d.enchantRestrictionOverride?.isSome) = true)
    (hkwDepNone : d.kwDepCheck? = none)
    (hgrantorNone : d.grantorId? = none)
    (hremNone : d.rem = .none)
    (henchNone : d.enchantRestrictionOverride? = none)
    (hkeepNone : d.keepProtSrc? = none)
    (hnoOff : ∀ trackKw,
      (if !trackKw || d.addKw.isEmpty then (#[] : Array (OffspringOrigin × CostSpec))
       else extractOffspringInstances (.selfStatic 0) d.addKw) = #[])
    (hnoPreL6 : staticAbilityStartsBeforeLayer6 (infinityStatic mod) = false := by
      simp [staticAbilityStartsBeforeLayer6, infinityStatic, ContinuousModification.flatten]) :
    let prep := evalLayer6Prepare g mode evalPeer? o o.printed
    prep.pending = #[(.base, infinityL6Entry 0 o.id (mode == .keywords) d)] ∧
    prep.isMaskedOrStripped = false ∧ prep.oTcs = #[] ∧
    prep.mappedOwnStatics = #[infinityStatic mod] := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hfdm : isFaceDownMasked o = false := by simp [isFaceDownMasked, hfd]
  have hnotStack : isStackAbilityObj o = false := by
    have hz : o.zone = .battlefield := zone_eq_battlefield_of_isOnBattlefield o hbfOn
    unfold isStackAbilityObj
    rw [hz]; rfl
  have hsc := scanLayer6Board_singleton_infinity g mode o mod hbfOn hfd hnotRoom hostat hnoBasic hgy
  rcases hsc with ⟨hbas, hoAtt, hemb, hgyS⟩
  have hselfPres : ∀ isFull isKwMode trackKw p0,
      evalLayer6SelfPending g o isFull isKwMode trackKw false false p0 = p0 := by
    intro isFull isKwMode trackKw p0
    unfold evalLayer6SelfPending
    have hblFast : castForBlitzFast g o.id = false := by
      unfold castForBlitzFast; dsimp only; split
      · rfl
      · exact hblitz
    have hdaFast : castForDashFast g o.id = false := by
      unfold castForDashFast; dsimp only; split
      · rfl
      · exact hdash
    simp [hfdm, hblFast, hdaFast, hcnts, hsus]
  have hanyNoBasic : (#[infinityStatic mod].any fun a => staticIsBasicLandSet 3 a) = false := by
    rw [← Array.any_toList]; simp [hnoBasic]
  unfold evalLayer6Prepare evalLayer6PrepareCore
  dsimp only
  simp only [hbf, hcmd, hls, hnotStack, hbfOn, hbas, hfdm, hostat, evalLayer3,
    array_nil_isEmpty, array_singleton_isEmpty, hanyNoBasic, Bool.not_false, Bool.or_true,
    Bool.false_eq_true, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false,
    ↓reduceIte, array_foldl_singleton, array_push_nil, hrel, hext, hnoPreL6]
  refine ⟨?_, trivial, trivial, trivial⟩
  have hpush : ∀ (peerKwOf : GameObject → Array KeywordAbility)
                 (peerHasKwExtra : GameObject → KeywordTag → Bool)
                 (peerLoyaltyActsOf? : Option (GameObject → Array ActivatedAbility)),
      (mode = .statics → peerLoyaltyActsOf? = none) →
      evalLayer6PrepareCore.pushDeltaAux g mode o peerLoyaltyActsOf? false false
        (mode == Layer6Mode.keywords)
        (mode != Layer6Mode.statics || (scanLayer6Board g {} #[o] #[] mode o false).hasBoardKwDepL6)
        (if (mode == Layer6Mode.full) = true then staticAffectsAnyL6
         else if (mode != Layer6Mode.statics || (scanLayer6Board g {} #[o] #[] mode o false).hasBoardKwDepL6) = true then
           staticAffectsKeywordsL6
         else staticGrantsOrStripsStatic)
        peerKwOf peerHasKwExtra ((g.controllerOf o).getD o.owner)
        3 #[] .base { d with staticAbIdx := 0 } (.objects #[o.id]) true none =
        #[(.base, infinityL6Entry 0 o.id (mode == .keywords) d)] := by
    intro peerKwOf peerHasKwExtra peerLoyaltyActsOf? hplStat
    unfold evalLayer6PrepareCore.pushDeltaAux
    have hgd : (if (false || d.addStatics.isEmpty) = true then (#[] : Array Layer6Delta)
        else if o.isOnBattlefield = true then
          d.addStatics.filterMap fun ab =>
            if (if (mode == Layer6Mode.full) = true then staticAffectsAnyL6
                else if (mode != Layer6Mode.statics || (scanLayer6Board g {} #[o] #[] mode o false).hasBoardKwDepL6) = true then
                  staticAffectsKeywordsL6
                else staticGrantsOrStripsStatic) ab then
              g.extractContinuousL6 o ((g.controllerOf o).getD o.owner) o ab mode
                (mode != Layer6Mode.statics || (scanLayer6Board g {} #[o] #[] mode o false).hasBoardKwDepL6)
                (some peerKwOf) (some peerHasKwExtra) peerLoyaltyActsOf? false
            else none
        else
          d.addStatics.filterMap fun ab =>
            if (if (mode == Layer6Mode.full) = true then staticAffectsAnyL6
                else if (mode != Layer6Mode.statics || (scanLayer6Board g {} #[o] #[] mode o false).hasBoardKwDepL6) = true then
                  staticAffectsKeywordsL6
                else staticGrantsOrStripsStatic) ab then
              g.extractNonBattlefieldSelfL6 o ((g.controllerOf o).getD o.owner) ab mode
                (mode != Layer6Mode.statics || (scanLayer6Board g {} #[o] #[] mode o false).hasBoardKwDepL6)
                (some peerKwOf) (some peerHasKwExtra)
            else none) = #[] := by
      cases hda : d.addStatics.isEmpty with
      | true => simp
      | false =>
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hbfOn]
        exact hnoSelf peerKwOf peerHasKwExtra peerLoyaltyActsOf? hplStat
    dsimp only
    rw [hgd, hdirect]
    simp only [array_nil_isEmpty, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hkwDepNone, hgrantorNone, hremNone, henchNone, hkeepNone,
      Option.isNone_none, Bool.true_or, hnoOff]
    rfl
  rw [hpush _ _ _ (by intro hm; subst hm; rfl), hselfPres,
    appendLayer6BoardPending_singleton_self g false mode o _ _ hoAtt hemb hgyS hbfOn _ _ _ _ _ _ _ _ _ _ _ _]
  simp

/-- CR 702.186a–b / CR 701.64b / CR 613.1f: End-to-end harnessed battlefield keyword grant.
On a battlefield `g.battlefield = #[o]`, once `o` with `infinityStatic (.grantKeywords #[.simple sk] false)`
is harnessed (`o.status.harnessed = true`), `g.hasSimpleKeyword o sk = true`,
`KeywordAbility.simple sk ∈ g.currentKeywords o`, and `(g.evalLayer6Fast o).kw` / `(g.evalLayer6 o).kw`
both contain `KeywordAbility.simple sk`. -/
theorem evalLayer6_singleton_infinity_harnessed_keyword (g : Game) (o : GameObject)
    (sk : SimpleKeyword)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hhar : o.status.harnessed = true)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic (.grantKeywords #[.simple sk] false)])
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    g.hasSimpleKeyword o sk = true ∧
    KeywordAbility.simple sk ∈ g.currentKeywords o ∧
    KeywordAbility.hasSimple (g.evalLayer6Fast o).kw sk = true ∧
    KeywordAbility.hasSimple (g.evalLayer6 o).kw sk = true := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hfdm : isFaceDownMasked o = false := by simp [isFaceDownMasked, hfd]
  have hfde : isFaceDownExiled o = false := by simp [isFaceDownExiled, hfd]
  have hbc : g.baseCard o = o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hcvNotRoom : (g.copiableValues o).isRoomCard = false := by
    unfold copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hnoBasic : staticIsBasicLandSet 3 (infinityStatic (.grantKeywords #[.simple sk] false)) = false :=
    staticIsBasicLandSet_infinity_grantKeywords 3 #[.simple sk] false
  have hnoCant : staticTransitivelyGrants staticHasCantHaveKeywords 3
      (infinityStatic (.grantKeywords #[.simple sk] false)) = false :=
    staticTransitivelyGrants_infinity_grantKeywords staticHasCantHaveKeywords 3 #[.simple sk] false
  have hforb : ∀ peerStaticsOf?, cantHaveForbiddenKeywords g peerStaticsOf? o = #[] :=
    fun peerStaticsOf? =>
      cantHaveForbiddenKeywords_singleton_infinity_empty g peerStaticsOf? o
        (.grantKeywords #[.simple sk] false) hbf hcmd heff hfd hnotRoom hostat hnoCant
  have hkwMode : ∀ mode, mode ≠ .statics →
      KeywordAbility.hasSimple (g.evalLayer6Aux false mode 2 o).kw sk = true := by
    intro mode hneStat
    have htr : (mode != .statics || (scanLayer6Board g {} #[o] #[] mode o false).hasBoardKwDepL6) = true := by
      cases mode <;> simp at hneStat ⊢
    have hrel : (if mode == .full then staticAffectsAnyL6
        else if (mode != .statics || (scanLayer6Board g {} #[o] #[] mode o false).hasBoardKwDepL6) then
          staticAffectsKeywordsL6
        else staticGrantsOrStripsStatic) (infinityStatic (.grantKeywords #[.simple sk] false)) = true := by
      cases mode with
      | full => simpa using staticAffectsAnyL6_infinity_grantKeywords #[.simple sk] false
      | keywords => simpa using staticAffectsKeywordsL6_infinity_grantKeywords #[.simple sk] false
      | statics => exact absurd rfl hneStat
    have hprep := evalLayer6Prepare_singleton_infinity_harnessed g mode
      (some (fun need m x => evalLayer6Aux g need m 1 x)) o (.grantKeywords #[.simple sk] false)
      { addKw := #[.simple sk] } hbfOn hfd hnotRoom hostat hnoBasic hcnts hsus hblitz hdash hbf hcmd hgy heff
      hrel
      (fun pk pe pl => by
        rw [htr]
        exact extractContinuousL6_infinity_harnessed_grantSimpleKeyword g o _ sk hbfOn hhar mode (some pk) (some pe) pl false)
      (fun _ _ _ _ => rfl) (by simp) rfl rfl rfl rfl rfl
      (fun tk => by cases tk <;> simp [extractOffspringInstances])
    rcases hprep with ⟨hp, hm, ht, hmap⟩
    have htrPrep : (evalLayer6Prepare g mode
        (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).trackKw = true := by
      unfold evalLayer6Prepare evalLayer6PrepareCore
      dsimp only
      simp only [hbf, hcmd, hls]
      have hnotStack : isStackAbilityObj o = false := by
        have hz : o.zone = .battlefield := zone_eq_battlefield_of_isOnBattlefield o hbfOn
        unfold isStackAbilityObj; rw [hz]; rfl
      rw [hnotStack]; exact htr
    unfold evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbc]
    generalize evalLayer6Prepare g mode (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed = prep at hp hm ht hmap htrPrep ⊢
    unfold runLayer6Entries
    rw [hp]
    simp only [array_singleton_isEmpty, array_singleton_size, array_singleton_get0,
      beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, ↓reduceDIte,
      hcvNotRoom, Bool.and_false, Bool.false_eq_true, hm, ht, hmap, htrPrep]
    have hinitRet : (mkLayer6InitState mode true o o.printed #[] prep.intrinsicLandMana
        #[infinityStatic (.grantKeywords #[.simple sk] false)] false (0, 0)).retainsBase = true := by
      unfold mkLayer6InitState; cases mode <;> simp at hneStat ⊢
    have happ : layer6EntryApplies g o prep.oIsCreature prep.l4Subtypes
        (mkLayer6InitState mode true o o.printed #[] prep.intrinsicLandMana
          #[infinityStatic (.grantKeywords #[.simple sk] false)] false (0, 0))
        (infinityL6Entry 0 o.id (mode == .keywords) { addKw := #[.simple sk] }) = true := by
      rw [layer6EntryApplies_infinity_iff, hinitRet]
    rw [happ]
    simp only [↓reduceIte]
    have hfinKw : ∀ st, (finalizeLayer6State g mode true o o.printed #[] prep.intrinsicLandMana (some prep.peerStaticsOf) st).kw = st.kw := by
      intro st; unfold finalizeLayer6State
      simp only [hforb, Array.isEmpty_empty, ↓reduceIte]
      cases mode <;> simp
    rw [hfinKw]
    let initSt := mkLayer6InitState mode true o o.printed #[] prep.intrinsicLandMana
      #[infinityStatic (.grantKeywords #[.simple sk] false)] false (0, 0)
    have hres := (applyLayer6Entry_infinity_grants mode true (mode == .keywords) o.isOnBattlefield
      (fun _ => (0, 0)) initSt 0 o.id { addKw := #[.simple sk] }).2.1
    rw [hres]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [KeywordAbility.merge_hasSimple_iff]
    right
    simp [KeywordAbility.hasSimple, keyword_beq_simple_iff]
  have hcur := hkwMode .keywords (fun h => Layer6Mode.noConfusion h)
  have hfast := hkwMode .full (fun h => Layer6Mode.noConfusion h)
  have hfull : KeywordAbility.hasSimple (g.evalLayer6 o).kw sk = true := by
    rw [← evalLayer6Fast_kw g o]
    exact hfast
  have hmem : KeywordAbility.simple sk ∈ g.currentKeywords o := by
    have := hcur
    unfold currentKeywords
    rw [KeywordAbility.hasSimple_eq_any_list, List.any_eq_true] at this
    rcases this with ⟨k, hkMem, hkEq⟩
    have hk : k = .simple sk := (keyword_beq_simple_iff k sk).mp hkEq
    subst hk
    exact Array.mem_def.mpr hkMem
  exact ⟨hcur, hmem, hfast, hfull⟩

/-- CR 702.186a–b / CR 701.64b / CR 613.1f: End-to-end harnessed battlefield triggered-ability
grant (the exact structure of *The Soul Stone*, *The Mind Stone*, and *The Terminus of Return*).
On a battlefield `g.battlefield = #[o]`, once `o` with `infinityStatic (.grantTriggered #[tr])`
is harnessed (`o.status.harnessed = true`), `tr ∈ g.triggeredAbilities o` and
`tr ∈ (g.evalLayer6 o).triggers` (with exact equality `o.printed.triggeredAbilities ++ #[tr]`
when `o` has no printed keywords and was not cast for Evoke). -/
theorem evalLayer6_singleton_infinity_harnessed_triggered (g : Game) (o : GameObject)
    (tr : TriggeredAbility)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hhar : o.status.harnessed = true)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic (.grantTriggered #[tr])])
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    tr ∈ g.triggeredAbilities o ∧
    tr ∈ (g.evalLayer6 o).triggers ∧
    (o.printed.keywords = #[] → GameEvent.castForEvoke g.events o.id = false →
      g.triggeredAbilities o = o.printed.triggeredAbilities ++ #[tr]) := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hfdm : isFaceDownMasked o = false := by simp [isFaceDownMasked, hfd]
  have hfde : isFaceDownExiled o = false := by simp [isFaceDownExiled, hfd]
  have hbc : g.baseCard o = o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hcvNotRoom : (g.copiableValues o).isRoomCard = false := by
    unfold copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hnoBasic : staticIsBasicLandSet 3 (infinityStatic (.grantTriggered #[tr])) = false :=
    staticIsBasicLandSet_infinity_grantTriggered 3 #[tr]
  have hnoCant : staticTransitivelyGrants staticHasCantHaveKeywords 3
      (infinityStatic (.grantTriggered #[tr])) = false :=
    staticTransitivelyGrants_infinity_grantTriggered staticHasCantHaveKeywords 3 #[tr]
  have hforb : ∀ peerStaticsOf?, cantHaveForbiddenKeywords g peerStaticsOf? o = #[] :=
    fun peerStaticsOf? =>
      cantHaveForbiddenKeywords_singleton_infinity_empty g peerStaticsOf? o
        (.grantTriggered #[tr]) hbf hcmd heff hfd hnotRoom hostat hnoCant
  have hrelTr : (if Layer6Mode.full == .full then staticAffectsAnyL6
      else if (Layer6Mode.full != .statics || (scanLayer6Board g {} #[o] #[] .full o false).hasBoardKwDepL6) then
        staticAffectsKeywordsL6
      else staticGrantsOrStripsStatic) (infinityStatic (.grantTriggered #[tr])) = true := by
    simpa using staticAffectsAnyL6_infinity_grantTriggered #[tr]
  have hprep := evalLayer6Prepare_singleton_infinity_harnessed g .full
    (some (fun need m x => evalLayer6Aux g need m 1 x)) o (.grantTriggered #[tr])
    { addTriggers := #[tr] } hbfOn hfd hnotRoom hostat hnoBasic hcnts hsus hblitz hdash hbf hcmd hgy heff
    hrelTr
    (fun pk pe pl => extractContinuousL6_infinity_harnessed_grantTriggered g o _ #[tr] rfl
      hbfOn hhar _ (some pk) (some pe) pl false)
    (fun _ _ _ _ => rfl) (by simp) rfl rfl rfl rfl rfl (fun _ => by simp)
  rcases hprep with ⟨hp, hm, ht, hmap⟩
  have htrPrep : (evalLayer6Prepare g .full
      (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).trackKw = true := by
    unfold evalLayer6Prepare evalLayer6PrepareCore; rfl
  have hfastEq : ∃ prefixTrigs, g.triggeredAbilities o = prefixTrigs ++ #[tr] ∧
      (o.printed.keywords = #[] → GameEvent.castForEvoke g.events o.id = false →
        prefixTrigs = o.printed.triggeredAbilities) := by
    unfold triggeredAbilities evalLayer6Fast evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbc]
    generalize evalLayer6Prepare g .full (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed = prep at hp hm ht hmap htrPrep ⊢
    unfold runLayer6Entries
    rw [hp]
    simp only [array_singleton_isEmpty, array_singleton_size, array_singleton_get0, l6mode_beq_full_kw,
      beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, ↓reduceDIte,
      hcvNotRoom, Bool.and_false, Bool.false_eq_true, hm, ht, hmap, htrPrep]
    have hinitRet : (mkLayer6InitState .full true o o.printed #[] prep.intrinsicLandMana
        #[infinityStatic (.grantTriggered #[tr])] false (0, 0)).retainsBase = true := rfl
    have happ : layer6EntryApplies g o prep.oIsCreature prep.l4Subtypes
        (mkLayer6InitState .full true o o.printed #[] prep.intrinsicLandMana
          #[infinityStatic (.grantTriggered #[tr])] false (0, 0))
        (infinityL6Entry 0 o.id false { addTriggers := #[tr] }) = true := by
      rw [layer6EntryApplies_infinity_iff, hinitRet]
    rw [happ]
    simp only [↓reduceIte]
    let initSt := mkLayer6InitState .full true o o.printed #[] prep.intrinsicLandMana
      #[infinityStatic (.grantTriggered #[tr])] false (0, 0)
    have htrigs : (applyLayer6Entry .full true o.isOnBattlefield (fun _ => (0, 0))
        initSt (infinityL6Entry 0 o.id false { addTriggers := #[tr] })).triggers = #[tr] := by
      have h := (applyLayer6Entry_infinity_grants .full true false o.isOnBattlefield
        (fun _ => (0, 0)) initSt 0 o.id { addTriggers := #[tr] }).2.2.1
      rw [h]; rfl
    unfold finalizeLayer6State
    simp only [hforb, array_nil_isEmpty, ite_self, l6mode_beq_full_st, l6mode_beq_full_full,
      l6mode_bne, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, by rw [htrigs], ?_⟩
    intro hkw0 hevoke
    have hres0 : resolveProtectionKeywords o #[] false = #[] := rfl
    have hkwRes : (applyLayer6Entry .full true o.isOnBattlefield (fun _ => (0, 0))
        initSt (infinityL6Entry 0 o.id false { addTriggers := #[tr] })).kw = #[] := by
      have h := (applyLayer6Entry_infinity_grants .full true false o.isOnBattlefield
        (fun _ => (0, 0)) initSt 0 o.id { addTriggers := #[tr] }).2.1
      rw [h]
      simp [initSt, mkLayer6InitState, hkw0, hres0]
      rfl
    have hoffRes : (applyLayer6Entry .full true o.isOnBattlefield (fun _ => (0, 0))
        initSt (infinityL6Entry 0 o.id false { addTriggers := #[tr] })).offspringInstances = #[] := by
      unfold applyLayer6Entry applyLayer6Removal
      simp [initSt, mkLayer6InitState, hkw0, hres0, extractOffspringInstances]
    have hretRes : (applyLayer6Entry .full true o.isOnBattlefield (fun _ => (0, 0))
        initSt (infinityL6Entry 0 o.id false { addTriggers := #[tr] })).retainsBase = true := rfl
    dsimp only [initSt] at hkwRes hoffRes hretRes
    have hevFast : castForEvokeFast g o.id = false := by
      unfold castForEvokeFast; dsimp only; split
      · rfl
      · exact hevoke
    simp [hkwRes, hoffRes, hretRes, hevFast, hostat,
      StaticAbility.anyReplacement, offspringTriggersFor,
      expandedKeywordTriggers, backupTriggersFor]
  rcases hfastEq with ⟨pre, hEq, hpre⟩
  have hmemFast : tr ∈ g.triggeredAbilities o := by rw [hEq]; simp
  have hmemFull : tr ∈ (g.evalLayer6 o).triggers := by
    rw [← evalLayer6Fast_triggers g o]
    exact hmemFast
  exact ⟨hmemFast, hmemFull, fun hkw0 hev => by rw [hEq, hpre hkw0 hev]⟩

/-- CR 702.186a–b / CR 701.64b / CR 605.1a / CR 613.1f: End-to-end harnessed battlefield
activated-ability grant (including non-mana activated abilities and fixed mana abilities).
On a battlefield `g.battlefield = #[o]`, once `o` with `infinityStatic (.grantActivated #[ab])`
is harnessed (`o.status.harnessed = true`), `ab ∈ (g.evalLayer6Fast o).activated` and
`ab ∈ (g.evalLayer6 o).activated` (and for `ActivatedAbility.manaAbility (.fixed #[mt])`,
`g.grantedManaAbilities o = #[mt]` and `g.objectHasManaAbility o = true`). -/
theorem evalLayer6_singleton_infinity_harnessed_activated_nonMana (g : Game) (o : GameObject)
    (ab : ActivatedAbility) (hnoMana : ab.manaProduction? = none)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hhar : o.status.harnessed = true)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic (.grantActivated #[ab])])
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    ab ∈ (g.evalLayer6Fast o).activated ∧
    ab ∈ (g.evalLayer6 o).activated ∧
    (o.printed.keywords = #[] → (g.evalLayer4Full o (some {})).types.contains .land = false →
      (g.evalLayer6Fast o).activated = o.printed.activatedAbilities ++ #[ab]) := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hfdm : isFaceDownMasked o = false := by simp [isFaceDownMasked, hfd]
  have hfde : isFaceDownExiled o = false := by simp [isFaceDownExiled, hfd]
  have hbc : g.baseCard o = o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hcvNotRoom : (g.copiableValues o).isRoomCard = false := by
    unfold copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hnoBasic : staticIsBasicLandSet 3 (infinityStatic (.grantActivated #[ab])) = false :=
    staticIsBasicLandSet_infinity_grantActivated 3 #[ab]
  have hnoCant : staticTransitivelyGrants staticHasCantHaveKeywords 3
      (infinityStatic (.grantActivated #[ab])) = false :=
    staticTransitivelyGrants_infinity_grantActivated staticHasCantHaveKeywords 3 #[ab]
  have hforb : ∀ peerStaticsOf?, cantHaveForbiddenKeywords g peerStaticsOf? o = #[] :=
    fun peerStaticsOf? =>
      cantHaveForbiddenKeywords_singleton_infinity_empty g peerStaticsOf? o
        (.grantActivated #[ab]) hbf hcmd heff hfd hnotRoom hostat hnoCant
  have hrelAct : (if Layer6Mode.full == .full then staticAffectsAnyL6
      else if (Layer6Mode.full != .statics || (scanLayer6Board g {} #[o] #[] .full o false).hasBoardKwDepL6) then
        staticAffectsKeywordsL6
      else staticGrantsOrStripsStatic) (infinityStatic (.grantActivated #[ab])) = true := by
    simpa using staticAffectsAnyL6_infinity_grantActivated #[ab]
  have hprep := evalLayer6Prepare_singleton_infinity_harnessed g .full
    (some (fun need m x => evalLayer6Aux g need m 1 x)) o (.grantActivated #[ab])
    { addActivated := #[ab] } hbfOn hfd hnotRoom hostat hnoBasic hcnts hsus hblitz hdash hbf hcmd hgy heff
    hrelAct
    (fun pk pe pl => extractContinuousL6_infinity_harnessed_grantActivated_nonMana g o _ ab hnoMana
      hbfOn hhar _ (some pk) (some pe) pl false)
    (fun _ _ _ _ => rfl) (by simp) rfl rfl rfl rfl rfl (fun _ => by simp)
  rcases hprep with ⟨hp, hm, ht, hmap⟩
  have htrPrep : (evalLayer6Prepare g .full
      (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).trackKw = true := by
    unfold evalLayer6Prepare evalLayer6PrepareCore; rfl
  have hlandIf : (g.evalLayer4Full o (some {})).types.contains .land = false → (evalLayer6Prepare g .full
      (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).intrinsicLandMana = #[] := by
    intro hnotL
    unfold evalLayer6Prepare evalLayer6PrepareCore
    dsimp only
    have hsc := scanLayer6Board_singleton_infinity g .full o (.grantActivated #[ab]) hbfOn hfd hnotRoom hostat hnoBasic hgy
    rcases hsc with ⟨hbas, _, _, _⟩
    simp [hbf, hcmd, hls, hbfOn, hnotL]
  have hfastEq : ∃ pre, (g.evalLayer6Fast o).activated = pre ++ #[ab] ∧
      (o.printed.keywords = #[] → (g.evalLayer4Full o (some {})).types.contains .land = false → pre = o.printed.activatedAbilities) := by
    unfold evalLayer6Fast evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbc]
    generalize evalLayer6Prepare g .full (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed = prep at hp hm ht hmap htrPrep hlandIf ⊢
    unfold runLayer6Entries
    rw [hp]
    simp only [array_singleton_isEmpty, array_singleton_size, array_singleton_get0, l6mode_beq_full_kw,
      beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, ↓reduceDIte,
      hcvNotRoom, Bool.and_false, Bool.false_eq_true, hm, ht, hmap, htrPrep]
    have hinitRet : (mkLayer6InitState .full true o o.printed #[] prep.intrinsicLandMana
        #[infinityStatic (.grantActivated #[ab])] false (0, 0)).retainsBase = true := rfl
    have happ : layer6EntryApplies g o prep.oIsCreature prep.l4Subtypes
        (mkLayer6InitState .full true o o.printed #[] prep.intrinsicLandMana
          #[infinityStatic (.grantActivated #[ab])] false (0, 0))
        (infinityL6Entry 0 o.id false { addActivated := #[ab] }) = true := by
      rw [layer6EntryApplies_infinity_iff, hinitRet]
    rw [happ]
    simp only [↓reduceIte]
    let initSt := mkLayer6InitState .full true o o.printed #[] prep.intrinsicLandMana
      #[infinityStatic (.grantActivated #[ab])] false (0, 0)
    have hact : (applyLayer6Entry .full true o.isOnBattlefield (fun _ => (0, 0))
        initSt (infinityL6Entry 0 o.id false { addActivated := #[ab] })).activated = #[ab] := by
      have h := (applyLayer6Entry_infinity_grants .full true false o.isOnBattlefield
        (fun _ => (0, 0)) initSt 0 o.id { addActivated := #[ab] }).2.2.2.1
      rw [h]; rfl
    unfold finalizeLayer6State
    simp only [hforb, array_nil_isEmpty, ite_self, l6mode_beq_full_st, l6mode_beq_full_full,
      l6mode_bne, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, by rw [hact], ?_⟩
    intro hkw0 hnotLand
    have hlandEmpty := hlandIf hnotLand
    have hres0 : resolveProtectionKeywords o #[] false = #[] := rfl
    have hkwRes : (applyLayer6Entry .full true o.isOnBattlefield (fun _ => (0, 0))
        initSt (infinityL6Entry 0 o.id false { addActivated := #[ab] })).kw = #[] := by
      have h := (applyLayer6Entry_infinity_grants .full true false o.isOnBattlefield
        (fun _ => (0, 0)) initSt 0 o.id { addActivated := #[ab] }).2.1
      rw [h]
      simp [initSt, mkLayer6InitState, hkw0, hres0]
      rfl
    have hretRes : (applyLayer6Entry .full true o.isOnBattlefield (fun _ => (0, 0))
        initSt (infinityL6Entry 0 o.id false { addActivated := #[ab] })).retainsBase = true := rfl
    dsimp only [initSt] at hkwRes hretRes
    rw [hlandEmpty] at hkwRes hretRes ⊢
    simp [hkwRes, hretRes]
  rcases hfastEq with ⟨pre, hEq, hpre⟩
  have hmemFast : ab ∈ (g.evalLayer6Fast o).activated := by rw [hEq]; simp
  have hmemFull : ab ∈ (g.evalLayer6 o).activated := by
    rw [← evalLayer6Fast_activated g o]
    exact hmemFast
  exact ⟨hmemFast, hmemFull, fun hkw0 hnl => by rw [hEq, hpre hkw0 hnl]⟩

/-- CR 702.186a–b / CR 701.64b / CR 605.1a / CR 613.1f: End-to-end harnessed battlefield
mana-ability grant (`∞ — {T}: Add {c}.`). Once `o` is harnessed, `g.grantedManaAbilities o = #[mt]`,
`ActivatedAbility.manaAbility (.fixed #[mt]) ∈ (g.evalLayer6Fast o).activated`, and
`g.objectHasManaAbility o = true`. -/
theorem evalLayer6_singleton_infinity_harnessed_fixedMana (g : Game) (o : GameObject)
    (mt : ManaType)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hhar : o.status.harnessed = true)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic (.grantActivated #[ActivatedAbility.manaAbility (.fixed #[mt])])])
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let ab := ActivatedAbility.manaAbility (.fixed #[mt])
    ab ∈ (g.evalLayer6Fast o).activated ∧
    g.grantedManaAbilities o = #[mt] ∧
    g.objectHasManaAbility o = true := by
  intro ab
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hfdm : isFaceDownMasked o = false := by simp [isFaceDownMasked, hfd]
  have hfde : isFaceDownExiled o = false := by simp [isFaceDownExiled, hfd]
  have hbc : g.baseCard o = o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hcvNotRoom : (g.copiableValues o).isRoomCard = false := by
    unfold copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hnoBasic : staticIsBasicLandSet 3 (infinityStatic (.grantActivated #[ab])) = false :=
    staticIsBasicLandSet_infinity_grantActivated 3 #[ab]
  have hnoCant : staticTransitivelyGrants staticHasCantHaveKeywords 3
      (infinityStatic (.grantActivated #[ab])) = false :=
    staticTransitivelyGrants_infinity_grantActivated staticHasCantHaveKeywords 3 #[ab]
  have hforb : ∀ peerStaticsOf?, cantHaveForbiddenKeywords g peerStaticsOf? o = #[] :=
    fun peerStaticsOf? =>
      cantHaveForbiddenKeywords_singleton_infinity_empty g peerStaticsOf? o
        (.grantActivated #[ab]) hbf hcmd heff hfd hnotRoom hostat hnoCant
  have hrelMana : (if Layer6Mode.full == .full then staticAffectsAnyL6
      else if (Layer6Mode.full != .statics || (scanLayer6Board g {} #[o] #[] .full o false).hasBoardKwDepL6) then
        staticAffectsKeywordsL6
      else staticGrantsOrStripsStatic) (infinityStatic (.grantActivated #[ab])) = true := by
    simpa using staticAffectsAnyL6_infinity_grantActivated #[ab]
  have hprep := evalLayer6Prepare_singleton_infinity_harnessed g .full
    (some (fun need m x => evalLayer6Aux g need m 1 x)) o (.grantActivated #[ab])
    { addActivated := #[ab], addMana := #[mt] } hbfOn hfd hnotRoom hostat hnoBasic hcnts hsus hblitz hdash
    hbf hcmd hgy heff hrelMana
    (fun pk pe pl => extractContinuousL6_infinity_harnessed_grantActivated_fixedMana g o _ mt
      hbfOn hhar _ (some pk) (some pe) pl false)
    (fun _ _ _ _ => rfl) (by simp) rfl rfl rfl rfl rfl (fun _ => by simp)
  rcases hprep with ⟨hp, hm, ht, hmap⟩
  have htrPrep : (evalLayer6Prepare g .full
      (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed).trackKw = true := by
    unfold evalLayer6Prepare evalLayer6PrepareCore; rfl
  have hfast : ab ∈ (g.evalLayer6Fast o).activated ∧ (g.evalLayer6Fast o).manaGrants = #[mt] := by
    unfold evalLayer6Fast evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbc]
    generalize evalLayer6Prepare g .full (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed = prep at hp hm ht hmap htrPrep ⊢
    unfold runLayer6Entries
    rw [hp]
    simp only [array_singleton_isEmpty, array_singleton_size, array_singleton_get0, l6mode_beq_full_kw,
      beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, ↓reduceDIte,
      hcvNotRoom, Bool.and_false, Bool.false_eq_true, hm, ht, hmap, htrPrep]
    have hinitRet : (mkLayer6InitState .full true o o.printed #[] prep.intrinsicLandMana
        #[infinityStatic (.grantActivated #[ab])] false (0, 0)).retainsBase = true := rfl
    have happ : layer6EntryApplies g o prep.oIsCreature prep.l4Subtypes
        (mkLayer6InitState .full true o o.printed #[] prep.intrinsicLandMana
          #[infinityStatic (.grantActivated #[ab])] false (0, 0))
        (infinityL6Entry 0 o.id false { addActivated := #[ab], addMana := #[mt] }) = true := by
      rw [layer6EntryApplies_infinity_iff, hinitRet]
    rw [happ]
    simp only [↓reduceIte]
    let initSt := mkLayer6InitState .full true o o.printed #[] prep.intrinsicLandMana
      #[infinityStatic (.grantActivated #[ab])] false (0, 0)
    have hact : (applyLayer6Entry .full true o.isOnBattlefield (fun _ => (0, 0))
        initSt (infinityL6Entry 0 o.id false { addActivated := #[ab], addMana := #[mt] })).activated = #[ab] := by
      have h := (applyLayer6Entry_infinity_grants .full true false o.isOnBattlefield
        (fun _ => (0, 0)) initSt 0 o.id { addActivated := #[ab], addMana := #[mt] }).2.2.2.1
      rw [h]; rfl
    have hmg : (applyLayer6Entry .full true o.isOnBattlefield (fun _ => (0, 0))
        initSt (infinityL6Entry 0 o.id false { addActivated := #[ab], addMana := #[mt] })).manaGrants = #[mt] := by
      unfold applyLayer6Entry applyLayer6Removal pushUniqMana
      dsimp only [infinityL6Entry, initSt, mkLayer6InitState]
      simp [l6mode_beq_full_kw, l6mode_beq_full_st, Array.contains]
    unfold finalizeLayer6State
    simp only [hforb, array_nil_isEmpty, ite_self, l6mode_beq_full_st, l6mode_beq_full_full,
      l6mode_bne, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [hact]; simp, hmg⟩
  refine ⟨hfast.1, ?_, ?_⟩
  · unfold grantedManaAbilities
    simp [hbfOn, hlki, hfast.2]
  · unfold objectHasManaAbility
    simp [hfast.2]

/-- CR 702.186a–b / CR 701.64b / CR 613.1f: End-to-end harnessed battlefield static-ability
grant (`∞ — [Static ability]`). On a battlefield `g.battlefield = #[o]`, once `o` with
`infinityStatic (.grantStatic #[sa])` is harnessed (`o.status.harnessed = true`)—for any static
ability `sa` that does not set a basic land type, grant `cantHaveKeywords`, or emit a recursive
self-delta—`g.staticAbilities o = #[infinityStatic (.grantStatic #[sa]), sa]` and
`sa ∈ g.staticAbilities o`. -/
theorem evalLayer6_singleton_infinity_harnessed_static (g : Game) (o : GameObject)
    (sa : StaticAbility)
    (hlki : o.isLkiSnapshot = false)
    (hbfOn : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hhar : o.status.harnessed = true)
    (hnotRoom : o.printed.isRoomCard = false)
    (hostat : o.printed.staticAbilities = #[infinityStatic (.grantStatic #[sa])])
    (hnoBasic : staticIsBasicLandSet 3 (infinityStatic (.grantStatic #[sa])) = false)
    (hnoCant : staticTransitivelyGrants staticHasCantHaveKeywords 3
      (infinityStatic (.grantStatic #[sa])) = false)
    (hnoSelf : ∀ (trackKw : Bool) (peerKwOf : GameObject → Array KeywordAbility)
                 (peerHasKwExtra : GameObject → KeywordTag → Bool),
      g.extractContinuousL6 o ((g.controllerOf o).getD o.owner) o sa .statics trackKw
        (some peerKwOf) (some peerHasKwExtra) = none)
    (hcnts : o.status.counters = #[])
    (hsus : o.status.suspected = false)
    (hblitz : GameEvent.castForBlitz g.events o.id = false)
    (hdash : GameEvent.castForDash g.events o.id = false)
    (hbf : g.battlefield = #[o])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    g.staticAbilities o = #[infinityStatic (.grantStatic #[sa]), sa] ∧
    sa ∈ g.staticAbilities o := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hfdm : isFaceDownMasked o = false := by simp [isFaceDownMasked, hfd]
  have hfde : isFaceDownExiled o = false := by simp [isFaceDownExiled, hfd]
  have hbc : g.baseCard o = o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hcvNotRoom : (g.copiableValues o).isRoomCard = false := by
    unfold copiableValues unmaskedCopiableValues
    simp [hlki, hls, hfdm, hfde, hnotRoom]
  have hforb : ∀ peerStaticsOf?, cantHaveForbiddenKeywords g peerStaticsOf? o = #[] :=
    fun peerStaticsOf? =>
      cantHaveForbiddenKeywords_singleton_infinity_empty g peerStaticsOf? o
        (.grantStatic #[sa]) hbf hcmd heff hfd hnotRoom hostat hnoCant
  have hrel : (if (Layer6Mode.statics == .full) then staticAffectsAnyL6
      else if (Layer6Mode.statics != .statics || (scanLayer6Board g {} #[o] #[] .statics o false).hasBoardKwDepL6) then
        staticAffectsKeywordsL6
      else staticGrantsOrStripsStatic) (infinityStatic (.grantStatic #[sa])) = true := by
    cases (scanLayer6Board g {} #[o] #[] .statics o false).hasBoardKwDepL6 with
    | true => simpa using staticAffectsKeywordsL6_infinity_grantStatic #[sa]
    | false => simpa using staticGrantsOrStripsStatic_infinity_grantStatic #[sa]
  have hprep := evalLayer6Prepare_singleton_infinity_harnessed g .statics
    (some (fun need m x => evalLayer6Aux g need m 1 x)) o (.grantStatic #[sa])
    { addStatics := #[sa] } hbfOn hfd hnotRoom hostat hnoBasic hcnts hsus hblitz hdash hbf hcmd hgy heff
    hrel
    (fun pk pe pl => extractContinuousL6_infinity_harnessed_grantStatic g o _ #[sa] rfl
      hbfOn hhar .statics _ (some pk) (some pe) pl false)
    (fun pk pe pl hpl => by
      rw [hpl rfl]
      simp [Array.filterMap, hnoSelf])
    (by simp) rfl rfl rfl rfl rfl (fun _ => by simp)
  rcases hprep with ⟨hp, hm, ht, hmap⟩
  have heq : g.staticAbilities o = #[infinityStatic (.grantStatic #[sa]), sa] := by
    unfold staticAbilities evalLayer6Aux evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte, hbc]
    generalize evalLayer6Prepare g .statics (some (fun need m x => evalLayer6Aux g need m 1 x)) o o.printed = prep at hp hm ht hmap ⊢
    unfold runLayer6Entries
    rw [hp]
    simp only [array_singleton_isEmpty, array_singleton_size, array_singleton_get0, l6mode_beq_st_kw,
      beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte, ↓reduceDIte,
      hcvNotRoom, Bool.and_false, Bool.false_eq_true, hm, ht, hmap]
    have hinitRet : (mkLayer6InitState .statics prep.trackKw o o.printed #[] prep.intrinsicLandMana
        #[infinityStatic (.grantStatic #[sa])] false (0, 0)).retainsBase = true := by
      unfold mkLayer6InitState
      cases prep.trackKw <;> rfl
    have happ : layer6EntryApplies g o prep.oIsCreature prep.l4Subtypes
        (mkLayer6InitState .statics prep.trackKw o o.printed #[] prep.intrinsicLandMana
          #[infinityStatic (.grantStatic #[sa])] false (0, 0))
        (infinityL6Entry 0 o.id false { addStatics := #[sa] }) = true := by
      rw [layer6EntryApplies_infinity_iff, hinitRet]
    rw [happ]
    simp only [↓reduceIte]
    have hfinStat : ∀ tk st, (finalizeLayer6State g .statics tk o o.printed #[] prep.intrinsicLandMana (some prep.peerStaticsOf) st).staticsWithTs = st.staticsWithTs := by
      intro tk st; unfold finalizeLayer6State
      cases tk <;> simp [hforb]
    rw [hfinStat]
    let initSt := mkLayer6InitState .statics prep.trackKw o o.printed #[] prep.intrinsicLandMana
      #[infinityStatic (.grantStatic #[sa])] false (0, 0)
    have hst := (applyLayer6Entry_infinity_grants .statics prep.trackKw false o.isOnBattlefield
      (fun _ => (0, 0)) initSt 0 o.id { addStatics := #[sa] }).2.2.2.2
    rw [hst]
    simp only [l6mode_beq_st_kw, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    unfold initSt mkLayer6InitState
    cases prep.trackKw <;> simp
  exact ⟨heq, by rw [heq]; simp⟩

/-! ### 7. CR 702.186a–b / CR 400.7 / CR 701.64b / CR 702.26b,d / CR 707.2 / CR 712.15 — Lifecycle Interactions -/

/-- CR 702.186a–b / CR 701.64b / CR 707.2: On a clean copy-free object `o`, `copiableValues`
is independent of `o.status.harnessed` (harnessed is not copiable), while preserving any
printed `infinityStatic mod` on a face-up object. -/
theorem copiableValues_infinity_not_harnessed (g : Game) (o : GameObject) (mod : ContinuousModification)
    (b : Bool) (hlki : o.isLkiSnapshot = false) (hfd : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false) (hmem : infinityStatic mod ∈ o.printed.staticAbilities) :
    infinityStatic mod ∈ (g.copiableValues { o with status := { o.status with harnessed := b } }).staticAbilities ∧
    g.copiableValues { o with status := { o.status with harnessed := b } } = g.copiableValues o := by
  have hind := copiableValues_harnessed_indep g o b
  refine ⟨?_, hind⟩
  rw [hind]
  unfold copiableValues unmaskedCopiableValues
  simp [hlki, hnoCopy, hfd, isFaceDownMasked, isFaceDownExiled, hmem]

/-- CR 702.186b / CR 701.64b / CR 400.7: Moving a harnessed Infinity permanent to any zone via
`materializeMovedObject` produces a new object with `status.harnessed = false`, immediately
deactivating `extractContinuousL6` for `infinityStatic mod` (both in non-battlefield zones and
upon entering/re-entering the battlefield). -/
theorem materializeMovedObject_infinity_deactivates (g : Game)
    (before after : EventObject) (toZone : Zone) (entersWith : CounterBag)
    (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat) (printed : CardDef)
    (existing? : Option GameObject) (oCtrl : PlayerId) (mod : ContinuousModification)
    (mode : Layer6Mode := .full) (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) :
    let moved := materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?
    moved.status.harnessed = false ∧
    g.extractContinuousL6 moved oCtrl moved (infinityStatic mod) mode trackKw
      peerKwOf? peerHasKwExtra? = none := by
  intro moved
  have hhar : moved.status.harnessed = false :=
    materializeMovedObject_harnessed_false before after toZone entersWith evIdx? newId ts printed existing?
  exact ⟨hhar, extractContinuousL6_infinity_unharnessed_none g moved oCtrl moved mod hhar
    mode trackKw peerKwOf? peerHasKwExtra?⟩

/-- CR 702.186b / CR 701.64b: A newly created object (token or copy) enters via
`applyZoneCreatedEvent` with `status.harnessed = false`, so even if its printed card carries
`infinityStatic mod`, its `∞` ability is inactive (`extractContinuousL6 ... = none`) until the
new permanent itself is harnessed. -/
theorem created_object_infinity_inactive (g : Game) (eo : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat) (oCtrl : PlayerId) (mod : ContinuousModification)
    (mode : Layer6Mode := .full) (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) :
    let g' := g.applyZoneCreatedEvent eo controller evIdx?
    ∃ (idx : Nat) (h : idx < g'.objects.size),
      let newObj := g'.objects[idx]'h
      newObj.id = eo.id.getD ⟨g.nextObjectId⟩ ∧
      newObj.status.harnessed = false ∧
      g'.extractContinuousL6 newObj oCtrl newObj (infinityStatic mod) mode trackKw
        peerKwOf? peerHasKwExtra? = none := by
  intro g'
  rcases applyZoneCreatedEvent_fresh_harnessed_false g eo controller evIdx? with ⟨idx, h, hid, hhar⟩
  refine ⟨idx, h, hid, hhar, ?_⟩
  exact extractContinuousL6_infinity_unharnessed_none g' (g'.objects[idx]'h) oCtrl
    (g'.objects[idx]'h) mod hhar mode trackKw peerKwOf? peerHasKwExtra?

/-- CR 702.186b / CR 701.64b / CR 702.26b,d: Phasing a harnessed battlefield Infinity permanent
out suspends `infinityStatic mod` (`isOnBattlefield = false`, so `extractContinuousL6 = none`
and `extractNonBattlefieldSelfL6 = none`), while preserving `status.harnessed = true`; phasing
it back in immediately restores `extractContinuousL6` to its unconditional Layer-6 delta. -/
theorem phaseOut_phaseIn_infinity_roundtrip (g : Game) (o : GameObject) (oCtrl : PlayerId)
    (mod : ContinuousModification)
    (hzone : o.zone = .battlefield) (hhar : o.status.harnessed = true)
    (mode : Layer6Mode := .full) (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) :
    let oOut : GameObject := { o with status := { o.status with phasedOut := true } }
    let oIn : GameObject := { oOut with status := { oOut.status with phasedOut := false } }
    oOut.status.harnessed = true ∧
    g.extractContinuousL6 oOut oCtrl oOut (infinityStatic mod) mode trackKw peerKwOf? peerHasKwExtra? = none ∧
    g.extractNonBattlefieldSelfL6 oOut oCtrl (infinityStatic mod) mode trackKw peerKwOf? peerHasKwExtra? = none ∧
    oIn.status.harnessed = true ∧
    oIn.isOnBattlefield = true ∧
    g.extractContinuousL6 oIn oCtrl oIn (infinityStatic mod) mode trackKw peerKwOf? peerHasKwExtra? =
      g.extractContinuousL6 oIn oCtrl oIn (.continuous none StaticAbility.scopeSelf mod) mode trackKw
        peerKwOf? peerHasKwExtra? := by
  intro oOut oIn
  have hnonBf : oOut.isOnBattlefield = false := by
    simp [oOut, GameObject.isOnBattlefield]
  have hbfIn : oIn.isOnBattlefield = true := by
    unfold GameObject.isOnBattlefield
    change (o.zone == Zone.battlefield && !false) = true
    rw [hzone]; rfl
  exact ⟨hhar,
    extractContinuousL6_infinity_notOnBattlefield_none g oOut oCtrl oOut mod hnonBf
      mode trackKw peerKwOf? peerHasKwExtra?,
    extractNonBattlefieldSelfL6_infinity_none g oOut oCtrl mod mode trackKw peerKwOf? peerHasKwExtra?,
    hhar, hbfIn,
    extractContinuousL6_infinity_harnessed_eq_unconditional g oIn oCtrl oIn mod hhar
      mode trackKw peerKwOf? peerHasKwExtra?⟩

/-- CR 702.186b / CR 701.64b / CR 701.27c / CR 701.28c / CR 712.15: Transforming or converting
a harnessed permanent preserves `status.harnessed = true` on `g`. -/
theorem transform_preserves_harnessed_infinity (g : Game) (eo : EventObject) (toBack : Bool)
    (idx : Nat) (hidx : idx < g.objects.size) (hhar : (g.objects[idx]'hidx).status.harnessed = true) :
    let g' := g.applyPermanentFaceEvent (.transformed eo toBack)
    ∃ hidx' : idx < g'.objects.size, (g'.objects[idx]'hidx').status.harnessed = true := by
  intro g'
  have hp := applyPermanentFaceEvent_preserves_harnessed g (.transformed eo toBack)
  have hidx' : idx < g'.objects.size := by rw [hp.1]; exact hidx
  refine ⟨hidx', ?_⟩
  rw [(hp.2 idx hidx hidx').2.2, hhar]

/-- CR 701.64b / CR 613.1f: Harnessed is a designation rather than an ability, so creating a
Layer-6 `loseAllAbilities` continuous effect leaves `status.harnessed = true` intact on `o`. -/
theorem loseAllAbilities_preserves_harnessed_infinity (g : Game) (eid : EffectId)
    (sc : ObjectScope) (dur : EffectDuration) (evIdx? : Option Nat)
    (idx : Nat) (hidx : idx < g.objects.size) (hhar : (g.objects[idx]'hidx).status.harnessed = true) :
    let g' := g.applyChange (.rules (.continuousEffect (.created eid (.layered sc (.abilities {} .all) dur)))) evIdx?
    ∃ hidx' : idx < g'.objects.size, (g'.objects[idx]'hidx').status.harnessed = true := by
  intro g'
  have hp := applyChange_loseAllAbilities_preserves_harnessed g eid sc .all dur evIdx?
  have hidx' : idx < g'.objects.size := by rw [hp.1]; exact hidx
  refine ⟨hidx', ?_⟩
  rw [(hp.2 idx hidx hidx').2.2, hhar]

end Game
end Mtg.Engine
