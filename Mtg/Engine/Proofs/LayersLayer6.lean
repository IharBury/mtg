import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 613.1f Layer 6 Keyword Expansion & Zone-Function Proofs (`Mtg.Engine.Proofs.LayersLayer6`)

Re-exports `Mtg.Engine.Proofs.LayersLayer6Agreement` (`evalLayer6Fast_eqUpToStaticTs_evalLayer6`
and all field projections including `evalLayer6Fast_kw`) and proves per-keyword Layer 6 expansion,
zone-function (`keywordFunctionsInZone`, `activatedFunctionsInZone`), and static-query contracts.
-/

namespace Mtg.Engine
namespace Game

/-- CR 702.45a: `expandedKeywordTriggers` expands a single `Bushido N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_bushido_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .bushido n] =
      (KeywordAbility.expand (.counted .bushido n)).triggeredAbilities := rfl

/-- CR 702.45b: `expandedKeywordTriggers` preserves multiplicity for multiple `Bushido` instances
so each triggers separately. -/
theorem expandedKeywordTriggers_bushido_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .bushido n, .counted .bushido m] =
      (KeywordAbility.expand (.counted .bushido n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .bushido m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.45a / 702.178b: Bushido functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_bushido (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .bushido n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.70a: `expandedKeywordTriggers` expands a single `Poisonous N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_poisonous_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .poisonous n] =
      (KeywordAbility.expand (.counted .poisonous n)).triggeredAbilities := rfl

/-- CR 702.70b: `expandedKeywordTriggers` preserves multiplicity for multiple `Poisonous`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_poisonous_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .poisonous n, .counted .poisonous m] =
      (KeywordAbility.expand (.counted .poisonous n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .poisonous m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.70a / 702.178b: Poisonous functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_poisonous (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .poisonous n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.115a: `expandedKeywordTriggers` expands a single `Ingest` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_ingest_singleton :
    expandedKeywordTriggers #[Keyword.ingest] =
      (KeywordAbility.expand Keyword.ingest).triggeredAbilities := rfl

/-- CR 702.115b: `expandedKeywordTriggers` preserves multiplicity for multiple `Ingest`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_ingest_pair :
    expandedKeywordTriggers #[Keyword.ingest, Keyword.ingest] =
      (KeywordAbility.expand Keyword.ingest).triggeredAbilities ++
        (KeywordAbility.expand Keyword.ingest).triggeredAbilities := rfl

/-- CR 113.6 / 702.115a / 702.178b: Ingest functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_ingest (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.ingest = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.68a: `expandedKeywordTriggers` expands a single `Frenzy N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_frenzy_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .frenzy n] =
      (KeywordAbility.expand (.counted .frenzy n)).triggeredAbilities := rfl

/-- CR 702.68b: `expandedKeywordTriggers` preserves multiplicity for multiple `Frenzy`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_frenzy_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .frenzy n, .counted .frenzy m] =
      (KeywordAbility.expand (.counted .frenzy n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .frenzy m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.68a / 702.178b: Frenzy functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_frenzy (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .frenzy n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.130a: `expandedKeywordTriggers` expands a single `Afflict N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_afflict_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .afflict n] =
      (KeywordAbility.expand (.counted .afflict n)).triggeredAbilities := rfl

/-- CR 702.130b: `expandedKeywordTriggers` preserves multiplicity for multiple `Afflict`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_afflict_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .afflict n, .counted .afflict m] =
      (KeywordAbility.expand (.counted .afflict n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .afflict m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.130a / 702.178b: Afflict functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_afflict (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .afflict n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.23a: `expandedKeywordTriggers` expands a single `Rampage N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_rampage_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .rampage n] =
      (KeywordAbility.expand (.counted .rampage n)).triggeredAbilities := rfl

/-- CR 702.23c: `expandedKeywordTriggers` preserves multiplicity for multiple `Rampage`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_rampage_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .rampage n, .counted .rampage m] =
      (KeywordAbility.expand (.counted .rampage n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .rampage m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.23a / 702.178b: Rampage functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_rampage (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .rampage n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.182a: `expandedKeywordTriggers` expands a single `Job select` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_jobSelect_singleton :
    expandedKeywordTriggers #[Keyword.jobSelect] =
      (KeywordAbility.expand Keyword.jobSelect).triggeredAbilities := rfl

/-- CR 113.2c / 702.182a: `expandedKeywordTriggers` preserves multiplicity for multiple
`Job select` instances so each triggers separately. -/
theorem expandedKeywordTriggers_jobSelect_pair :
    expandedKeywordTriggers #[Keyword.jobSelect, Keyword.jobSelect] =
      (KeywordAbility.expand Keyword.jobSelect).triggeredAbilities ++
        (KeywordAbility.expand Keyword.jobSelect).triggeredAbilities := rfl

/-- CR 113.6 / 702.182a / 702.178b: Job select functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_jobSelect (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.jobSelect = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.163a: `expandedKeywordTriggers` expands a single `For Mirrodin!` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_forMirrodin_singleton :
    expandedKeywordTriggers #[Keyword.forMirrodin] =
      (KeywordAbility.expand Keyword.forMirrodin).triggeredAbilities := rfl

/-- CR 113.2c / 702.163a: `expandedKeywordTriggers` preserves multiplicity for multiple
`For Mirrodin!` instances so each triggers separately. -/
theorem expandedKeywordTriggers_forMirrodin_pair :
    expandedKeywordTriggers #[Keyword.forMirrodin, Keyword.forMirrodin] =
      (KeywordAbility.expand Keyword.forMirrodin).triggeredAbilities ++
        (KeywordAbility.expand Keyword.forMirrodin).triggeredAbilities := rfl

/-- CR 113.6 / 702.163a / 702.178b: For Mirrodin! functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_forMirrodin (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.forMirrodin = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.107a: Outlast is an activated ability, not a triggered ability, so
`expandedKeywordTriggers` produces no triggers for it. -/
theorem expandedKeywordTriggers_outlast (c : CostSpec) :
    expandedKeywordTriggers #[.outlast c] = #[] := rfl

private theorem expandAll_singleton_activated (k : KeywordAbility) :
    (KeywordAbility.expandAll #[k]).activatedAbilities =
      (KeywordAbility.expand k).activatedAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList]
  simp [ExpandedKeyword.merge, ExpandedKeyword.empty]

private theorem expandAll_pair_activated (k₁ k₂ : KeywordAbility) :
    (KeywordAbility.expandAll #[k₁, k₂]).activatedAbilities =
      (KeywordAbility.expand k₁).activatedAbilities ++
        (KeywordAbility.expand k₂).activatedAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList]
  simp [ExpandedKeyword.merge, ExpandedKeyword.empty]

/-- CR 702.107a: `KeywordAbility.expandAll` expands a single `Outlast [cost]` into its
`ActivatedAbility.outlastAbility`. -/
theorem expandAll_outlast_singleton (c : CostSpec) :
    (KeywordAbility.expandAll #[.outlast c]).activatedAbilities =
      #[ActivatedAbility.outlastAbility c] :=
  expandAll_singleton_activated (.outlast c)

/-- CR 113.2c / 702.107a: `KeywordAbility.expandAll` preserves multiple `Outlast` instances in
order so each functions as a separate activated ability. -/
theorem expandAll_outlast_pair (c₁ c₂ : CostSpec) :
    (KeywordAbility.expandAll #[.outlast c₁, .outlast c₂]).activatedAbilities =
      #[ActivatedAbility.outlastAbility c₁, ActivatedAbility.outlastAbility c₂] :=
  expandAll_pair_activated (.outlast c₁) (.outlast c₂)

/-- CR 113.6 / 702.107a / 702.178b: Outlast functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_outlast (zk : ZoneKind) (c : CostSpec) :
    keywordFunctionsInZone zk (.outlast c) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.46a: `expandedKeywordTriggers` expands a single `Soulshift N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_soulshift_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .soulshift n] =
      (KeywordAbility.expand (.counted .soulshift n)).triggeredAbilities := rfl

/-- CR 702.46b: `expandedKeywordTriggers` preserves multiplicity for multiple `Soulshift`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_soulshift_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .soulshift n, .counted .soulshift m] =
      (KeywordAbility.expand (.counted .soulshift n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .soulshift m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.46a / 702.178b: Soulshift functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_soulshift (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .soulshift n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.32a: `expandedKeywordTriggers` expands a single `Fading N` instance into its
`KeywordAbility.expand` upkeep triggered ability. -/
theorem expandedKeywordTriggers_fading_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .fading n] =
      (KeywordAbility.expand (.counted .fading n)).triggeredAbilities := rfl

/-- CR 113.2c: `expandedKeywordTriggers` preserves multiplicity for multiple `Fading`
instances so each triggers separately at the beginning of your upkeep. -/
theorem expandedKeywordTriggers_fading_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .fading n, .counted .fading m] =
      (KeywordAbility.expand (.counted .fading n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .fading m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.32a / 702.178b: Fading's upkeep trigger functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_fading (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .fading n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.105a: `expandedKeywordTriggers` expands a single `Dethrone` instance into its
`KeywordAbility.expand` attack triggered ability. -/
theorem expandedKeywordTriggers_dethrone_singleton :
    expandedKeywordTriggers #[Keyword.dethrone] =
      (KeywordAbility.expand Keyword.dethrone).triggeredAbilities := rfl

/-- CR 702.105b: `expandedKeywordTriggers` preserves multiplicity for multiple `Dethrone`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_dethrone_pair :
    expandedKeywordTriggers #[Keyword.dethrone, Keyword.dethrone] =
      (KeywordAbility.expand Keyword.dethrone).triggeredAbilities ++
        (KeywordAbility.expand Keyword.dethrone).triggeredAbilities := rfl

/-- CR 113.6 / 702.105a / 702.178b: Dethrone functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_dethrone (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.dethrone = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.25a: `expandedKeywordTriggers` expands a single `Flanking` instance into its
`KeywordAbility.expand` declare-blockers triggered ability. -/
theorem expandedKeywordTriggers_flanking_singleton :
    expandedKeywordTriggers #[Keyword.flanking] =
      (KeywordAbility.expand Keyword.flanking).triggeredAbilities := rfl

/-- CR 702.25b: `expandedKeywordTriggers` preserves multiplicity for multiple `Flanking`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_flanking_pair :
    expandedKeywordTriggers #[Keyword.flanking, Keyword.flanking] =
      (KeywordAbility.expand Keyword.flanking).triggeredAbilities ++
        (KeywordAbility.expand Keyword.flanking).triggeredAbilities := rfl

/-- CR 113.6 / 702.25a / 702.178b: Flanking functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_flanking (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.flanking = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.123a: `expandedKeywordTriggers` expands a single `Fabricate N` instance into its
`KeywordAbility.expand` enters-the-battlefield triggered ability. -/
theorem expandedKeywordTriggers_fabricate_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .fabricate n] =
      (KeywordAbility.expand (.counted .fabricate n)).triggeredAbilities := rfl

/-- CR 702.123b: `expandedKeywordTriggers` preserves multiplicity for multiple `Fabricate`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_fabricate_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .fabricate n, .counted .fabricate m] =
      (KeywordAbility.expand (.counted .fabricate n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .fabricate m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.123a / 702.178b: Fabricate functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_fabricate (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .fabricate n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.149a: `expandedKeywordTriggers` expands a single `Training` instance into its
`KeywordAbility.expand` attack triggered ability. -/
theorem expandedKeywordTriggers_training_singleton :
    expandedKeywordTriggers #[Keyword.training] =
      (KeywordAbility.expand Keyword.training).triggeredAbilities := rfl

/-- CR 702.149b: `expandedKeywordTriggers` preserves multiplicity for multiple `Training`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_training_pair :
    expandedKeywordTriggers #[Keyword.training, Keyword.training] =
      (KeywordAbility.expand Keyword.training).triggeredAbilities ++
        (KeywordAbility.expand Keyword.training).triggeredAbilities := rfl

/-- CR 113.6 / 702.149a / 702.178b: Training functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_training (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.training = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.54a–b: Bloodthirst is an ETB static replacement ability and produces no triggered
abilities in `expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_bloodthirst_empty (n : Nat) :
    expandedKeywordTriggers #[.counted .bloodthirst n] = #[] ∧
    expandedKeywordTriggers #[Keyword.bloodthirstX] = #[] :=
  ⟨rfl, rfl⟩

/-- CR 113.6 / 702.54a–b / 702.178b: Bloodthirst functions exclusively on the battlefield
(and during CR 614.12 enters-the-battlefield lookahead). -/
theorem keywordFunctionsInZone_bloodthirst (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .bloodthirst n) = (zk == .battlefield) ∧
    keywordFunctionsInZone zk Keyword.bloodthirstX = (zk == .battlefield) := by
  constructor <;> (cases zk <;> rfl)

/-- CR 702.98a: Unleash represents two static abilities (ETB replacement and conditional
blocking restriction) and produces no triggered abilities in `expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_unleash_empty :
    expandedKeywordTriggers #[Keyword.unleash] = #[] := rfl

/-- CR 113.6 / 702.98a / 702.178b: Unleash functions exclusively on the battlefield (and during
CR 614.12 enters-the-battlefield lookahead); `Max speed — Unleash` does not grant Unleash in
off-battlefield zones. -/
theorem keywordFunctionsInZone_unleash (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.unleash = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.64a: Absorb is a static prevention ability and produces no triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_absorb_empty (n : Nat) :
    expandedKeywordTriggers #[.counted .absorb n] = #[] := rfl

/-- CR 113.6 / 702.64a / 702.178b: Absorb functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_absorb (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .absorb n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.112a: `expandedKeywordTriggers` expands a single `Renown N` instance into its
`KeywordAbility.expand` combat-damage triggered ability. -/
theorem expandedKeywordTriggers_renown_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .renown n] =
      (KeywordAbility.expand (.counted .renown n)).triggeredAbilities := rfl

/-- CR 702.112c: `expandedKeywordTriggers` preserves multiplicity for multiple `Renown`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_renown_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .renown n, .counted .renown m] =
      (KeywordAbility.expand (.counted .renown n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .renown m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.112a / 702.178b: Renown functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_renown (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .renown n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.77a: Reinforce is an activated ability, not a triggered ability, so
`expandedKeywordTriggers` produces no triggers for it. -/
theorem expandedKeywordTriggers_reinforce (n? : Option Nat) (c : CostSpec) :
    expandedKeywordTriggers #[.reinforce n? c] = #[] := rfl

/-- CR 702.77a: `KeywordAbility.expandAll` expands a single `Reinforce N/X—[cost]` into its
`ActivatedAbility.reinforceAbility`. -/
theorem expandAll_reinforce_singleton (n? : Option Nat) (c : CostSpec) :
    (KeywordAbility.expandAll #[.reinforce n? c]).activatedAbilities =
      #[ActivatedAbility.reinforceAbility n? c] :=
  expandAll_singleton_activated (.reinforce n? c)

/-- CR 113.2c / 702.77a: `KeywordAbility.expandAll` preserves multiple `Reinforce` instances in
order so each functions as a separate activated ability. -/
theorem expandAll_reinforce_pair (n₁? n₂? : Option Nat) (c₁ c₂ : CostSpec) :
    (KeywordAbility.expandAll #[.reinforce n₁? c₁, .reinforce n₂? c₂]).activatedAbilities =
      #[ActivatedAbility.reinforceAbility n₁? c₁, ActivatedAbility.reinforceAbility n₂? c₂] :=
  expandAll_pair_activated (.reinforce n₁? c₁) (.reinforce n₂? c₂)

/-- CR 113.6 / 702.77a–b / 702.178b: Reinforce functions from hand in non-battlefield zones
(and is retained on battlefield Layer 6 queries), while `Max speed — Reinforce` does not grant
Reinforce in graveyard, exile, library, or stack zones. -/
theorem keywordFunctionsInZone_reinforce (zk : ZoneKind) (n? : Option Nat) (c : CostSpec) :
    keywordFunctionsInZone zk (.reinforce n? c) = (zk == .battlefield || zk == .hand) := by
  cases zk <;> rfl

/-- CR 113.6 / 702.77a / 702.178b: `activatedFunctionsInZone` matches `keywordFunctionsInZone`
for `ActivatedAbility.reinforceAbility` whenever `c` does not contain a conflicting graveyard
self-exile cost item. -/
theorem activatedFunctionsInZone_reinforceAbility (zk : ZoneKind) (n? : Option Nat) (c : CostSpec)
    (hgy : c.exileSourceFromGraveyard = false) :
    activatedFunctionsInZone zk (ActivatedAbility.reinforceAbility n? c) =
      (zk == .battlefield || zk == .hand) := by
  cases zk with
  | battlefield => rfl
  | hand =>
    cases n? <;> simp [activatedFunctionsInZone, ActivatedAbility.reinforceAbility,
      ActivatedAbility.isFromHand, show (ZoneKind.hand == ZoneKind.hand) = true from rfl]
  | graveyard =>
    have hgy' : (c.append (CostSpec.ofItem (.discard (.exact 1) .self))).exileSourceFromGraveyard = false := by
      simp only [CostSpec.exileSourceFromGraveyard, CostSpec.append, CostSpec.ofItem,
        Array.any_append] at hgy ⊢
      simp [hgy]
    cases n? <;> simp [activatedFunctionsInZone, ActivatedAbility.reinforceAbility,
      ActivatedAbility.isFromGraveyard, hgy'] <;> decide
  | exile =>
    cases n? <;> simp [activatedFunctionsInZone, ActivatedAbility.reinforceAbility,
      ActivatedAbility.isFromExile] <;> decide
  | command | stack | library | ante | outside =>
    cases n? <;> simp [activatedFunctionsInZone, ActivatedAbility.reinforceAbility] <;> decide

/-- CR 702.71a: Transfigure is an activated ability, not a triggered ability, so
`expandedKeywordTriggers` produces no triggers for it. -/
theorem expandedKeywordTriggers_transfigure (c : CostSpec) :
    expandedKeywordTriggers #[.transfigure c] = #[] := rfl

/-- CR 702.71a: `KeywordAbility.expandAll` expands a single `Transfigure [cost]` into its
`ActivatedAbility.transfigureAbility`. -/
theorem expandAll_transfigure_singleton (c : CostSpec) :
    (KeywordAbility.expandAll #[.transfigure c]).activatedAbilities =
      #[ActivatedAbility.transfigureAbility c] :=
  expandAll_singleton_activated (.transfigure c)

/-- CR 113.2c / 702.71a: `KeywordAbility.expandAll` preserves multiple `Transfigure` instances in
order so each functions as a separate activated ability. -/
theorem expandAll_transfigure_pair (c₁ c₂ : CostSpec) :
    (KeywordAbility.expandAll #[.transfigure c₁, .transfigure c₂]).activatedAbilities =
      #[ActivatedAbility.transfigureAbility c₁, ActivatedAbility.transfigureAbility c₂] :=
  expandAll_pair_activated (.transfigure c₁) (.transfigure c₂)

/-- CR 113.6 / 702.71a / 702.178b: Transfigure functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_transfigure (zk : ZoneKind) (c : CostSpec) :
    keywordFunctionsInZone zk (.transfigure c) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 113.6 / 702.71a / 702.178b: `activatedFunctionsInZone` matches `keywordFunctionsInZone`
for `ActivatedAbility.transfigureAbility` whenever `c` does not contain conflicting hand or
graveyard self-removal cost items. -/
theorem activatedFunctionsInZone_transfigureAbility (zk : ZoneKind) (c : CostSpec)
    (hdisc : c.discardSource = false) (hhandEx : c.exileSourceFromHand = false)
    (hgy : c.exileSourceFromGraveyard = false) :
    activatedFunctionsInZone zk (ActivatedAbility.transfigureAbility c) = (zk == .battlefield) := by
  cases zk with
  | battlefield => rfl
  | hand =>
    have hdisc' : (c.append (CostSpec.ofItem (.sacrifice (.exact 1) .self))).discardSource = false := by
      simp only [CostSpec.discardSource, CostSpec.append, CostSpec.ofItem,
        Array.any_append] at hdisc ⊢
      simp [hdisc]
    have hhandEx' : (c.append (CostSpec.ofItem (.sacrifice (.exact 1) .self))).exileSourceFromHand = false := by
      simp only [CostSpec.exileSourceFromHand, CostSpec.append, CostSpec.ofItem,
        Array.any_append] at hhandEx ⊢
      simp [hhandEx]
    simp [activatedFunctionsInZone, ActivatedAbility.transfigureAbility,
      ActivatedAbility.isFromHand, hdisc', hhandEx']
  | graveyard =>
    have hgy' : (c.append (CostSpec.ofItem (.sacrifice (.exact 1) .self))).exileSourceFromGraveyard = false := by
      simp only [CostSpec.exileSourceFromGraveyard, CostSpec.append, CostSpec.ofItem,
        Array.any_append] at hgy ⊢
      simp [hgy]
    simp [activatedFunctionsInZone, ActivatedAbility.transfigureAbility,
      ActivatedAbility.isFromGraveyard, hgy']
  | exile =>
    simp [activatedFunctionsInZone, ActivatedAbility.transfigureAbility,
      ActivatedAbility.isFromExile]
  | command | stack | library | ante | outside =>
    simp [activatedFunctionsInZone, ActivatedAbility.transfigureAbility] <;> rfl

/-- CR 702.53a: Transmute is an activated ability, not a triggered ability, so
`expandedKeywordTriggers` produces no triggers for it. -/
theorem expandedKeywordTriggers_transmute (c : CostSpec) :
    expandedKeywordTriggers #[.transmute c] = #[] := rfl

/-- CR 702.53a: `KeywordAbility.expandAll` expands a single `Transmute [cost]` into its
`ActivatedAbility.transmuteAbility`. -/
theorem expandAll_transmute_singleton (c : CostSpec) :
    (KeywordAbility.expandAll #[.transmute c]).activatedAbilities =
      #[ActivatedAbility.transmuteAbility c] :=
  expandAll_singleton_activated (.transmute c)

/-- CR 113.2c / 702.53a: `KeywordAbility.expandAll` preserves multiple `Transmute` instances in
order so each functions as a separate activated ability. -/
theorem expandAll_transmute_pair (c₁ c₂ : CostSpec) :
    (KeywordAbility.expandAll #[.transmute c₁, .transmute c₂]).activatedAbilities =
      #[ActivatedAbility.transmuteAbility c₁, ActivatedAbility.transmuteAbility c₂] :=
  expandAll_pair_activated (.transmute c₁) (.transmute c₂)

/-- CR 113.6 / 702.53a–b / 702.178b: Transmute functions from hand in non-battlefield zones
(and is retained on battlefield Layer 6 queries), while `Max speed — Transmute` does not grant
Transmute in graveyard, exile, library, or stack zones. -/
theorem keywordFunctionsInZone_transmute (zk : ZoneKind) (c : CostSpec) :
    keywordFunctionsInZone zk (.transmute c) = (zk == .battlefield || zk == .hand) := by
  cases zk <;> rfl

/-- CR 113.6 / 702.53a / 702.178b: `activatedFunctionsInZone` matches `keywordFunctionsInZone`
for `ActivatedAbility.transmuteAbility` whenever `c` does not contain a conflicting graveyard
self-exile cost item. -/
theorem activatedFunctionsInZone_transmuteAbility (zk : ZoneKind) (c : CostSpec)
    (hgy : c.exileSourceFromGraveyard = false) :
    activatedFunctionsInZone zk (ActivatedAbility.transmuteAbility c) =
      (zk == .battlefield || zk == .hand) := by
  cases zk with
  | battlefield => rfl
  | hand =>
    simp [activatedFunctionsInZone, ActivatedAbility.transmuteAbility,
      ActivatedAbility.isFromHand, show (ZoneKind.hand == ZoneKind.hand) = true from rfl]
  | graveyard =>
    have hgy' : (c.append (CostSpec.ofItem (.discard (.exact 1) .self))).exileSourceFromGraveyard = false := by
      simp only [CostSpec.exileSourceFromGraveyard, CostSpec.append, CostSpec.ofItem,
        Array.any_append] at hgy ⊢
      simp [hgy]
    simp [activatedFunctionsInZone, ActivatedAbility.transmuteAbility,
      ActivatedAbility.isFromGraveyard, hgy'] <;> decide
  | exile =>
    simp [activatedFunctionsInZone, ActivatedAbility.transmuteAbility,
      ActivatedAbility.isFromExile] <;> decide
  | command | stack | library | ante | outside =>
    simp [activatedFunctionsInZone, ActivatedAbility.transmuteAbility] <;> decide

/-- CR 702.42a: Entwine is a static ability of modal spells, not a triggered ability, so
`expandedKeywordTriggers` produces no triggers for it. -/
theorem expandedKeywordTriggers_entwine (c : CostSpec) :
    expandedKeywordTriggers #[.entwine c] = #[] := rfl

/-- CR 702.42a / 113.6 / 702.178b: Entwine functions on the stack and in castable zones
(as well as on the battlefield for Layer 6 inspection), and not in `.ante` or `.outside`. -/
theorem keywordFunctionsInZone_entwine (zk : ZoneKind) (c : CostSpec) :
    keywordFunctionsInZone zk (.entwine c) =
      (zk == .battlefield || isCastableZoneKind zk) := by
  cases zk <;> rfl

/-- CR 702.54a–b: No player damage has been dealt when the event log is empty. -/
theorem damageDealtToPlayersThisTurn_empty (turn : Nat) (isTarget : PlayerId → Bool) :
    GameEvent.damageDealtToPlayersThisTurn #[] turn isTarget = 0 := by
  simp [GameEvent.damageDealtToPlayersThisTurn, GameEvent.foldTurnRange]

/-- CR 702.54a–b / 120.3a: A single player-damage event on `turn` contributes `amt`
when `isTarget pid = true` and `0` otherwise. -/
theorem damageDealtToPlayersThisTurn_damagedPlayer (turn : Nat) (src : EventObject)
    (pid : PlayerId) (amt : Nat) (combat : Bool) (cause : EventCause)
    (isTarget : PlayerId → Bool) :
    GameEvent.damageDealtToPlayersThisTurn
      #[.rules turn (.damage (.dealt #[{ source := src, recipient := .player pid, amount := amt, combat := combat }])) cause]
      turn isTarget =
      if isTarget pid then amt else 0 := by
  unfold GameEvent.damageDealtToPlayersThisTurn GameEvent.foldTurnRange
  cases h : isTarget pid <;> simp [GameEvent.turn, GameEvent.change, h]

/-- CR 702.54a–b: A player-damage event on a different turn contributes `0`. -/
theorem damageDealtToPlayersThisTurn_wrong_turn {turn otherTurn : Nat} (hne : otherTurn ≠ turn)
    (src : EventObject) (pid : PlayerId) (amt : Nat) (combat : Bool) (cause : EventCause)
    (isTarget : PlayerId → Bool) :
    GameEvent.damageDealtToPlayersThisTurn
      #[.rules otherTurn (.damage (.dealt #[{ source := src, recipient := .player pid, amount := amt, combat := combat }])) cause]
      turn isTarget = 0 := by
  unfold GameEvent.damageDealtToPlayersThisTurn GameEvent.foldTurnRange
  have hbeq : (otherTurn == turn) = false := beq_false_of_ne hne
  simp [GameEvent.turn, hbeq]

/-- CR 702.54a–b / 120.3: Damage dealt to a permanent (creature or planeswalker), non-damage life
loss, and prevented damage each contribute `0` to `damageDealtToPlayersThisTurn`. -/
theorem damageDealtToPlayersThisTurn_non_player_zero (turn : Nat) (src obj : EventObject)
    (pid : PlayerId) (amt : Nat) (combat fromDmg : Bool) (cause : EventCause)
    (isTarget : PlayerId → Bool) :
    GameEvent.damageDealtToPlayersThisTurn
      #[.rules turn (.damage (.dealt #[{ source := src, recipient := .permanent obj, amount := amt, combat := combat }])) cause]
      turn isTarget = 0 ∧
    GameEvent.damageDealtToPlayersThisTurn
      #[.rules turn (.life (.lost pid amt fromDmg combat)) cause] turn isTarget = 0 ∧
    GameEvent.damageDealtToPlayersThisTurn
      #[.rules turn (.damage (.prevented src (.player pid) amt)) cause] turn isTarget = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold GameEvent.damageDealtToPlayersThisTurn GameEvent.foldTurnRange
    simp [GameEvent.turn, GameEvent.change]
  · unfold GameEvent.damageDealtToPlayersThisTurn GameEvent.foldTurnRange
    simp [GameEvent.turn, GameEvent.change]
  · unfold GameEvent.damageDealtToPlayersThisTurn GameEvent.foldTurnRange
    simp [GameEvent.turn, GameEvent.change]

/-- CR 702.42a / 613.1f: Layer 6 wildcard `.loseKeywords #[.entwine {}]` strips any `Entwine`
instance, while a specific `.loseKeywords #[.entwine c]` strips only matching instances. -/
theorem applyLayer6Removal_loseKeywords_entwine (isOnBf : Bool) (c : CostSpec) (st : Layer6State) :
    (applyLayer6Removal true isOnBf (.loseKeywords #[.entwine {}])
      { st with kw := #[.entwine c] }).kw = #[] := by
  simp [applyLayer6Removal]

/-- CR 702.156a: `expandedKeywordTriggers` expands `Ravenous` into its `"When this permanent
enters, if X is 5 or more, draw a card."` ETB triggered ability. -/
theorem expandedKeywordTriggers_ravenous :
    expandedKeywordTriggers #[Keyword.ravenous] =
      (KeywordAbility.expand Keyword.ravenous).triggeredAbilities := rfl

/-- CR 113.2c / 702.156a: `expandedKeywordTriggers` preserves multiplicity for multiple
`Ravenous` instances so each triggers independently. -/
theorem expandedKeywordTriggers_ravenous_pair :
    expandedKeywordTriggers #[Keyword.ravenous, Keyword.ravenous] =
      (KeywordAbility.expand Keyword.ravenous).triggeredAbilities ++
        (KeywordAbility.expand Keyword.ravenous).triggeredAbilities := rfl

/-- CR 113.6 / 702.156a / 702.178b: `Ravenous` functions exclusively on the battlefield (stack
grants are transferred across CR 400.7a–b by `mkEtbStackKeywordBoard` and `Movement.lean`). -/
theorem keywordFunctionsInZone_ravenous (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.ravenous = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 107.3m: A spell with announced `X = x` that resolves from `.stack` to `.battlefield`
(`verb = .resolve`) passes `some x` to `GameEvent.chosenXOf?` on the resulting permanent,
whereas a spell countered onto `.battlefield` (`verb = .counter`, e.g. *Desertion*) did not
resolve into that permanent and yields `none`. -/
theorem chosenXOf?_resolve_vs_counter_to_battlefield
    (turn : Nat) (spellId permId : ObjectId) (hne : spellId ≠ permId) (x : Nat)
    (before after : EventObject) (hBefore : before.id = some spellId)
    (hAfter : after.id = some permId) (hBeforeX : before.chosenX = some x)
    (cause : EventCause) :
    GameEvent.chosenXOf?
      #[.rules turn (.cast (.announced spellId #[] (some x) #[])) cause,
        .rules turn (.zone (.moved before after .stack .battlefield .resolve none #[] none false)) cause]
      permId = some x ∧
    GameEvent.chosenXOf?
      #[.rules turn (.cast (.announced spellId #[] (some x) #[])) cause,
        .rules turn (.zone (.moved before after .stack .battlefield .counter none #[] none false)) cause]
      permId = none := by
  cases spellId with
  | mk sid =>
    cases permId with
    | mk pid =>
      have hneNat : sid ≠ pid := fun h => hne (congrArg ObjectId.mk h)
      have hneq : (ObjectId.mk sid == ObjectId.mk pid) = false := by
        show (sid == pid) = false
        exact beq_false_of_ne hneNat
      have heqSelf : ∀ n : Nat, (ObjectId.mk n == ObjectId.mk n) = true := fun n => by
        show (n == n) = true
        exact beq_self_eq_true n
      have hzb : (Zone.battlefield == Zone.battlefield) = true := rfl
      have hvr : (ZoneVerb.resolve == ZoneVerb.counter) = false := rfl
      have hvc : (ZoneVerb.counter == ZoneVerb.counter) = true := rfl
      have hvne : (ZoneVerb.counter != ZoneVerb.counter) = false := by decide
      constructor
      · unfold GameEvent.chosenXOf? GameEvent.rootCopiedSpellId GameEvent.stackSpellIdOf
        simp [GameEvent.change, hBefore, hAfter, hBeforeX, heqSelf, hzb, hvr]
      · unfold GameEvent.chosenXOf? GameEvent.rootCopiedSpellId GameEvent.stackSpellIdOf
        simp [GameEvent.change, hBefore, hAfter, hneq, heqSelf, hzb, hvc, hvne]

end Game
end Mtg.Engine
