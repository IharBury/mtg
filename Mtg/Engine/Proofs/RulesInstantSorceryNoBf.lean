import Mtg.Engine.Game.EtbReplacements
import Mtg.Engine.Game.Tokens
import Mtg.Engine.Game.Movement
import Mtg.Engine.Game.Casting.Completion
import Mtg.Engine.Game.ResolutionHelpers
import Mtg.Engine.Game.Mulligans
import Mtg.Engine.Game.Interpreter.MoveZoneHelpers
import Mtg.Engine.Proofs.RulesCoreBatchSba

/-!
# CR 110.4, CR 304.4, CR 307.4, & CR 400.4a Instant/Sorcery Battlefield-Exclusion Contracts (`Mtg.Engine.Proofs.RulesInstantSorceryNoBf`)

Non-precompiled Tier-B kernel-checked theorem suite covering:
- **CR 110.4 (110.4a–c)** (*Permanent types, permanent cards, and non-permanent exclusion*),
- **CR 304.4** (*"Instants can't enter the battlefield. If an instant would enter the battlefield, it remains in its previous zone instead."*),
- **CR 307.4** (*"Sorceries can't enter the battlefield. If a sorcery would enter the battlefield, it remains in its previous zone instead."*),
- **CR 400.4a** (*"If an instant or sorcery card would enter the battlefield, it remains in its previous zone."*), and
- Companion boundaries **CR 111.5** (instant/sorcery tokens are never created, including via replacement effects or DFC bonus-token replacements),
  **CR 701.40g / 701.58g** (face-down manifested/cloaked instants and sorceries reveal and stay face down),
  **CR 701.27e / 701.28e** (permanents cannot transform or convert into instant/sorcery faces), and
  **CR 701.27j / 701.28h / 712.11b / 608.2n / 608.3e** (DFC stack spells and resolving spells go to owner's graveyard while non-stack cards and non-resolving single-faced stack spells stay in their previous zone):

1. **CR 110.4 / 110.4a–c — Permanent Types & Typeless-Permanent Persistence**:
   - `CardType.isPermanentType_iff`, `CardType.isInstantOrSorcery_iff`,
     `CardType.isInstantOrSorcery_false_of_isPermanentType`,
     `CardType.isPermanentType_false_of_isInstantOrSorcery`,
     `CardType.isPermanentType_kindred_false`,
     `GameObject.isOnBattlefield_typeless_permanent` (CR 110.4c).
2. **CR 304.4 / 307.4 / 400.4a / 709.4 / 709.4c — `cardFaceIsInstantOrSorcery` Classification**:
   - `cardFaceIsInstantOrSorcery_iff`,
     `cardFaceIsInstantOrSorcery_of_instant`, `cardFaceIsInstantOrSorcery_of_sorcery`,
     `cardFaceIsInstantOrSorcery_of_kindred_instant`, `cardFaceIsInstantOrSorcery_of_kindred_sorcery`,
     `cardFaceIsInstantOrSorcery_of_multiType_instant`, `cardFaceIsInstantOrSorcery_of_multiType_sorcery`,
     `cardFaceIsInstantOrSorcery_of_nonRoom_split_instant`, `cardFaceIsInstantOrSorcery_of_nonRoom_split_sorcery`,
     `cardFaceIsInstantOrSorcery_false_of_permanent_noSplit`,
     `cardFaceIsInstantOrSorcery_false_of_room`,
     `cardFaceIsInstantOrSorcery_false_of_nonSplit_subFaces`.
3. **CR 304.4 / 307.4 / 400.4a / 616.1 — `etbBlockedAsInstantOrSorcery`, `canEnterTransformedFace`, `enteringBackFaceUpTarget?`, `effectiveEnteringFace`, `hasEnteringCopyReplacement`, & `enteringMoveBlockedAsInstantOrSorcery`**:
   - `etbBlockedAsInstantOrSorcery_iff`,
     `etbBlockedAsInstantOrSorcery_false_of_faceDown`,
     `etbBlockedAsInstantOrSorcery_false_of_nonInstantSorcery`,
     `etbBlockedAsInstantOrSorcery_of_no_pending`,
     `etbBlockedAsInstantOrSorcery_ignores_other_tier`,
     `etbBlockedAsInstantOrSorcery_false_of_pending_backFaceUp`,
     `etbBlockedAsInstantOrSorcery_false_of_pending_copy`,
     `etbBlockedAsInstantOrSorcery_false_of_pending_control`,
     `canEnterTransformedFace_iff`,
     `canEnterTransformedFace_false_of_modalDfc`,
     `canEnterTransformedFace_false_of_singleFaced`,
     `enteringBackFaceUpTarget?_none_of_modalDfc`,
     `enteringBackFaceUpTarget?_none_of_singleFaced`,
     `enteringBackFaceUpTarget?_eq_some_imp_otherFace`,
     `effectiveEnteringFace_of_none`,
     `effectiveEnteringFace_of_some`,
     `effectiveEnteringFace_of_modalDfc`,
     `effectiveEnteringFace_of_singleFaced`,
     `hasEnteringCopyReplacement_of_active_wildcard_copy`,
     `enteringMoveBlockedAsInstantOrSorcery_false_of_allowsFaceDown`,
     `enteringMoveBlockedAsInstantOrSorcery_false_of_faceDown`,
     `enteringMoveBlockedAsInstantOrSorcery_false_of_manifest`,
     `enteringMoveBlockedAsInstantOrSorcery_false_of_cloak`,
     `enteringMoveBlockedAsInstantOrSorcery_false_of_faceDownForest`,
     `enteringMoveBlockedAsInstantOrSorcery_false_of_mayEnterFaceDown`,
     `enteringMoveBlockedAsInstantOrSorcery_false_of_copyReplacement`,
     `enteringMoveBlockedAsInstantOrSorcery_of_transformed_instantOrSorcery_back`,
     `enteringMoveBlockedAsInstantOrSorcery_of_singleFaced_instantOrSorcery`,
     `enteringMoveBlockedAsInstantOrSorcery_of_modalDfc_instantOrSorcery`,
     `enteringMoveBlockedAsInstantOrSorcery_of_backFaceUp_instantOrSorcery`.
4. **CR 304.4 / 307.4 / 400.4a / 712.11b / 608.2n — `instantOrSorceryStackGoesToGraveyard`**:
   - `instantOrSorceryStackGoesToGraveyard_iff`,
     `instantOrSorceryStackGoesToGraveyard_false_of_nonStack`,
     `instantOrSorceryStackGoesToGraveyard_false_of_hand`,
     `instantOrSorceryStackGoesToGraveyard_false_of_library`,
     `instantOrSorceryStackGoesToGraveyard_false_of_graveyard`,
     `instantOrSorceryStackGoesToGraveyard_false_of_exile`,
     `instantOrSorceryStackGoesToGraveyard_false_of_command`,
     `instantOrSorceryStackGoesToGraveyard_false_of_singleFaced_nonResolve`,
     `instantOrSorceryStackGoesToGraveyard_of_stack_dfc`,
     `instantOrSorceryStackGoesToGraveyard_of_stack_resolve_verb`,
     `instantOrSorceryStackGoesToGraveyard_of_stack_resolve_cause`.
5. **CR 111.5 / 304.4 / 307.4 — Complete Token Creation & Replacement Prohibition**:
   - `predefinedTokenPrinted_not_instantOrSorcery`,
     `namedCardTokenPrinted_not_instantOrSorcery`,
     `tokenProhibited_iff`,
     `tokenProhibited_false_of_effective_nonInstantSorcery`,
     `tokenProhibited_false_of_copyReplacement`,
     `tokenProhibited_of_singleFaced`,
     `tokenProhibited_of_modalDfc`,
     `tokenProhibited_of_backFaceUp_instantOrSorcery`,
     `tokenProhibited_of_both_faces`,
     `tokenPrinted?_not_instantOrSorcery`,
     `finalizeCopyTokenPrinted_none_of_source`,
     `finalizeCopyTokenPrinted_none_of_modified`,
     `finalizeCopyTokenPrinted_not_instantOrSorcery`,
     `resolveReplacementTokenCard?_not_instantOrSorcery`,
     `resolveTokenPrinted?_not_instantOrSorcery`,
     `createOneToken_prohibited_noop`,
     `createToken_prohibited_noop`.
6. **CR 701.40g / 701.58g / 701.27e / 701.28e / 103.6 — Face-Up, Transform, & Opening-Hand Guards**:
   - `turnPermanentFaceUp_instantOrSorcery_inBatch_preserves_objects`,
     `turnPermanentFaceUp_instantOrSorcery_inBatch_preserves_players`,
     `turnPermanentFaceUp_instantOrSorcery_inBatch_records_revealed`,
     `turnPermanentFaceUp_instantOrSorcery_preserves_coreInv`,
     `transformPermanent_cardFaceIsInstantOrSorcery_noop`,
     `finishBeginOnBattlefieldWith_not_entered_skips_exile`.
-/

namespace Mtg.Engine
namespace Game

/-! ### 1. CR 110.4 (110.4a–c): Permanent Types & Typeless-Permanent Persistence -/

/-- CR 110.4: Exact characterization of the six permanent types: artifact, battle,
creature, enchantment, land, and planeswalker. -/
theorem CardType.isPermanentType_iff (t : CardType) :
    t.isPermanentType = true ↔
      t = .artifact ∨ t = .battle ∨ t = .creature ∨ t = .enchantment ∨ t = .land ∨ t = .planeswalker := by
  cases t <;> simp [CardType.isPermanentType]

/-- CR 304 / 307: Exact characterization of instant and sorcery card types. -/
theorem CardType.isInstantOrSorcery_iff (t : CardType) :
    t.isInstantOrSorcery = true ↔ t = .instant ∨ t = .sorcery := by
  cases t <;> simp [CardType.isInstantOrSorcery]

/-- CR 110.4: No permanent card type is an instant or sorcery. -/
theorem CardType.isInstantOrSorcery_false_of_isPermanentType (t : CardType)
    (hp : t.isPermanentType = true) :
    t.isInstantOrSorcery = false := by
  cases t <;> simp [CardType.isPermanentType, CardType.isInstantOrSorcery] at hp ⊢

/-- CR 110.4 / 304.4 / 307.4: Neither instant nor sorcery is a permanent type. -/
theorem CardType.isPermanentType_false_of_isInstantOrSorcery (t : CardType)
    (his : t.isInstantOrSorcery = true) :
    t.isPermanentType = false := by
  cases t <;> simp [CardType.isPermanentType, CardType.isInstantOrSorcery] at his ⊢

/-- CR 110.4 / 308: Kindred is not itself a permanent type (a kindred card's ability
to enter the battlefield depends on its other card types). -/
theorem CardType.isPermanentType_kindred_false :
    CardType.kindred.isPermanentType = false := rfl

/-- CR 110.4c: A phased-in battlefield object remains on the battlefield (`isOnBattlefield = true`)
even when its types are empty (losing all permanent types does not remove it from the battlefield). -/
theorem GameObject.isOnBattlefield_typeless_permanent (o : GameObject)
    (hz : o.zone = .battlefield) (hpo : o.status.phasedOut = false)
    (_htypes : o.printed.types = #[]) :
    o.isOnBattlefield = true := by
  simp only [GameObject.isOnBattlefield, hz, hpo, Bool.not_false, Bool.and_true]
  rfl

/-! ### 2. CR 304.4 / 307.4 / 400.4a / 709.4 / 709.4c: `cardFaceIsInstantOrSorcery` -/

theorem cardFaceIsInstantOrSorcery_iff (c : CardDef) :
    cardFaceIsInstantOrSorcery c = true ↔
      c.isInstantOrSorcery = true ∨
        (c.isRoomCard = false ∧
          c.splitFaces.any (fun sf => sf.types.any CardType.isInstantOrSorcery) = true) := by
  unfold cardFaceIsInstantOrSorcery
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']

/-- CR 304.4: Any card face having `.instant` among its types satisfies `cardFaceIsInstantOrSorcery`. -/
theorem cardFaceIsInstantOrSorcery_of_instant (c : CardDef) (h : .instant ∈ c.types) :
    cardFaceIsInstantOrSorcery c = true := by
  rw [cardFaceIsInstantOrSorcery_iff]
  left
  unfold CardDef.isInstantOrSorcery
  rw [Array.any_eq_true]
  obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp h
  exact ⟨i, hi, by simp [hget, CardType.isInstantOrSorcery]⟩

/-- CR 307.4: Any card face having `.sorcery` among its types satisfies `cardFaceIsInstantOrSorcery`. -/
theorem cardFaceIsInstantOrSorcery_of_sorcery (c : CardDef) (h : .sorcery ∈ c.types) :
    cardFaceIsInstantOrSorcery c = true := by
  rw [cardFaceIsInstantOrSorcery_iff]
  left
  unfold CardDef.isInstantOrSorcery
  rw [Array.any_eq_true]
  obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp h
  exact ⟨i, hi, by simp [hget, CardType.isInstantOrSorcery]⟩

/-- CR 110.4 / 304.4: Kindred Instant cards (`#[.kindred, .instant]`) are rejected. -/
theorem cardFaceIsInstantOrSorcery_of_kindred_instant (c : CardDef)
    (ht : c.types = #[.kindred, .instant]) :
    cardFaceIsInstantOrSorcery c = true :=
  cardFaceIsInstantOrSorcery_of_instant c (by simp [ht])

/-- CR 110.4 / 307.4: Kindred Sorcery cards (`#[.kindred, .sorcery]`) are rejected. -/
theorem cardFaceIsInstantOrSorcery_of_kindred_sorcery (c : CardDef)
    (ht : c.types = #[.kindred, .sorcery]) :
    cardFaceIsInstantOrSorcery c = true :=
  cardFaceIsInstantOrSorcery_of_sorcery c (by simp [ht])

/-- CR 300.2 / 304.4: Multi-type cards combining a permanent type with `.instant` are still rejected. -/
theorem cardFaceIsInstantOrSorcery_of_multiType_instant (c : CardDef) (pt : CardType)
    (ht : c.types = #[pt, .instant]) :
    cardFaceIsInstantOrSorcery c = true :=
  cardFaceIsInstantOrSorcery_of_instant c (by simp [ht])

/-- CR 300.2 / 307.4: Multi-type cards combining a permanent type with `.sorcery` are still rejected. -/
theorem cardFaceIsInstantOrSorcery_of_multiType_sorcery (c : CardDef) (pt : CardType)
    (ht : c.types = #[pt, .sorcery]) :
    cardFaceIsInstantOrSorcery c = true :=
  cardFaceIsInstantOrSorcery_of_sorcery c (by simp [ht])

/-- CR 304.4 / 709.4 / 709.4c: Any non-Room split card with an `.instant` split half is rejected. -/
theorem cardFaceIsInstantOrSorcery_of_nonRoom_split_instant (c : CardDef) (sf : SubFace)
    (hroom : c.isRoomCard = false) (hsf : sf ∈ c.splitFaces) (hi : .instant ∈ sf.types) :
    cardFaceIsInstantOrSorcery c = true := by
  rw [cardFaceIsInstantOrSorcery_iff]
  right
  refine ⟨hroom, ?_⟩
  rw [Array.any_eq_true]
  obtain ⟨j, hj, hget⟩ := Array.mem_iff_getElem.mp hsf
  refine ⟨j, hj, ?_⟩
  rw [hget, Array.any_eq_true]
  obtain ⟨k, hk, hkget⟩ := Array.mem_iff_getElem.mp hi
  exact ⟨k, hk, by simp [hkget, CardType.isInstantOrSorcery]⟩

/-- CR 307.4 / 709.4 / 709.4c: Any non-Room split card with a `.sorcery` split half is rejected. -/
theorem cardFaceIsInstantOrSorcery_of_nonRoom_split_sorcery (c : CardDef) (sf : SubFace)
    (hroom : c.isRoomCard = false) (hsf : sf ∈ c.splitFaces) (hs : .sorcery ∈ sf.types) :
    cardFaceIsInstantOrSorcery c = true := by
  rw [cardFaceIsInstantOrSorcery_iff]
  right
  refine ⟨hroom, ?_⟩
  rw [Array.any_eq_true]
  obtain ⟨j, hj, hget⟩ := Array.mem_iff_getElem.mp hsf
  refine ⟨j, hj, ?_⟩
  rw [hget, Array.any_eq_true]
  obtain ⟨k, hk, hkget⟩ := Array.mem_iff_getElem.mp hs
  exact ⟨k, hk, by simp [hkget, CardType.isInstantOrSorcery]⟩

/-- A permanent card face (with no instant/sorcery types and no split halves) is allowed to enter. -/
theorem cardFaceIsInstantOrSorcery_false_of_permanent_noSplit (c : CardDef)
    (hno : ∀ t ∈ c.types, t.isInstantOrSorcery = false)
    (hsplit : c.splitFaces = #[]) :
    cardFaceIsInstantOrSorcery c = false := by
  unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery
  have h1 : c.types.any CardType.isInstantOrSorcery = false := by
    cases h : c.types.any CardType.isInstantOrSorcery with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hti⟩ := Array.any_eq_true.mp h
      have hmem : c.types[i] ∈ c.types := Array.getElem_mem hi
      rw [hno _ hmem] at hti
      cases hti
  simp [h1, hsplit]

/-- CR 709.5: Room split permanent cards (`isRoomCard = true`, non-instant/non-sorcery types)
are allowed to enter the battlefield. -/
theorem cardFaceIsInstantOrSorcery_false_of_room (c : CardDef)
    (hroom : c.isRoomCard = true)
    (hno : ∀ t ∈ c.types, t.isInstantOrSorcery = false) :
    cardFaceIsInstantOrSorcery c = false := by
  unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery
  have h1 : c.types.any CardType.isInstantOrSorcery = false := by
    cases h : c.types.any CardType.isInstantOrSorcery with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hti⟩ := Array.any_eq_true.mp h
      rw [hno _ (Array.getElem_mem hi)] at hti
      cases hti
  simp [h1, hroom]

/-- CR 715.4 / 721.4 / 723: A permanent card carrying only non-split sub-faces (Adventure,
Omen, or Prepare) is not treated as an instant or sorcery when entering the battlefield. -/
theorem cardFaceIsInstantOrSorcery_false_of_nonSplit_subFaces (c : CardDef)
    (hno : ∀ t ∈ c.types, t.isInstantOrSorcery = false)
    (hsub : ∀ sf ∈ c.subFaces, sf.kind ≠ .split) :
    cardFaceIsInstantOrSorcery c = false := by
  apply cardFaceIsInstantOrSorcery_false_of_permanent_noSplit c hno
  unfold CardDef.splitFaces
  cases h : c.subFaces.filter (fun sf => sf.kind == .split) with
  | mk l =>
    cases l with
    | nil => simp
    | cons sf rest =>
      exfalso
      have hmem : sf ∈ c.subFaces.filter (fun sf => sf.kind == .split) := by
        rw [h]; exact Array.mem_iff_getElem.mpr ⟨0, by simp, rfl⟩
      have ⟨hmem0, hkind⟩ := Array.mem_filter.mp hmem
      have heq : sf.kind = .split := by
        cases hk : sf.kind with
        | split => rfl
        | adventure | prepare | omen =>
          rw [hk] at hkind
          exact absurd hkind (by decide)
      exact hsub sf hmem0 heq

/-! ### 3. CR 304.4 / 307.4 / 400.4a / 616.1: `etbBlockedAsInstantOrSorcery` -/

private theorem replEffectKind_beq_entersBackFaceUp_iff (k : ReplacementEffectKind) :
    (k == .entersBackFaceUp) = true ↔ k = .entersBackFaceUp := by
  cases k <;> first
    | exact ⟨(fun _ => rfl), (fun _ => rfl)⟩
    | exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

theorem etbBlockedAsInstantOrSorcery_iff (cur : GameObject)
    (specs : Array ReplacementSpec) (curApplied : Array ReplacementId) :
    etbBlockedAsInstantOrSorcery cur specs curApplied = true ↔
      cur.status.faceDown = false ∧
      cardFaceIsInstantOrSorcery cur.printed = true ∧
      ∀ s ∈ specs, curApplied.contains s.id = true ∨
        (ReplacementTier.auraHost.rank ≤ s.tier.rank ∧ s.id.kind ≠ .entersBackFaceUp) := by
  unfold etbBlockedAsInstantOrSorcery
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_assoc]
  constructor
  · rintro ⟨hfd, his, hno⟩
    refine ⟨hfd, his, fun s hs => ?_⟩
    by_cases happ : curApplied.contains s.id = true
    · exact Or.inl happ
    · right
      have happF : curApplied.contains s.id = false := Bool.eq_false_iff.mpr happ
      have hnotS : (!curApplied.contains s.id &&
          (decide (s.tier.rank < ReplacementTier.auraHost.rank) || (s.id.kind == .entersBackFaceUp))) = false := by
        cases hval : (!curApplied.contains s.id &&
            (decide (s.tier.rank < ReplacementTier.auraHost.rank) || (s.id.kind == .entersBackFaceUp))) with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp hs
          have hany : specs.any (fun s => !curApplied.contains s.id &&
              (decide (s.tier.rank < ReplacementTier.auraHost.rank) || (s.id.kind == .entersBackFaceUp))) = true :=
            Array.any_eq_true.mpr ⟨i, hi, by rw [hget]; exact hval⟩
          rw [hany] at hno
          cases hno
      simp only [happF, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at hnotS
      rcases hnotS with ⟨hlt, hne⟩
      rw [decide_eq_false_iff_not] at hlt
      refine ⟨by omega, ?_⟩
      intro heq
      have ht : (s.id.kind == .entersBackFaceUp) = true :=
        (replEffectKind_beq_entersBackFaceUp_iff s.id.kind).mpr heq
      rw [ht] at hne
      cases hne
  · rintro ⟨hfd, his, hall⟩
    refine ⟨hfd, his, ?_⟩
    cases hany : specs.any (fun s => !curApplied.contains s.id &&
        (decide (s.tier.rank < ReplacementTier.auraHost.rank) || (s.id.kind == .entersBackFaceUp))) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨i, hi, hsi⟩ := Array.any_eq_true.mp hany
      have hmem := Array.getElem_mem hi
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hsi
      rcases hsi with ⟨happF, hltOr⟩
      rcases hall _ hmem with happT | ⟨hle, hne⟩
      · rw [happT] at happF; cases happF
      · rcases hltOr with hlt | hbf
        · omega
        · exact hne ((replEffectKind_beq_entersBackFaceUp_iff _).mp hbf)

/-- CR 701.40a / 701.58a / 708.2a: Face-down instant and sorcery cards (e.g., Manifest or Cloak)
are NOT blocked from entering the battlefield face down as 2/2 colorless creatures. -/
theorem etbBlockedAsInstantOrSorcery_false_of_faceDown (cur : GameObject)
    (specs : Array ReplacementSpec) (curApplied : Array ReplacementId)
    (hfd : cur.status.faceDown = true) :
    etbBlockedAsInstantOrSorcery cur specs curApplied = false := by
  simp [etbBlockedAsInstantOrSorcery, hfd]

/-- Non-instant/non-sorcery faces are never blocked by `etbBlockedAsInstantOrSorcery`. -/
theorem etbBlockedAsInstantOrSorcery_false_of_nonInstantSorcery (cur : GameObject)
    (specs : Array ReplacementSpec) (curApplied : Array ReplacementId)
    (hno : cardFaceIsInstantOrSorcery cur.printed = false) :
    etbBlockedAsInstantOrSorcery cur specs curApplied = false := by
  simp [etbBlockedAsInstantOrSorcery, hno]

/-- CR 304.4 / 307.4 / 400.4a: Any face-up instant or sorcery (single-faced, split, kindred,
or DFC) with no pending earlier-tier replacements is blocked unconditionally. -/
theorem etbBlockedAsInstantOrSorcery_of_no_pending (cur : GameObject)
    (curApplied : Array ReplacementId)
    (hfd : cur.status.faceDown = false)
    (his : cardFaceIsInstantOrSorcery cur.printed = true) :
    etbBlockedAsInstantOrSorcery cur #[] curApplied = true := by
  simp [etbBlockedAsInstantOrSorcery, hfd, his]

/-- CR 304.4 / 307.4: Other-tier ETB replacements (enters tapped, enters with counters,
Devour, Riot, Amplify, as-enters choices — all having `tier = .other`) do NOT delay or
open prompts ahead of instant/sorcery rejection. -/
theorem etbBlockedAsInstantOrSorcery_ignores_other_tier (cur : GameObject)
    (specs : Array ReplacementSpec) (curApplied : Array ReplacementId)
    (hfd : cur.status.faceDown = false)
    (his : cardFaceIsInstantOrSorcery cur.printed = true)
    (hother : ∀ s ∈ specs, s.tier = .other ∧ s.id.kind ≠ .entersBackFaceUp) :
    etbBlockedAsInstantOrSorcery cur specs curApplied = true := by
  rw [etbBlockedAsInstantOrSorcery_iff]
  refine ⟨hfd, his, fun s hs => ?_⟩
  rcases hother s hs with ⟨ht, hne⟩
  right
  refine ⟨?_, hne⟩
  rw [ht]
  decide

/-- CR 616.1d / 712.11a: A pending `.entersBackFaceUp` replacement defers instant/sorcery
rejection so DFCs such as *Esper Origins* can flip to their permanent back face first. -/
theorem etbBlockedAsInstantOrSorcery_false_of_pending_backFaceUp (cur : GameObject)
    (specs : Array ReplacementSpec) (curApplied : Array ReplacementId) (s : ReplacementSpec)
    (hmem : s ∈ specs) (hnotApp : curApplied.contains s.id = false)
    (hbf : s.id.kind = .entersBackFaceUp) :
    etbBlockedAsInstantOrSorcery cur specs curApplied = false := by
  cases h : etbBlockedAsInstantOrSorcery cur specs curApplied with
  | false => rfl
  | true =>
    exfalso
    rcases (etbBlockedAsInstantOrSorcery_iff cur specs curApplied).mp h with ⟨_, _, hall⟩
    rcases hall s hmem with happ | ⟨_, hne⟩
    · rw [hnotApp] at happ; cases happ
    · exact hne hbf

/-- CR 616.1c: A pending copy-tier (`ReplacementTier.copy`) replacement defers instant/sorcery
rejection until copy characteristics are applied. -/
theorem etbBlockedAsInstantOrSorcery_false_of_pending_copy (cur : GameObject)
    (specs : Array ReplacementSpec) (curApplied : Array ReplacementId) (s : ReplacementSpec)
    (hmem : s ∈ specs) (hnotApp : curApplied.contains s.id = false)
    (htier : s.tier = .copy) :
    etbBlockedAsInstantOrSorcery cur specs curApplied = false := by
  cases h : etbBlockedAsInstantOrSorcery cur specs curApplied with
  | false => rfl
  | true =>
    exfalso
    rcases (etbBlockedAsInstantOrSorcery_iff cur specs curApplied).mp h with ⟨_, _, hall⟩
    rcases hall s hmem with happ | ⟨hle, _⟩
    · rw [hnotApp] at happ; cases happ
    · rw [htier] at hle; exact absurd hle (by decide)

/-- CR 616.1b: A pending control-changing (`ReplacementTier.control`) replacement defers
instant/sorcery rejection until control is settled. -/
theorem etbBlockedAsInstantOrSorcery_false_of_pending_control (cur : GameObject)
    (specs : Array ReplacementSpec) (curApplied : Array ReplacementId) (s : ReplacementSpec)
    (hmem : s ∈ specs) (hnotApp : curApplied.contains s.id = false)
    (htier : s.tier = .control) :
    etbBlockedAsInstantOrSorcery cur specs curApplied = false := by
  cases h : etbBlockedAsInstantOrSorcery cur specs curApplied with
  | false => rfl
  | true =>
    exfalso
    rcases (etbBlockedAsInstantOrSorcery_iff cur specs curApplied).mp h with ⟨_, _, hall⟩
    rcases hall s hmem with happ | ⟨hle, _⟩
    · rw [hnotApp] at happ; cases happ
    · rw [htier] at hle; exact absurd hle (by decide)

/-- Shared eligibility predicate for CR 616.1d `.entersBackFaceUp` replacements: only
nonmodal double-faced cards (`isModalDfc = false` and `otherFace.isSome = true`) can be
flipped onto the battlefield by `.entersBackFaceUp` replacement effects. -/
theorem canEnterTransformedFace_iff (c : CardDef) :
    canEnterTransformedFace c = true ↔ c.isModalDfc = false ∧ c.otherFace.isSome = true := by
  unfold canEnterTransformedFace
  simp only [Bool.and_eq_true, Bool.not_eq_true']

/-- Modal double-faced cards are never eligible for `.entersBackFaceUp` replacement flips. -/
theorem canEnterTransformedFace_false_of_modalDfc (c : CardDef) (hmdfc : c.isModalDfc = true) :
    canEnterTransformedFace c = false := by
  simp [canEnterTransformedFace, hmdfc]

/-- Single-faced cards (`otherFace = none`) are never eligible for `.entersBackFaceUp` flips. -/
theorem canEnterTransformedFace_false_of_singleFaced (c : CardDef) (hsingle : c.otherFace = none) :
    canEnterTransformedFace c = false := by
  simp [canEnterTransformedFace, hsingle]

/-- Modal double-faced cards can never flip via `.entersBackFaceUp` (`enteringBackFaceUpTarget? = none`). -/
theorem enteringBackFaceUpTarget?_none_of_modalDfc (g : Game) (printed : CardDef)
    (ctrl : PlayerId) (id? : Option ObjectId) (hmdfc : printed.isModalDfc = true) :
    g.enteringBackFaceUpTarget? printed ctrl id? = none := by
  simp [enteringBackFaceUpTarget?, canEnterTransformedFace, hmdfc]

/-- Single-faced cards (`otherFace = none`) never flip via `.entersBackFaceUp`. -/
theorem enteringBackFaceUpTarget?_none_of_singleFaced (g : Game) (printed : CardDef)
    (ctrl : PlayerId) (id? : Option ObjectId) (hsingle : printed.otherFace = none) :
    g.enteringBackFaceUpTarget? printed ctrl id? = none := by
  simp [enteringBackFaceUpTarget?, canEnterTransformedFace, hsingle]

/-- Whenever `enteringBackFaceUpTarget?` returns `some back`, `back` is `printed.otherFace`. -/
theorem enteringBackFaceUpTarget?_eq_some_imp_otherFace (g : Game) (printed back : CardDef)
    (ctrl : PlayerId) (id? : Option ObjectId)
    (h : g.enteringBackFaceUpTarget? printed ctrl id? = some back) :
    printed.otherFace = some back := by
  unfold enteringBackFaceUpTarget? at h
  cases hcan : canEnterTransformedFace printed with
  | false => simp [hcan] at h
  | true =>
    simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hother : printed.otherFace with
    | none => simp [hother] at h
    | some b =>
      simp only [hother] at h
      split at h
      · cases h; rfl
      · cases h

theorem effectiveEnteringFace_of_none (g : Game) (printed : CardDef)
    (ctrl : PlayerId) (id? : Option ObjectId)
    (h : g.enteringBackFaceUpTarget? printed ctrl id? = none) :
    g.effectiveEnteringFace printed ctrl id? = printed := by
  simp [effectiveEnteringFace, h]

theorem effectiveEnteringFace_of_some (g : Game) (printed back : CardDef)
    (ctrl : PlayerId) (id? : Option ObjectId)
    (h : g.enteringBackFaceUpTarget? printed ctrl id? = some back) :
    g.effectiveEnteringFace printed ctrl id? = back := by
  simp [effectiveEnteringFace, h]

theorem effectiveEnteringFace_of_modalDfc (g : Game) (printed : CardDef)
    (ctrl : PlayerId) (id? : Option ObjectId) (hmdfc : printed.isModalDfc = true) :
    g.effectiveEnteringFace printed ctrl id? = printed :=
  effectiveEnteringFace_of_none g printed ctrl id?
    (enteringBackFaceUpTarget?_none_of_modalDfc g printed ctrl id? hmdfc)

theorem effectiveEnteringFace_of_singleFaced (g : Game) (printed : CardDef)
    (ctrl : PlayerId) (id? : Option ObjectId) (hsingle : printed.otherFace = none) :
    g.effectiveEnteringFace printed ctrl id? = printed :=
  effectiveEnteringFace_of_none g printed ctrl id?
    (enteringBackFaceUpTarget?_none_of_singleFaced g printed ctrl id? hsingle)

/-- CR 616.1c: An active wildcard `.entersAsCopy none template` replacement effect whose
effective entering face is not an instant or sorcery satisfies `hasEnteringCopyReplacement`. -/
theorem hasEnteringCopyReplacement_of_active_wildcard_copy (g : Game) (printed template : CardDef)
    (ctrl : PlayerId) (id? : Option ObjectId)
    (eid : EffectId) (spec : ReplacementSpec) (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.replacement spec d) ∈ g.activeEffects)
    (hact : g.durationActive d = true)
    (hkind : spec.kind = .entersAsCopy none template)
    (hperm : cardFaceIsInstantOrSorcery (g.effectiveEnteringFace template ctrl id?) = false) :
    g.hasEnteringCopyReplacement printed ctrl id? = true := by
  unfold hasEnteringCopyReplacement
  rw [Bool.or_eq_true]
  right
  rw [Array.any_eq_true]
  obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp hmem
  refine ⟨i, hi, ?_⟩
  rw [hget]
  simp [hact, hkind, hperm]

/-- Any face-down entry modifier (`enterFaceDown`, `enterAsManifest`, `enterAsCloak`,
`enterFaceDownAsForestLand`, or `mayEnterFaceDown`) is never pre-blocked by
`enteringMoveBlockedAsInstantOrSorcery`. -/
theorem enteringMoveBlockedAsInstantOrSorcery_false_of_allowsFaceDown (g : Game) (o : GameObject)
    (dstP : PlayerId) (mods : MoveMods) (hfd : moveModsAllowsFaceDownEntry mods = true) :
    g.enteringMoveBlockedAsInstantOrSorcery o dstP mods = false := by
  simp [enteringMoveBlockedAsInstantOrSorcery, hfd]

theorem enteringMoveBlockedAsInstantOrSorcery_false_of_faceDown (g : Game) (o : GameObject)
    (dstP : PlayerId) (mods : MoveMods) (hfd : mods.enterFaceDown = true) :
    g.enteringMoveBlockedAsInstantOrSorcery o dstP mods = false :=
  enteringMoveBlockedAsInstantOrSorcery_false_of_allowsFaceDown g o dstP mods
    (by simp [moveModsAllowsFaceDownEntry, hfd])

theorem enteringMoveBlockedAsInstantOrSorcery_false_of_manifest (g : Game) (o : GameObject)
    (dstP : PlayerId) (mods : MoveMods) (hfd : mods.enterAsManifest = true) :
    g.enteringMoveBlockedAsInstantOrSorcery o dstP mods = false :=
  enteringMoveBlockedAsInstantOrSorcery_false_of_allowsFaceDown g o dstP mods
    (by simp [moveModsAllowsFaceDownEntry, hfd])

theorem enteringMoveBlockedAsInstantOrSorcery_false_of_cloak (g : Game) (o : GameObject)
    (dstP : PlayerId) (mods : MoveMods) (hfd : mods.enterAsCloak = true) :
    g.enteringMoveBlockedAsInstantOrSorcery o dstP mods = false :=
  enteringMoveBlockedAsInstantOrSorcery_false_of_allowsFaceDown g o dstP mods
    (by simp [moveModsAllowsFaceDownEntry, hfd])

theorem enteringMoveBlockedAsInstantOrSorcery_false_of_faceDownForest (g : Game) (o : GameObject)
    (dstP : PlayerId) (mods : MoveMods) (hfd : mods.enterFaceDownAsForestLand = true) :
    g.enteringMoveBlockedAsInstantOrSorcery o dstP mods = false :=
  enteringMoveBlockedAsInstantOrSorcery_false_of_allowsFaceDown g o dstP mods
    (by simp [moveModsAllowsFaceDownEntry, hfd])

theorem enteringMoveBlockedAsInstantOrSorcery_false_of_mayEnterFaceDown (g : Game) (o : GameObject)
    (dstP : PlayerId) (mods : MoveMods) (hfd : mods.mayEnterFaceDown = true) :
    g.enteringMoveBlockedAsInstantOrSorcery o dstP mods = false :=
  enteringMoveBlockedAsInstantOrSorcery_false_of_allowsFaceDown g o dstP mods
    (by simp [moveModsAllowsFaceDownEntry, hfd])

/-- CR 616.1c: An applicable copy replacement (such as an active wildcard `.entersAsCopy none
bearsTemplate`) defers pre-blocking in `enteringMoveBlockedAsInstantOrSorcery` so attacking
and `enterAsEnchant?` choices remain available. -/
theorem enteringMoveBlockedAsInstantOrSorcery_false_of_copyReplacement (g : Game) (o : GameObject)
    (dstP : PlayerId) (mods : MoveMods)
    (hcopy : g.hasEnteringCopyReplacement o.printed dstP (some o.id) = true) :
    g.enteringMoveBlockedAsInstantOrSorcery o dstP mods = false := by
  unfold enteringMoveBlockedAsInstantOrSorcery
  cases hfd : moveModsAllowsFaceDownEntry mods <;> simp [hcopy]

/-- Entering transformed into an instant or sorcery back face (face up, without a copy
replacement) is blocked by `enteringMoveBlockedAsInstantOrSorcery`. -/
theorem enteringMoveBlockedAsInstantOrSorcery_of_transformed_instantOrSorcery_back
    (g : Game) (o : GameObject) (dstP : PlayerId) (mods : MoveMods) (back : CardDef)
    (hfd : moveModsAllowsFaceDownEntry mods = false)
    (hcopy : g.hasEnteringCopyReplacement o.printed dstP (some o.id) = false)
    (htr : mods.enterTransformed = true)
    (hother : o.printed.otherFace = some back) (hb : cardFaceIsInstantOrSorcery back = true) :
    g.enteringMoveBlockedAsInstantOrSorcery o dstP mods = true := by
  simp [enteringMoveBlockedAsInstantOrSorcery, hfd, hcopy, htr, hother, hb]

/-- Entering face up with a single-faced instant or sorcery (without a copy replacement) is
blocked by `enteringMoveBlockedAsInstantOrSorcery`. -/
theorem enteringMoveBlockedAsInstantOrSorcery_of_singleFaced_instantOrSorcery
    (g : Game) (o : GameObject) (dstP : PlayerId) (mods : MoveMods)
    (hfd : moveModsAllowsFaceDownEntry mods = false)
    (hcopy : g.hasEnteringCopyReplacement o.printed dstP (some o.id) = false)
    (htr : mods.enterTransformed = false)
    (his : cardFaceIsInstantOrSorcery o.printed = true) (hsingle : o.printed.otherFace = none) :
    g.enteringMoveBlockedAsInstantOrSorcery o dstP mods = true := by
  simp [enteringMoveBlockedAsInstantOrSorcery, hfd, hcopy, htr,
    effectiveEnteringFace_of_singleFaced g o.printed dstP (some o.id) hsingle, his]

/-- CR 304.4 / 307.4: Entering face up with a modal DFC whose front face is an instant or
sorcery (e.g. *Sink into Stupor*, without a copy replacement) is blocked by
`enteringMoveBlockedAsInstantOrSorcery` even if an `.entersBackFaceUp` replacement exists,
skipping `enterAsEnchant?` and attack prompts. -/
theorem enteringMoveBlockedAsInstantOrSorcery_of_modalDfc_instantOrSorcery
    (g : Game) (o : GameObject) (dstP : PlayerId) (mods : MoveMods)
    (hfd : moveModsAllowsFaceDownEntry mods = false)
    (hcopy : g.hasEnteringCopyReplacement o.printed dstP (some o.id) = false)
    (htr : mods.enterTransformed = false)
    (his : cardFaceIsInstantOrSorcery o.printed = true) (hmdfc : o.printed.isModalDfc = true) :
    g.enteringMoveBlockedAsInstantOrSorcery o dstP mods = true := by
  simp [enteringMoveBlockedAsInstantOrSorcery, hfd, hcopy, htr,
    effectiveEnteringFace_of_modalDfc g o.printed dstP (some o.id) hmdfc, his]

/-- CR 304.4 / 307.4 / 712.11b: Even when a TDFC's front face is a permanent (e.g. a
Creature // Instant), if a mandatory `.entersBackFaceUp` replacement flips it to an instant
or sorcery back face (and no copy replacement applies), `enteringMoveBlockedAsInstantOrSorcery`
blocks it before opening attack-target or Aura-host prompts. -/
theorem enteringMoveBlockedAsInstantOrSorcery_of_backFaceUp_instantOrSorcery
    (g : Game) (o : GameObject) (dstP : PlayerId) (mods : MoveMods) (back : CardDef)
    (hfd : moveModsAllowsFaceDownEntry mods = false)
    (hcopy : g.hasEnteringCopyReplacement o.printed dstP (some o.id) = false)
    (htr : mods.enterTransformed = false)
    (hback : g.enteringBackFaceUpTarget? o.printed dstP (some o.id) = some back)
    (hb : cardFaceIsInstantOrSorcery back = true) :
    g.enteringMoveBlockedAsInstantOrSorcery o dstP mods = true := by
  simp [enteringMoveBlockedAsInstantOrSorcery, hfd, hcopy, htr,
    effectiveEnteringFace_of_some g o.printed back dstP (some o.id) hback, hb]

/-! ### 4. CR 304.4 / 307.4 / 400.4a / 712.11b / 608.2n: `instantOrSorceryStackGoesToGraveyard` -/

private theorem zone_beq_stack_iff (z : Zone) :
    (z == .stack) = true ↔ z = .stack := by
  cases z <;> first
    | exact ⟨(fun _ => rfl), (fun _ => rfl)⟩
    | exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

private theorem optZoneVerb_beq_resolve_iff (v : Option ZoneVerb) :
    (v == some .resolve) = true ↔ v = some .resolve := by
  cases v with
  | none => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | some zv =>
    cases zv <;> first
      | exact ⟨(fun _ => rfl), (fun _ => rfl)⟩
      | exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

private theorem optEventCause_beq_permResolved_iff (c : Option EventCause) :
    (c == some (.gameRule .permanentSpellResolved)) = true ↔
      c = some (.gameRule .permanentSpellResolved) := by
  cases c with
  | none => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | some ec =>
    cases ec with
    | gameRule gr =>
      cases gr <;> first
        | exact ⟨(fun _ => rfl), (fun _ => rfl)⟩
        | exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    | _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

theorem instantOrSorceryStackGoesToGraveyard_iff (old : GameObject)
    (verb : Option ZoneVerb) (cause : Option EventCause) :
    instantOrSorceryStackGoesToGraveyard old verb cause = true ↔
      old.zone = .stack ∧
        (old.printed.otherFace.isSome = true ∨
          verb = some .resolve ∨
          cause = some (.gameRule .permanentSpellResolved)) := by
  unfold instantOrSorceryStackGoesToGraveyard
  simp only [Bool.and_eq_true, Bool.or_eq_true, zone_beq_stack_iff,
    optZoneVerb_beq_resolve_iff, optEventCause_beq_permResolved_iff, or_assoc]

/-- CR 304.4 / 307.4 / 400.4a: Any instant or sorcery outside `.stack` (hand, library,
graveyard, exile, command, battlefield) remains in its previous zone instead of moving to graveyard. -/
theorem instantOrSorceryStackGoesToGraveyard_false_of_nonStack (old : GameObject)
    (verb : Option ZoneVerb) (cause : Option EventCause) (hne : old.zone ≠ .stack) :
    instantOrSorceryStackGoesToGraveyard old verb cause = false := by
  cases h : instantOrSorceryStackGoesToGraveyard old verb cause with
  | false => rfl
  | true =>
    exact absurd ((instantOrSorceryStackGoesToGraveyard_iff old verb cause).mp h).1 hne

theorem instantOrSorceryStackGoesToGraveyard_false_of_hand (old : GameObject) (p : PlayerId)
    (verb : Option ZoneVerb) (cause : Option EventCause) (hz : old.zone = .hand p) :
    instantOrSorceryStackGoesToGraveyard old verb cause = false :=
  instantOrSorceryStackGoesToGraveyard_false_of_nonStack old verb cause (by simp [hz])

theorem instantOrSorceryStackGoesToGraveyard_false_of_library (old : GameObject) (p : PlayerId)
    (verb : Option ZoneVerb) (cause : Option EventCause) (hz : old.zone = .library p) :
    instantOrSorceryStackGoesToGraveyard old verb cause = false :=
  instantOrSorceryStackGoesToGraveyard_false_of_nonStack old verb cause (by simp [hz])

theorem instantOrSorceryStackGoesToGraveyard_false_of_graveyard (old : GameObject) (p : PlayerId)
    (verb : Option ZoneVerb) (cause : Option EventCause) (hz : old.zone = .graveyard p) :
    instantOrSorceryStackGoesToGraveyard old verb cause = false :=
  instantOrSorceryStackGoesToGraveyard_false_of_nonStack old verb cause (by simp [hz])

theorem instantOrSorceryStackGoesToGraveyard_false_of_exile (old : GameObject)
    (verb : Option ZoneVerb) (cause : Option EventCause) (hz : old.zone = .exile) :
    instantOrSorceryStackGoesToGraveyard old verb cause = false :=
  instantOrSorceryStackGoesToGraveyard_false_of_nonStack old verb cause (by simp [hz])

theorem instantOrSorceryStackGoesToGraveyard_false_of_command (old : GameObject)
    (verb : Option ZoneVerb) (cause : Option EventCause) (hz : old.zone = .command) :
    instantOrSorceryStackGoesToGraveyard old verb cause = false :=
  instantOrSorceryStackGoesToGraveyard_false_of_nonStack old verb cause (by simp [hz])

/-- CR 304.4 / 307.4 / 400.4a: A single-faced instant or sorcery spell on `.stack` that is
not resolving (neither a DFC under CR 712.11b nor resolving under CR 608.2n) remains on `.stack`. -/
theorem instantOrSorceryStackGoesToGraveyard_false_of_singleFaced_nonResolve (old : GameObject)
    (verb : Option ZoneVerb) (cause : Option EventCause)
    (hsingle : old.printed.otherFace = none)
    (hverb : verb ≠ some .resolve)
    (hcause : cause ≠ some (.gameRule .permanentSpellResolved)) :
    instantOrSorceryStackGoesToGraveyard old verb cause = false := by
  cases h : instantOrSorceryStackGoesToGraveyard old verb cause with
  | false => rfl
  | true =>
    exfalso
    rcases ((instantOrSorceryStackGoesToGraveyard_iff old verb cause).mp h).2 with hdf | hv | hc
    · simp [hsingle] at hdf
    · exact hverb hv
    · exact hcause hc

/-- CR 701.27j / 701.28h / 712.11b: A double-faced spell (or copy) on `.stack` rejected
with an instant or sorcery face up goes to its owner's graveyard. -/
theorem instantOrSorceryStackGoesToGraveyard_of_stack_dfc (old : GameObject)
    (verb : Option ZoneVerb) (cause : Option EventCause)
    (hz : old.zone = .stack) (hdf : old.printed.otherFace.isSome = true) :
    instantOrSorceryStackGoesToGraveyard old verb cause = true :=
  (instantOrSorceryStackGoesToGraveyard_iff old verb cause).mpr ⟨hz, Or.inl hdf⟩

/-- CR 608.2n / 304.4 / 307.4: A resolving spell on `.stack` (`verb = some .resolve`)
rejected as an instant or sorcery moves to its owner's graveyard. -/
theorem instantOrSorceryStackGoesToGraveyard_of_stack_resolve_verb (old : GameObject)
    (cause : Option EventCause) (hz : old.zone = .stack) :
    instantOrSorceryStackGoesToGraveyard old (some .resolve) cause = true :=
  (instantOrSorceryStackGoesToGraveyard_iff old (some .resolve) cause).mpr ⟨hz, Or.inr (Or.inl rfl)⟩

/-- CR 608.2n / 304.4 / 307.4: A resolving spell on `.stack` (`cause = some (.gameRule .permanentSpellResolved)`)
rejected as an instant or sorcery moves to its owner's graveyard. -/
theorem instantOrSorceryStackGoesToGraveyard_of_stack_resolve_cause (old : GameObject)
    (verb : Option ZoneVerb) (hz : old.zone = .stack) :
    instantOrSorceryStackGoesToGraveyard old verb (some (.gameRule .permanentSpellResolved)) = true :=
  (instantOrSorceryStackGoesToGraveyard_iff old verb (some (.gameRule .permanentSpellResolved))).mpr
    ⟨hz, Or.inr (Or.inr rfl)⟩

/-! ### 5. CR 111.5 / 304.4 / 307.4: Complete Token Prohibition -/

private theorem cardFaceIsInstantOrSorcery_false_of_fields (c : CardDef)
    (ht : ∀ t ∈ c.types, t.isInstantOrSorcery = false)
    (hs : c.subFaces = #[]) :
    cardFaceIsInstantOrSorcery c = false := by
  unfold cardFaceIsInstantOrSorcery CardDef.isInstantOrSorcery CardDef.splitFaces
  have h1 : c.types.any CardType.isInstantOrSorcery = false := by
    rw [Bool.eq_false_iff]
    intro h
    rcases Array.any_iff_exists.mp h with ⟨i, hi, ht'⟩
    have hfalse := ht c.types[i] (Array.getElem_mem hi)
    simp [hfalse] at ht'
  simp [h1, hs]

/-- Every CR 111.10 predefined token is a permanent (never an instant or sorcery). -/
theorem predefinedTokenPrinted_not_instantOrSorcery (p : PredefinedToken) :
    cardFaceIsInstantOrSorcery (predefinedTokenPrinted p) = false := by
  cases p <;>
    exact cardFaceIsInstantOrSorcery_false_of_fields _
      (by simp [predefinedTokenPrinted, treasureToken, goldToken, walkerToken, creatureToken,
        foodToken, clueToken, bloodToken, powerstoneToken, vibraniumToken, heartwoodToken,
        shardToken, CardType.isInstantOrSorcery])
      rfl

/-- CR 111.5 / 111.10 / 304.4 / 307.4: `finalizePredefinedTokenPrinted` never produces an
instant or sorcery token, even when characteristic modifications are applied. -/
theorem finalizePredefinedTokenPrinted_not_instantOrSorcery (p : PredefinedToken)
    (mods : Array CopyModification) (c : CardDef)
    (h : finalizePredefinedTokenPrinted p mods = some c) :
    cardFaceIsInstantOrSorcery c = false := by
  unfold finalizePredefinedTokenPrinted at h
  cases hemp : mods.isEmpty with
  | true =>
    simp only [hemp, ↓reduceIte, Option.some.injEq] at h
    rw [← h]
    exact predefinedTokenPrinted_not_instantOrSorcery p
  | false =>
    simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> split at h
    · cases h
    · rename_i hnot; simp only [Option.some.injEq] at h; rw [← h]; exact Bool.eq_false_iff.mpr hnot
    · cases h
    · rename_i hnot; simp only [Option.some.injEq] at h; rw [← h]; exact Bool.eq_false_iff.mpr hnot

/-- Every CR 111.11 named-card token is a permanent (never an instant or sorcery). -/
theorem namedCardTokenPrinted_not_instantOrSorcery (c : NamedCardToken) :
    cardFaceIsInstantOrSorcery (namedCardTokenPrinted c) = false := by
  cases c <;>
    exact cardFaceIsInstantOrSorcery_false_of_fields _
      (by simp [namedCardTokenPrinted, NamedCardToken.toCardDef, CardType.isInstantOrSorcery])
      rfl

theorem tokenProhibited_iff (g : Game) (ctrl : PlayerId) (printed : CardDef) :
    g.tokenProhibited ctrl printed = true ↔
      cardFaceIsInstantOrSorcery (g.effectiveEnteringFace printed ctrl) = true ∧
        g.hasEnteringCopyReplacement printed ctrl = false := by
  simp [tokenProhibited]

/-- Any token whose effective entering face is not an instant or sorcery is not prohibited. -/
theorem tokenProhibited_false_of_effective_nonInstantSorcery (g : Game) (ctrl : PlayerId)
    (printed : CardDef)
    (hno : cardFaceIsInstantOrSorcery (g.effectiveEnteringFace printed ctrl) = false) :
    g.tokenProhibited ctrl printed = false := by
  simp [tokenProhibited, hno]

/-- CR 616.1c: An applicable copy replacement defers `tokenProhibited` so the token can enter
as a permanent copy. -/
theorem tokenProhibited_false_of_copyReplacement (g : Game) (ctrl : PlayerId) (printed : CardDef)
    (hcopy : g.hasEnteringCopyReplacement printed ctrl = true) :
    g.tokenProhibited ctrl printed = false := by
  simp [tokenProhibited, hcopy]

/-- Any single-faced or split instant/sorcery token definition (without a copy replacement) is
prohibited unconditionally. -/
theorem tokenProhibited_of_singleFaced (g : Game) (ctrl : PlayerId) (printed : CardDef)
    (his : cardFaceIsInstantOrSorcery printed = true)
    (hsingle : printed.otherFace = none)
    (hcopy : g.hasEnteringCopyReplacement printed ctrl = false) :
    g.tokenProhibited ctrl printed = true := by
  simp [tokenProhibited, effectiveEnteringFace_of_singleFaced g printed ctrl none hsingle, his, hcopy]

/-- CR 111.5: Any modal DFC token whose front face is an instant or sorcery (without a copy
replacement) is prohibited unconditionally, even if an `.entersBackFaceUp` replacement exists. -/
theorem tokenProhibited_of_modalDfc (g : Game) (ctrl : PlayerId) (printed : CardDef)
    (his : cardFaceIsInstantOrSorcery printed = true)
    (hmdfc : printed.isModalDfc = true)
    (hcopy : g.hasEnteringCopyReplacement printed ctrl = false) :
    g.tokenProhibited ctrl printed = true := by
  simp [tokenProhibited, effectiveEnteringFace_of_modalDfc g printed ctrl none hmdfc, his, hcopy]

/-- CR 111.5 / 304.4 / 307.4: A permanent-front TDFC token (e.g. Creature // Instant) whose
mandatory `.entersBackFaceUp` replacement exposes an instant or sorcery back face (without
a copy replacement) is prohibited BEFORE bonus-token replacements like *Chatterfang* run. -/
theorem tokenProhibited_of_backFaceUp_instantOrSorcery (g : Game) (ctrl : PlayerId)
    (printed back : CardDef)
    (hback : g.enteringBackFaceUpTarget? printed ctrl = some back)
    (hb : cardFaceIsInstantOrSorcery back = true)
    (hcopy : g.hasEnteringCopyReplacement printed ctrl = false) :
    g.tokenProhibited ctrl printed = true := by
  simp [tokenProhibited, effectiveEnteringFace_of_some g printed back ctrl none hback, hb, hcopy]

/-- A DFC token whose front and back faces are both instant or sorcery (without a copy
replacement) is prohibited whether or not an `.entersBackFaceUp` replacement applies. -/
theorem tokenProhibited_of_both_faces (g : Game) (ctrl : PlayerId) (printed back : CardDef)
    (hf : cardFaceIsInstantOrSorcery printed = true)
    (hother : printed.otherFace = some back)
    (hb : cardFaceIsInstantOrSorcery back = true)
    (hcopy : g.hasEnteringCopyReplacement printed ctrl = false) :
    g.tokenProhibited ctrl printed = true := by
  cases h : g.enteringBackFaceUpTarget? printed ctrl with
  | none =>
    simp [tokenProhibited, effectiveEnteringFace_of_none g printed ctrl none h, hf, hcopy]
  | some b =>
    have hbEq : b = back := by
      have h1 := enteringBackFaceUpTarget?_eq_some_imp_otherFace g printed b ctrl none h
      rw [hother] at h1
      exact (Option.some.inj h1).symm
    subst hbEq
    exact tokenProhibited_of_backFaceUp_instantOrSorcery g ctrl printed b h hb hcopy

/-- CR 111.5 / 304.4 / 307.4: `tokenPrinted?` never produces an instant or sorcery token. -/
theorem tokenPrinted?_not_instantOrSorcery (spec : TokenSpec) (x : Nat) (c : CardDef)
    (h : tokenPrinted? spec x = some c) :
    cardFaceIsInstantOrSorcery c = false := by
  cases spec with
  | predefined p mods =>
    exact finalizePredefinedTokenPrinted_not_instantOrSorcery p mods c h
  | namedCard nc =>
    simp [tokenPrinted?] at h
    rw [← h]
    exact namedCardTokenPrinted_not_instantOrSorcery nc
  | custom s =>
    unfold tokenPrinted? at h
    cases hc : customTokenPrinted? s x with
    | none => simp [hc] at h
    | some printed =>
      simp only [hc] at h
      cases his : cardFaceIsInstantOrSorcery printed with
      | true => simp [his] at h
      | false =>
        simp only [his, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        rw [← h]
        exact his
  | copyOf _ _ =>
    simp [tokenPrinted?] at h

/-- CR 111.5 / 304.4 / 307.4: Copying an instant or sorcery card never produces a token. -/
theorem finalizeCopyTokenPrinted_none_of_source (cv : CardDef)
    (mods : Array CopyModification) (origPT? : Option (Int × Int))
    (his : cardFaceIsInstantOrSorcery cv = true) :
    finalizeCopyTokenPrinted cv mods origPT? = none := by
  simp [finalizeCopyTokenPrinted, his]

/-- CR 111.5 / 304.4 / 307.4: If `CopyModification`s produce an instant or sorcery token,
no token is created. -/
theorem finalizeCopyTokenPrinted_none_of_modified (cv : CardDef)
    (mods : Array CopyModification) (origPT? : Option (Int × Int))
    (hmod : cardFaceIsInstantOrSorcery
      (mods.foldl (fun c m => applyCopyModification c m none origPT?) { cv with isToken := true }) = true) :
    finalizeCopyTokenPrinted cv mods origPT? = none := by
  unfold finalizeCopyTokenPrinted
  cases his : cardFaceIsInstantOrSorcery cv with
  | true => simp
  | false => simp [hmod]

/-- CR 111.5 / 304.4 / 307.4: `finalizeCopyTokenPrinted` never returns an instant or sorcery. -/
theorem finalizeCopyTokenPrinted_not_instantOrSorcery (cv : CardDef)
    (mods : Array CopyModification) (origPT? : Option (Int × Int)) (c : CardDef)
    (h : finalizeCopyTokenPrinted cv mods origPT? = some c) :
    cardFaceIsInstantOrSorcery c = false := by
  unfold finalizeCopyTokenPrinted at h
  cases his : cardFaceIsInstantOrSorcery cv with
  | true => simp [his] at h
  | false =>
    simp only [his, Bool.false_eq_true, ↓reduceIte] at h
    cases hmod : cardFaceIsInstantOrSorcery
        (mods.foldl (fun c m => applyCopyModification c m none origPT?) { cv with isToken := true }) with
    | true => simp [hmod] at h
    | false =>
      simp only [hmod, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact hmod

private theorem optBind_finalizeCopy_mem_not_instantOrSorcery
    (oid? : Option ObjectId) (cv? : Option CardDef) (mods : Array CopyModification)
    (pt? : Option (Int × Int)) (e : Option ObjectId × CardDef)
    (he : e ∈ (match cv?.bind (finalizeCopyTokenPrinted · mods pt?) with
      | some c => #[(oid?, c)]
      | none => #[])) :
    cardFaceIsInstantOrSorcery e.2 = false := by
  cases cv? with
  | none => simp at he
  | some cv =>
    cases hf : finalizeCopyTokenPrinted cv mods pt? with
    | none => simp [hf] at he
    | some c =>
      simp [hf] at he
      rw [he]
      exact finalizeCopyTokenPrinted_not_instantOrSorcery cv mods pt? c hf

private theorem foldl_preserves_not_instantOrSorcery {α : Type}
    (xs : Array α) (step : Array (Option ObjectId × CardDef) → α → Array (Option ObjectId × CardDef))
    (acc : Array (Option ObjectId × CardDef))
    (hacc : ∀ e ∈ acc, cardFaceIsInstantOrSorcery e.2 = false)
    (hstep : ∀ a y, (∀ e ∈ a, cardFaceIsInstantOrSorcery e.2 = false) →
      ∀ e ∈ step a y, cardFaceIsInstantOrSorcery e.2 = false) :
    ∀ e ∈ xs.foldl step acc, cardFaceIsInstantOrSorcery e.2 = false := by
  intro e he
  have hinv : ∀ (l : List α) (a : Array (Option ObjectId × CardDef)),
      (∀ x ∈ a, cardFaceIsInstantOrSorcery x.2 = false) →
      ∀ x ∈ l.foldl step a, cardFaceIsInstantOrSorcery x.2 = false := by
    intro l
    induction l with
    | nil => intro a ha x hx; exact ha x hx
    | cons y ys ih =>
      intro a ha
      exact ih (step a y) (hstep a y ha)
  rw [← Array.foldl_toList] at he
  exact hinv xs.toList acc hacc e he

private theorem resolveCopyTokenCandidates_all_not_instantOrSorcery
    (g : Game) (ref : ObjectExpr) (mods : Array CopyModification) (x : Nat)
    (copyEnv : StoredEvalEnv) (controller : PlayerId)
    (entry : Option ObjectId × CardDef)
    (hmem : entry ∈ g.resolveCopyTokenCandidates ref mods x copyEnv controller) :
    cardFaceIsInstantOrSorcery entry.2 = false := by
  unfold resolveCopyTokenCandidates at hmem
  cases ref with
  | this =>
    exact optBind_finalizeCopy_mem_not_instantOrSorcery _ _ mods _ entry hmem
  | triggerSubject =>
    dsimp only at hmem
    split at hmem
    · refine foldl_preserves_not_instantOrSorcery _ _ #[] (by simp) ?_ entry hmem
      intro a _ ha e he
      rcases Array.mem_append.mp he with h1 | h2
      · exact ha e h1
      · exact optBind_finalizeCopy_mem_not_instantOrSorcery _ _ mods _ e h2
    · exact optBind_finalizeCopy_mem_not_instantOrSorcery _ _ mods _ entry hmem
  | target slot =>
    dsimp only at hmem
    refine foldl_preserves_not_instantOrSorcery _ _ #[] (by simp) ?_ entry hmem
    intro a t ha e he
    cases t with
    | permanent _ =>
      rcases Array.mem_append.mp he with h1 | h2
      · exact ha e h1
      · exact optBind_finalizeCopy_mem_not_instantOrSorcery _ _ mods _ e h2
    | card _ =>
      rcases Array.mem_append.mp he with h1 | h2
      · exact ha e h1
      · exact optBind_finalizeCopy_mem_not_instantOrSorcery _ _ mods _ e h2
    | player _ => exact ha e he
  | stepObjects v =>
    dsimp only at hmem
    split at hmem
    · refine foldl_preserves_not_instantOrSorcery _ _ #[] (by simp) ?_ entry hmem
      intro a _ ha e he
      rcases Array.mem_append.mp he with h1 | h2
      · exact ha e h1
      · exact optBind_finalizeCopy_mem_not_instantOrSorcery _ _ mods _ e h2
    · simp at hmem
  | _ =>
    dsimp only at hmem
    rcases Array.mem_filterMap.mp hmem with ⟨view, _, hmap⟩
    rcases Option.map_eq_some_iff.mp hmap with ⟨c, hc, hent⟩
    rw [← hent]
    exact finalizeCopyTokenPrinted_not_instantOrSorcery _ mods _ c hc

/-- CR 111.5 / 304.4 / 307.4: `resolveReplacementTokenCard?` never returns an instant or
sorcery token (and returns `none` rather than substituting an unrelated fallback token). -/
theorem resolveReplacementTokenCard?_not_instantOrSorcery (g : Game) (env : EvalEnv)
    (tok : TokenSpec) (c : CardDef)
    (h : g.resolveReplacementTokenCard? env tok = some c) :
    cardFaceIsInstantOrSorcery c = false := by
  unfold resolveReplacementTokenCard? at h
  cases tok with
  | predefined p mods =>
    exact finalizePredefinedTokenPrinted_not_instantOrSorcery p mods c h
  | namedCard nc =>
    simp only [Option.some.injEq] at h
    rw [← h]
    exact namedCardTokenPrinted_not_instantOrSorcery nc
  | custom s =>
    dsimp only at h
    split at h
    · cases h
    · rename_i hnot
      simp only [Option.some.injEq] at h
      rw [← h]
      exact Bool.eq_false_iff.mpr hnot
  | copyOf ref mods =>
    dsimp only at h
    cases hl : (EvalExpr.evalObjects g env ref).toList with
    | nil => simp [hl] at h
    | cons hd _ =>
      rw [hl] at h
      cases hd with
      | live src =>
        exact finalizeCopyTokenPrinted_not_instantOrSorcery _ mods _ c h
      | lki eo =>
        exact finalizeCopyTokenPrinted_not_instantOrSorcery _ mods _ c h

/-- CR 111.5 / 304.4 / 307.4: `Game.resolveTokenPrinted?` never returns an instant or
sorcery token definition, across `.predefined`, `.namedCard`, `.custom`, and `.copyOf`. -/
theorem resolveTokenPrinted?_not_instantOrSorcery (g : Game) (spec : TokenSpec) (x : Nat)
    (copyEnv : StoredEvalEnv) (controller : PlayerId) (c : CardDef)
    (h : g.resolveTokenPrinted? spec x copyEnv controller = some c) :
    cardFaceIsInstantOrSorcery c = false := by
  unfold resolveTokenPrinted? at h
  cases spec with
  | predefined p mods =>
    exact finalizePredefinedTokenPrinted_not_instantOrSorcery p mods c h
  | namedCard nc =>
    simp only [Option.some.injEq] at h
    rw [← h]
    exact namedCardTokenPrinted_not_instantOrSorcery nc
  | custom s =>
    dsimp only at h
    split at h
    · cases h
    · rename_i hnot
      simp only [Option.some.injEq] at h
      rw [← h]
      exact Bool.eq_false_iff.mpr hnot
  | copyOf ref mods =>
    dsimp only at h
    split at h
    · rename_i h1
      simp only [Option.some.injEq] at h
      rw [← h]
      exact resolveCopyTokenCandidates_all_not_instantOrSorcery g ref mods x copyEnv controller
        ((g.resolveCopyTokenCandidates ref mods x copyEnv controller)[0]'(by omega))
        (Array.getElem_mem (by omega))
    · cases h

private theorem logMsg_objects_is (g : Game) (msg : String) :
    (g.logMsg msg).objects = g.objects := by
  unfold Game.logMsg Game.change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.logMsg msg) none (fun _ _ _ h => nomatch h)]
  rfl

private theorem logMsg_players_is (g : Game) (msg : String) :
    (g.logMsg msg).players = g.players := by
  unfold Game.logMsg Game.change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.logMsg msg) none (fun _ _ _ h => nomatch h)]
  rfl

private theorem logMsg_events_eq_push (g : Game) (msg : String) :
    (g.logMsg msg).events = g.events.push (GameEvent.engine g.turnNumber (.logMsg msg)) := by
  unfold Game.logMsg Game.change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.logMsg msg) none (fun _ _ _ h => nomatch h)]
  rfl

/-- CR 111.5 / 304.4 / 307.4: Calling `createOneToken` with a prohibited instant/sorcery
`CardDef` returns `noTokenCreated`, leaves `objects` and `players` unchanged, and records
no rules events (only a single engine log entry). -/
theorem createOneToken_prohibited_noop (g : Game) (controller : PlayerId) (printed : CardDef)
    (tapped attacking : Bool) (attackingTarget : Option AttackTarget)
    (extraCounters : CounterBag) (recordRecent : Bool) (cause : Option EventCause)
    (attachToPlayer : Option PlayerId) (attachToHost : Option ObjectId) (isEmbalmed : Bool)
    (hpaused : g.sbaPaused = false) (hlive : g.stillInGame controller = true)
    (hprohib : g.tokenProhibited controller printed = true) :
    let res := g.createOneToken controller printed tapped attacking attackingTarget
      extraCounters recordRecent cause attachToPlayer attachToHost isEmbalmed
    res.1.objects = g.objects ∧
    res.1.players = g.players ∧
    (∃ msg, res.1.events = g.events.push (GameEvent.engine g.turnNumber (.logMsg msg))) ∧
    res.2 = noTokenCreated controller printed := by
  simp [createOneToken, hpaused, hlive, hprohib, logMsg_objects_is, logMsg_players_is,
    logMsg_events_eq_push]
  exact ⟨_, rfl⟩

/-- CR 111.5 / 304.4 / 307.4: Calling `createToken` (even with `applyFoodBonus = true` and
`count > 0`, where token doublers or bonus-token replacements like *Chatterfang* exist)
with a prohibited instant/sorcery `CardDef` (including single-faced, split, MDFC, or TDFC
without an applicable `.entersBackFaceUp` replacement) creates zero tokens (and zero bonus
tokens), returning `noTokenCreated`, leaving `objects` and `players` unchanged, and
recording no rules events (only a single engine log entry). -/
theorem createToken_prohibited_noop (g : Game) (controller : PlayerId) (printed : CardDef)
    (tapped batch attacking : Bool) (attackingTarget : Option AttackTarget)
    (applyFoodBonus : Bool) (extraCounters : CounterBag) (recordRecent : Bool)
    (cause : Option EventCause) (count : Nat)
    (attachToPlayer : Option PlayerId) (attachToHost : Option ObjectId) (isEmbalmed : Bool)
    (hcnt : count ≠ 0) (hpaused : g.sbaPaused = false) (hlive : g.stillInGame controller = true)
    (hprohib : g.tokenProhibited controller printed = true) :
    let res := g.createToken controller printed tapped batch attacking attackingTarget
      applyFoodBonus extraCounters recordRecent cause count attachToPlayer attachToHost isEmbalmed
    res.1.objects = g.objects ∧
    res.1.players = g.players ∧
    (∃ msg, res.1.events = g.events.push (GameEvent.engine g.turnNumber (.logMsg msg))) ∧
    res.2 = noTokenCreated controller printed := by
  have hbeq : (count == 0) = false := by
    cases count with
    | zero => exact absurd rfl hcnt
    | succ _ => rfl
  simp [createToken, hbeq, hpaused, hlive, hprohib,
    logMsg_objects_is, logMsg_players_is, logMsg_events_eq_push]
  exact ⟨_, rfl⟩

/-! ### 6. CR 701.40g / 701.58g / 701.27e / 701.28e / 103.6: Face-Up, Transform, & Opening-Hand Guards -/

private theorem applyChange_player_revealed_eq_is (g : Game) (p : PlayerId)
    (ids : Array ObjectId) (evIdx? : Option Nat) :
    g.applyChange (.rules (.player (.revealed p ids))) evIdx? = g := rfl

private theorem record_revealed_inBatch_objects_is (g : Game) (t : Nat) (p : PlayerId)
    (ids : Array ObjectId) (cause : Option EventCause)
    (hb : g.currentBatch.isSome = true) :
    (g.record (GameEvent.revealed t p ids cause)).objects = g.objects := by
  cases hcb : g.currentBatch with
  | none => simp [hcb] at hb
  | some pair =>
    rcases pair with ⟨bid, bc⟩
    unfold Game.record Game.applyEvent GameEvent.revealed
    rw [hcb]
    dsimp only [applySingleRulesEventInBatch]
    rw [hcb]
    dsimp only [Option.map, Option.join, Option.bind, id, GameEvent.change]
    rcases hrc : g.resolveCauseInBatch bc (cause.getD (.oneShotEffect none none (some p))) with
      ⟨cause', bumpId?, nextBc⟩
    rw [applyChange_player_revealed_eq_is]
    cases bumpId? <;> rfl

private theorem record_revealed_inBatch_players_is (g : Game) (t : Nat) (p : PlayerId)
    (ids : Array ObjectId) (cause : Option EventCause)
    (hb : g.currentBatch.isSome = true) :
    (g.record (GameEvent.revealed t p ids cause)).players = g.players := by
  cases hcb : g.currentBatch with
  | none => simp [hcb] at hb
  | some pair =>
    rcases pair with ⟨bid, bc⟩
    unfold Game.record Game.applyEvent GameEvent.revealed
    rw [hcb]
    dsimp only [applySingleRulesEventInBatch]
    rw [hcb]
    dsimp only [Option.map, Option.join, Option.bind, id, GameEvent.change]
    rcases hrc : g.resolveCauseInBatch bc (cause.getD (.oneShotEffect none none (some p))) with
      ⟨cause', bumpId?, nextBc⟩
    rw [applyChange_player_revealed_eq_is]
    cases bumpId? <;> rfl

private theorem record_revealed_inBatch_turnNumber_is (g : Game) (t : Nat) (p : PlayerId)
    (ids : Array ObjectId) (cause : Option EventCause)
    (hb : g.currentBatch.isSome = true) :
    (g.record (GameEvent.revealed t p ids cause)).turnNumber = g.turnNumber := by
  cases hcb : g.currentBatch with
  | none => simp [hcb] at hb
  | some pair =>
    rcases pair with ⟨bid, bc⟩
    unfold Game.record Game.applyEvent GameEvent.revealed
    rw [hcb]
    dsimp only [applySingleRulesEventInBatch]
    rw [hcb]
    dsimp only [Option.map, Option.join, Option.bind, id, GameEvent.change]
    rcases hrc : g.resolveCauseInBatch bc (cause.getD (.oneShotEffect none none (some p))) with
      ⟨cause', bumpId?, nextBc⟩
    rw [applyChange_player_revealed_eq_is]
    cases bumpId? <;> rfl

private theorem record_revealed_inBatch_events_is (g : Game) (t : Nat) (p : PlayerId)
    (ids : Array ObjectId) (cause : Option EventCause)
    (hb : g.currentBatch.isSome = true) :
    ∃ cause' bid,
      (g.record (GameEvent.revealed t p ids cause)).events =
        g.events.push (.rules t (.player (.revealed p ids)) cause' (some bid)) := by
  cases hcb : g.currentBatch with
  | none => simp [hcb] at hb
  | some pair =>
    rcases pair with ⟨bid, bc⟩
    unfold Game.record Game.applyEvent GameEvent.revealed
    rw [hcb]
    dsimp only [applySingleRulesEventInBatch]
    rw [hcb]
    dsimp only [Option.map, Option.join, Option.bind, id, GameEvent.change]
    rcases hrc : g.resolveCauseInBatch bc (cause.getD (.oneShotEffect none none (some p))) with
      ⟨cause', bumpId?, nextBc⟩
    rw [applyChange_player_revealed_eq_is]
    cases bumpId? with
    | none => exact ⟨cause', bid, rfl⟩
    | some _ => exact ⟨cause', bid, rfl⟩

/-- CR 701.40g / 701.58g / 304.4 / 307.4: Inside an active batch, calling `turnPermanentFaceUp`
on a face-down permanent represented by an instant or sorcery card leaves `g.objects` unchanged
(so `status.faceDown` stays `true` and it is never turned face up). -/
theorem turnPermanentFaceUp_instantOrSorcery_inBatch_preserves_objects
    (g : Game) (actor : PlayerId) (id : ObjectId) (o : GameObject)
    (cause : EventCause) (putMega : Bool) (chosenX : Nat)
    (hfind : g.findObject? id = some o)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = true)
    (his : cardFaceIsInstantOrSorcery (g.unmaskedCopiableValues o) = true)
    (hb : g.currentBatch.isSome = true) :
    (g.turnPermanentFaceUp actor id cause putMega chosenX).objects = g.objects := by
  unfold Game.turnPermanentFaceUp
  simp only [hfind, Option.filter, hbf, hfd, Bool.and_self, ↓reduceIte, his]
  rw [logMsg_objects_is]
  exact record_revealed_inBatch_objects_is g g.turnNumber ((g.controllerOf o).getD actor)
    #[o.id] (some (.gameRule .faceDownReveal)) hb

/-- CR 701.40g / 701.58g: Inside an active batch, rejecting `turnPermanentFaceUp` on a face-down
instant or sorcery preserves `g.players`. -/
theorem turnPermanentFaceUp_instantOrSorcery_inBatch_preserves_players
    (g : Game) (actor : PlayerId) (id : ObjectId) (o : GameObject)
    (cause : EventCause) (putMega : Bool) (chosenX : Nat)
    (hfind : g.findObject? id = some o)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = true)
    (his : cardFaceIsInstantOrSorcery (g.unmaskedCopiableValues o) = true)
    (hb : g.currentBatch.isSome = true) :
    (g.turnPermanentFaceUp actor id cause putMega chosenX).players = g.players := by
  unfold Game.turnPermanentFaceUp
  simp only [hfind, Option.filter, hbf, hfd, Bool.and_self, ↓reduceIte, his]
  rw [logMsg_players_is]
  exact record_revealed_inBatch_players_is g g.turnNumber ((g.controllerOf o).getD actor)
    #[o.id] (some (.gameRule .faceDownReveal)) hb

/-- CR 701.40g / 701.58g / 304.4 / 307.4: Inside an active batch, attempting to turn a face-down
instant or sorcery card face up records ONLY a `PlayerEvent.revealed` rules event attributed
to its controller (`(g.controllerOf o).getD actor`) with cause `.gameRule .faceDownReveal`
(so enclosing `StepOutcome`s such as *Etrata, Deadly Fugitive* do not treat the failed
turn-face-up as succeeding), followed by one engine log entry, and emits NO
`PermanentEvent.turnedFaceUp` event. -/
theorem turnPermanentFaceUp_instantOrSorcery_inBatch_records_revealed
    (g : Game) (actor : PlayerId) (id : ObjectId) (o : GameObject)
    (cause : EventCause) (putMega : Bool) (chosenX : Nat)
    (hfind : g.findObject? id = some o)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = true)
    (his : cardFaceIsInstantOrSorcery (g.unmaskedCopiableValues o) = true)
    (hb : g.currentBatch.isSome = true) :
    ∃ cause' bid msg,
      (g.turnPermanentFaceUp actor id cause putMega chosenX).events =
        (g.events.push (.rules g.turnNumber
          (.player (.revealed ((g.controllerOf o).getD actor) #[o.id]))
          cause' (some bid))).push (GameEvent.engine g.turnNumber (.logMsg msg)) := by
  unfold Game.turnPermanentFaceUp
  simp only [hfind, Option.filter, hbf, hfd, Bool.and_self, ↓reduceIte, his]
  rw [logMsg_events_eq_push]
  rw [record_revealed_inBatch_turnNumber_is g g.turnNumber ((g.controllerOf o).getD actor)
    #[o.id] (some (.gameRule .faceDownReveal)) hb]
  rcases record_revealed_inBatch_events_is g g.turnNumber ((g.controllerOf o).getD actor)
    #[o.id] (some (.gameRule .faceDownReveal)) hb with ⟨cause', bid, hev⟩
  exact ⟨cause', bid, _, by rw [hev]⟩

/-- CR 701.40g / 701.58g: Rejecting `turnPermanentFaceUp` on a face-down instant or sorcery
preserves `Game.CoreInv`. -/
theorem turnPermanentFaceUp_instantOrSorcery_preserves_coreInv
    (g : Game) (actor : PlayerId) (id : ObjectId) (o : GameObject)
    (cause : EventCause) (putMega : Bool) (chosenX : Nat)
    (hinv : g.CoreInv)
    (hfind : g.findObject? id = some o)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = true)
    (his : cardFaceIsInstantOrSorcery (g.unmaskedCopiableValues o) = true) :
    (g.turnPermanentFaceUp actor id cause putMega chosenX).CoreInv := by
  unfold Game.turnPermanentFaceUp
  simp only [hfind, Option.filter, hbf, hfd, Bool.and_self, ↓reduceIte, his]
  exact logMsg_preserves_coreInv _ (record_revealed_preserves_coreInv _ _ _ _ hinv)

/-- CR 701.27e / 701.28e / 304.4 / 307.4: Transforming or converting a permanent whose other
face satisfies `cardFaceIsInstantOrSorcery` (including non-Room split faces) leaves `objects`
unchanged and records no rules events (only a single engine log entry). -/
theorem transformPermanent_cardFaceIsInstantOrSorcery_noop
    (g : Game) (ctrl : PlayerId) (oid : ObjectId) (o : GameObject) (face : CardDef)
    (cause : Option EventCause := none)
    (hfind : g.findObject? oid = some o) (hbf : o.isOnBattlefield = true)
    (hmeld : o.meldCards.isSome = false) (hcant : g.cantTransformFull o = false)
    (hfd : o.status.faceDown = false) (hres : g.resolvingAbility = none)
    (hother : o.printed.otherFace = some face)
    (his : cardFaceIsInstantOrSorcery face = true) :
    (g.transformPermanent ctrl (some oid) cause).objects = g.objects ∧
    (∃ msg, (g.transformPermanent ctrl (some oid) cause).events =
      g.events.push (GameEvent.engine g.turnNumber (.logMsg msg))) := by
  simp [transformPermanent, withSourceOnBattlefield, hfind, hbf, hmeld, hcant, hfd,
    hres, hother, his, logMsg_objects_is, logMsg_events_eq_push]
  exact ⟨_, rfl⟩

/-- CR 103.6 / 304.4 / 307.4: If an opening-hand card did not enter the battlefield
(`followMovedToZone? fromId (· == .battlefield) = none`), `finishBeginOnBattlefieldWith`
suppresses the conditional `"If you do, exile a card from your hand"` follow-up
(`exileOwner?` becomes `none`). -/
theorem finishBeginOnBattlefieldWith_not_entered_skips_exile
    (g : Game) (drain : TrampolineDrain) (fromId : ObjectId)
    (remainingIds : Array ObjectId) (exileOwner? : Option PlayerId)
    (hnotEnt : g.followMovedToZone? fromId (· == Zone.battlefield) = none)
    (hnoPend : ∀ p cs, g.pending ≠ .chooseReplacement p cs) :
    g.finishBeginOnBattlefieldWith drain fromId remainingIds exileOwner? =
      g.continueOpeningBeginWith drain remainingIds := by
  unfold finishBeginOnBattlefieldWith
  rw [hnotEnt]
  dsimp only
  split
  · rename_i p cs hp
    exact absurd hp (hnoPend p cs)
  · rfl

end Game
end Mtg.Engine
