import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Deck
import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.Combat
import Mtg.Engine.Game.ProposalReversal.Remap
import Mtg.Engine.Proofs.LayersReplacement
import Mtg.Engine.Proofs.RulesAbsorbLayer6

/-!
# CR 702.64 Absorb Rendering, Prevention Collection, Arithmetic, CR 615.12 / 616.1 Replacement Loop, Combat, Fight & Downstream Damage Proofs (`Mtg.Engine.Proofs.RulesAbsorb`)

Re-exports `Mtg.Engine.Proofs.RulesAbsorbLayer6` (CR 702.64a AST / `CountedKeyword.absorb` &
`ParamKeywordTag.counted .absorb` metadata and parsing / `KeywordTag` matching & `hasTag`
equivalence / pure `AstTransform` invariance / `KeywordAbility.expand` producing the sole
CR 702.64a static damage-prevention ability `absorbStaticAbility n` with exact injectivity /
Layer-3 text-change invariance including color-word & subtype immunity, CR 702.64c cumulative
keyword multiplicity & trigger-free `expandedKeywordTriggers`, CR 122.1b absence of absorb keyword
counters, and CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 708.2a Layer-6 / LKI / face-down /
snapshot consistency) and proves the complete CR 702.64a–c runtime semantics
(`Card/CostManaPrint.lean`, `Deck.lean`, `Game/ProposalReversal/Remap.lean`,
`Game/Layers/ReplacementLoop.lean`, `Game/Damage.lean`, `Game/CombatAssignment.lean`,
`Game/Combat.lean`):

- **CR 702.64a / CR 903.4 / CR 734.1 (Oracle Rendering, Commander Color Identity & Proposal Remap)**:
  - Canonical Oracle rendering (`isInlineKeyword = false`, `"absorb N"` / `"Absorb N"`), zero
    Commander color identity contribution (`keywordColors`), and `remapProposalPrevKind` preservation
    of `.preventStaticDamageToPermanent tid n`.
- **CR 702.64a–c / CR 615.10 / CR 700.7 (Absorb Prevention Item Collection)**:
  - `absorbPreventionItem?` & `absorbPreventionItems`: `Absorb 0` emits no candidate (preventing
    spurious CR 616.1 prompts and `DamageEvent.prevented` events); each positive instance `n > 0`
    emits `.prevention { id := { kind := .absorbPreventDamage idx n, object := some o.id }, ... }`
    with pairwise-distinct `ReplacementId`s (even for identical `Absorb n, Absorb n` per
    CR 702.64c), pairwise commutativity under `replacementPairCommutes`, and full applicability to
    noncreature permanents (Planeswalkers CR 120.3c, Battles CR 120.3h, uncrewed Vehicles) per
    CR 700.7.
- **CR 702.64a–c / CR 615.6 / CR 615.7 / CR 615.10 (Static Prevention Step Arithmetic)**:
  - Exact partial and full prevention formulas for `applyStaticDamagePreventionStep`, exact
    damage conservation (`amount' + preventedAmount' = amount + preventedAmount`), preservation of
    `consumedPreventions` (static CR 615.10 prevention never depletes CR 615.7 finite shields),
    exact pairwise commutativity and additive folding (`ns.foldl` equals single-step prevention of
    `ns.sum`), and explicit algebraic non-commutativity witnesses against damage multipliers and
    additive damage modifiers.
- **CR 615.12 / CR 616.1 / CR 702.64a–c (End-to-End `Game.replaceDamage` Contracts)**:
  - Zero/non-positive damage short-circuit (CR 120.8); CR 615.12 global vs. combat-only
    `damageCantBePrevented` and full Absorb suppression under `unpreventable = true`; `Absorb 0`
    exact no-op (both standalone and alongside damage multipliers); single `Absorb a` exact partial
    and full prevention; exact runtime equivalence between `Keyword.absorb a` and explicit
    CR 702.64a static wording (`absorbStaticAbility a`); dual cumulative `Absorb a, Absorb b`
    auto-application without spurious CR 616.1 prompts; CR 702.64b per-source and per-event
    independence (applying full `Absorb a` separately to distinct sources and to distinct damage
    events from the same source); player-damage isolation (Absorb applies only to damage dealt to
    the permanent with Absorb); CR 616.1 interactive prompt (`choice? = some (chooser, ...)`) when
    Absorb meets a non-commuting damage multiplier; explicit `replacementOrder` evaluation for
    Absorb-first `(n - a) * factor` vs. Multiplier-first `n * factor - min (n * factor) a`; and
    3-step CR 702.64c interleaved ordering `Absorb a → × factor → Absorb b`.
- **CR 702.64a–b / CR 120.3c–f,h / CR 120.8 / CR 120.10 / CR 701.14 / CR 702.2 /
  CR 702.15 / CR 702.19b / CR 702.80 / CR 702.90 (Downstream Marking, Combat, Fight & Trample)**:
  - `recordDamagePrevented` zero suppression vs. positive recording; `applyMarkedDamage` zero
    no-op (suppressing `DamageEvent.dealt`, damage triggers, marked damage, Wither/Infect `-1 / -1`
    counters, Deathtouch SBA, Planeswalker loyalty loss, Battle defense loss, and excess damage);
    `markDamageOn` full vs. partial Absorb prevention routing; `dealDamageToPermanentCore` Lifelink
    suppression to `0` on full prevention; `dealCombatStepToCreature` &
    `dealCombatStepToPlayerOrPw` combat damage routing through `replaceDamage`; `fightCreatures`
    single `2 * power` event on self-fight (CR 701.14c) vs. per-source fight events (CR 701.14a);
    and `lethalRemaining` complete independence from Absorb (CR 702.19b Trample & CR 702.2c
    Deathtouch lethal assignment ignoring prevention).
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdAb : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdAb : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instReflBEqEffectIdAb : ReflBEq EffectId where
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instReflBEqCounterKindAb : ReflBEq CounterKind where
  rfl {a} := by
    change (a.ctorIdx == a.ctorIdx) = true
    exact Nat.beq_refl a.ctorIdx

private local instance instReflBEqColorAb : ReflBEq Color where
  rfl {a} := by cases a <;> rfl

private local instance instReflBEqCardTypeAb : ReflBEq CardType where
  rfl {a} := Nat.beq_refl a.ctorIdx

private local instance instReflBEqCardSubtypeAb : ReflBEq CardSubtype where
  rfl {a} := by cases a with | mk i => exact beq_self_eq_true i

private local instance instReflBEqAttackTargetAb : ReflBEq AttackTarget where
  rfl {a} := by
    change instBEqAttackTarget.beq a a = true
    cases a <;> unfold instBEqAttackTarget.beq <;> simp

private local instance instReflBEqReplacementEffectKindAb : ReflBEq ReplacementEffectKind where
  rfl {a} := by
    change instBEqReplacementEffectKind.beq a a = true
    cases a <;> first | rfl | (unfold instBEqReplacementEffectKind.beq; dsimp only [ReplacementEffectKind.ctorIdx]; simp)

private local instance instReflBEqReplacementIdAb : ReflBEq ReplacementId where
  rfl {a} := by
    change instBEqReplacementId.beq a a = true
    cases a
    unfold instBEqReplacementId.beq
    simp

private theorem absorbReplId_beq_iff (i1 i2 n1 n2 : Nat) (o1 o2 : ObjectId) :
    (({ kind := .absorbPreventDamage i1 n1, object := some o1 } : ReplacementId) ==
      { kind := .absorbPreventDamage i2 n2, object := some o2 }) = true ↔
      i1 = i2 ∧ n1 = n2 ∧ o1 = o2 := by
  change instBEqReplacementId.beq _ _ = true ↔ _
  unfold instBEqReplacementId.beq
  have hk : (ReplacementEffectKind.absorbPreventDamage i1 n1 == .absorbPreventDamage i2 n2) =
      (i1 == i2 && n1 == n2) := by
    change instBEqReplacementEffectKind.beq _ _ = _
    unfold instBEqReplacementEffectKind.beq
    simp [ReplacementEffectKind.ctorIdx]
  simp [hk, and_assoc]

private theorem absorbReplId_ne_of_idx_ne {i1 i2 n1 n2 : Nat} {o1 o2 : ObjectId}
    (hne : i1 ≠ i2) :
    (({ kind := .absorbPreventDamage i1 n1, object := some o1 } : ReplacementId) ==
      { kind := .absorbPreventDamage i2 n2, object := some o2 }) = false := by
  cases h : (({ kind := .absorbPreventDamage i1 n1, object := some o1 } : ReplacementId) ==
      { kind := .absorbPreventDamage i2 n2, object := some o2 }) with
  | false => rfl
  | true =>
    have ⟨hi, _, _⟩ := (absorbReplId_beq_iff i1 i2 n1 n2 o1 o2).mp h
    exact absurd hi hne

private theorem absorbReplId_ne_of_kind_ne (i n : Nat) (o : ObjectId) (rid : ReplacementId)
    (hk : ∀ a b, rid.kind ≠ .absorbPreventDamage a b) :
    (({ kind := .absorbPreventDamage i n, object := some o } : ReplacementId) == rid) = false ∧
    (rid == ({ kind := .absorbPreventDamage i n, object := some o } : ReplacementId)) = false := by
  cases rid with
  | mk kind obj pl gr ef ck ab =>
    dsimp only at hk
    have hneq1 : (ReplacementEffectKind.absorbPreventDamage i n == kind) = false := by
      cases kind with
      | absorbPreventDamage a b => exact absurd rfl (hk a b)
      | _ => rfl
    have hneq2 : (kind == ReplacementEffectKind.absorbPreventDamage i n) = false := by
      cases kind with
      | absorbPreventDamage a b => exact absurd rfl (hk a b)
      | _ => rfl
    constructor <;> (unfold BEq.beq instBEqReplacementId; simp [instBEqReplacementId.beq, hneq1, hneq2])

/-! ### 5. CR 702.64a / CR 903.4 / CR 734.1 — Oracle Rendering, Commander Color Identity & Proposal Remapping -/

namespace KeywordAbility

/-- CR 702.64a: `Absorb N` is a counted keyword printed on its own line (`isInlineKeyword = false`),
distinct from comma-separated simple keyword lists. -/
theorem isInlineKeyword_absorb (n : Nat) :
    KeywordAbility.isInlineKeyword (.counted .absorb n) = false := rfl

/-- CR 702.64a: Canonical lowercase Oracle text of `Absorb n` is `"absorb <n>"`. -/
theorem toOracleStr_absorb_lower (ctx : PrintCtx) (n : Nat) :
    KeywordAbility.toOracleStr { ctx with capitalize := false } (.counted .absorb n) =
      s!"absorb {n}" := rfl

/-- CR 702.64a: Canonical capitalized Oracle text of `Absorb n` is `capitalizeAscii "absorb <n>"`. -/
theorem toOracleStr_absorb_cap (ctx : PrintCtx) (n : Nat) :
    KeywordAbility.toOracleStr { ctx with capitalize := true } (.counted .absorb n) =
      capitalizeAscii s!"absorb {n}" := rfl

/-- CR 702.64a: Concrete capitalized rendering of `Absorb 1` (e.g. *Lymph Sliver*) is `"Absorb 1"`. -/
theorem toOracleStr_absorb_one_cap (ctx : PrintCtx) :
    KeywordAbility.toOracleStr { ctx with capitalize := true } (.counted .absorb 1) =
      "Absorb 1" := by
  rw [toOracleStr_absorb_cap]
  unfold capitalizeAscii
  apply String.toList_inj.mp
  decide

/-- CR 702.64a: Concrete capitalized rendering of `Absorb 0` is `"Absorb 0"`. -/
theorem toOracleStr_absorb_zero_cap (ctx : PrintCtx) :
    KeywordAbility.toOracleStr { ctx with capitalize := true } (.counted .absorb 0) =
      "Absorb 0" := by
  rw [toOracleStr_absorb_cap]
  unfold capitalizeAscii
  apply String.toList_inj.mp
  decide

end KeywordAbility

/-- CR 903.4 / CR 702.64a: `Absorb N` contains no colored mana symbols and contributes
`ColorSet.empty` to Commander color identity. -/
theorem keywordColors_absorb_empty (n : Nat) :
    keywordColors (.counted .absorb n) = ColorSet.empty := rfl

namespace Game

/-- CR 734.1 / CR 702.64a: Proposal-reversal ID remapping preserves the static prevention amount
`n` on `.preventStaticDamageToPermanent tid n` while remapping `tid`. -/
theorem remapProposalPrevKind_preventStaticDamageToPermanent (ro : ObjectId → ObjectId)
    (tid : ObjectId) (n : Nat) :
    remapProposalPrevKind ro (.preventStaticDamageToPermanent tid n) =
      .preventStaticDamageToPermanent (ro tid) n := rfl

/-! ### 6. CR 702.64a–c / CR 615.10 / CR 700.7 — Absorb Prevention Item Collection -/

/-- CR 702.64a: `Absorb 0` emits no damage-prevention candidate (`none`), so it prevents no damage
and never triggers CR 616.1 ordering prompts. -/
theorem absorbPreventionItem?_zero (o : GameObject) (ctrl? : Option PlayerId)
    (curAffected : PlayerId) (idx : Nat) :
    absorbPreventionItem? o ctrl? curAffected idx 0 = none := rfl

/-- CR 702.64a–c / CR 615.10: Any positive `Absorb n` (`0 < n`) emits the exact
`.preventStaticDamageToPermanent o.id n` prevention item keyed by `.absorbPreventDamage idx n`. -/
theorem absorbPreventionItem?_pos (o : GameObject) (ctrl? : Option PlayerId)
    (curAffected : PlayerId) (idx n : Nat) (hpos : 0 < n) :
    absorbPreventionItem? o ctrl? curAffected idx n =
      some (.prevention {
        id := { kind := .absorbPreventDamage idx n, object := some o.id }
        source := some o.id
        controller := ctrl?
        affectedPlayer := curAffected
        kind := .preventStaticDamageToPermanent o.id n
      }) := by
  unfold absorbPreventionItem?
  simp [hpos]

/-- CR 702.64a: When `o` has no Absorb instances in Layer 6 (`g.absorbValues o = #[]`),
`absorbPreventionItems` is empty. -/
theorem absorbPreventionItems_empty (g : Game) (o : GameObject) (curAffected : PlayerId)
    (hvals : g.absorbValues o = #[]) :
    g.absorbPreventionItems o curAffected = #[] := by
  unfold absorbPreventionItems
  rw [hvals]
  rfl

/-- CR 702.64a: A single `Absorb 0` instance emits zero prevention items. -/
theorem absorbPreventionItems_singleton_zero (g : Game) (o : GameObject) (curAffected : PlayerId)
    (hvals : g.absorbValues o = #[0]) :
    g.absorbPreventionItems o curAffected = #[] := by
  unfold absorbPreventionItems
  rw [hvals]
  rfl

/-- CR 702.64a / CR 615.10 / CR 700.7: A single positive `Absorb n` (`0 < n`) on `o` emits the
exact singleton prevention item with `idx = 0`, `amount = n`, `source = some o.id`,
`controller = g.controllerOf o`, and `affectedPlayer = curAffected` (independently of whether `o`
is currently a creature, per CR 700.7). -/
theorem absorbPreventionItems_singleton_pos (g : Game) (o : GameObject) (curAffected : PlayerId)
    (n : Nat) (hvals : g.absorbValues o = #[n]) (hpos : 0 < n) :
    g.absorbPreventionItems o curAffected =
      #[.prevention {
        id := { kind := .absorbPreventDamage 0 n, object := some o.id }
        source := some o.id
        controller := g.controllerOf o
        affectedPlayer := curAffected
        kind := .preventStaticDamageToPermanent o.id n
      }] := by
  unfold absorbPreventionItems
  rw [hvals]
  change ((#[n] : Array Nat).zipIdx).filterMap
    (fun (absorbN, idx) => absorbPreventionItem? o (g.controllerOf o) curAffected idx absorbN) = _
  rw [show (#[n] : Array Nat).zipIdx = #[(n, 0)] from by apply Array.ext'; simp]
  apply Array.ext'
  simp [absorbPreventionItem?_pos o (g.controllerOf o) curAffected 0 n hpos]

/-- CR 702.64c: Two positive Absorb instances `#[a, b]` (including identical `a = b`) emit two
separate prevention items with distinct indices `0` and `1` (hence distinct `ReplacementId`s). -/
theorem absorbPreventionItems_pair_pos (g : Game) (o : GameObject) (curAffected : PlayerId)
    (a b : Nat) (hvals : g.absorbValues o = #[a, b]) (ha : 0 < a) (hb : 0 < b) :
    g.absorbPreventionItems o curAffected =
      #[.prevention {
          id := { kind := .absorbPreventDamage 0 a, object := some o.id }
          source := some o.id
          controller := g.controllerOf o
          affectedPlayer := curAffected
          kind := .preventStaticDamageToPermanent o.id a
        },
        .prevention {
          id := { kind := .absorbPreventDamage 1 b, object := some o.id }
          source := some o.id
          controller := g.controllerOf o
          affectedPlayer := curAffected
          kind := .preventStaticDamageToPermanent o.id b
        }] := by
  unfold absorbPreventionItems
  rw [hvals]
  rw [show (#[a, b] : Array Nat).zipIdx = #[(a, 0), (b, 1)] from by apply Array.ext'; simp]
  apply Array.ext'
  simp [absorbPreventionItem?_pos o (g.controllerOf o) curAffected 0 a ha,
    absorbPreventionItem?_pos o (g.controllerOf o) curAffected 1 b hb]

/-- CR 702.64a,c: Mixed `#[a, 0]` (`0 < a`) keeps the positive instance at index `0` and drops the
zero instance cleanly. -/
theorem absorbPreventionItems_pair_pos_zero (g : Game) (o : GameObject) (curAffected : PlayerId)
    (a : Nat) (hvals : g.absorbValues o = #[a, 0]) (ha : 0 < a) :
    g.absorbPreventionItems o curAffected =
      #[.prevention {
        id := { kind := .absorbPreventDamage 0 a, object := some o.id }
        source := some o.id
        controller := g.controllerOf o
        affectedPlayer := curAffected
        kind := .preventStaticDamageToPermanent o.id a
      }] := by
  unfold absorbPreventionItems
  rw [hvals]
  rw [show (#[a, 0] : Array Nat).zipIdx = #[(a, 0), (0, 1)] from by apply Array.ext'; simp]
  apply Array.ext'
  simp [absorbPreventionItem?_pos o (g.controllerOf o) curAffected 0 a ha,
    absorbPreventionItem?_zero]

/-- CR 702.64a–c / CR 615.10 / CR 700.7: Every item emitted by `absorbPreventionItems` is a
`.prevention` with `kind = .preventStaticDamageToPermanent o.id n` (`0 < n`), `source = some o.id`,
`controller = g.controllerOf o`, `affectedPlayer = curAffected`, and
`id = { kind := .absorbPreventDamage idx n, object := some o.id }`. -/
theorem mem_absorbPreventionItems_spec (g : Game) (o : GameObject) (curAffected : PlayerId)
    {it : ReplacementOrPrevention} (hmem : it ∈ g.absorbPreventionItems o curAffected) :
    ∃ idx n, 0 < n ∧
      it = .prevention {
        id := { kind := .absorbPreventDamage idx n, object := some o.id }
        source := some o.id
        controller := g.controllerOf o
        affectedPlayer := curAffected
        kind := .preventStaticDamageToPermanent o.id n
      } := by
  unfold absorbPreventionItems at hmem
  have hlist : it ∈ ((g.absorbValues o).zipIdx.toList.filterMap
      fun p => absorbPreventionItem? o (g.controllerOf o) curAffected p.2 p.1) := by
    rw [← Array.toList_filterMap]
    exact Array.mem_toList_iff.mpr hmem
  rcases List.mem_filterMap.mp hlist with ⟨⟨n, idx⟩, _, hsome⟩
  by_cases hpos : 0 < n
  · rw [absorbPreventionItem?_pos o (g.controllerOf o) curAffected idx n hpos] at hsome
    cases hsome
    exact ⟨idx, n, hpos, rfl⟩
  · have hzero : n = 0 := Nat.eq_zero_of_not_pos hpos
    subst hzero
    rw [absorbPreventionItem?_zero] at hsome
    cases hsome

/-- CR 702.64c / CR 616.1: Every pair of items emitted by `absorbPreventionItems` commutes under
`replacementPairCommutes`, so multiple Absorb instances on the same permanent never require an
interactive ordering prompt between themselves. -/
theorem absorbPreventionItems_pairwise_commute (g : Game) (o : GameObject) (curAffected : PlayerId)
    {it1 it2 : ReplacementOrPrevention}
    (h1 : it1 ∈ g.absorbPreventionItems o curAffected)
    (h2 : it2 ∈ g.absorbPreventionItems o curAffected) :
    replacementPairCommutes it1 it2 = true := by
  rcases mem_absorbPreventionItems_spec g o curAffected h1 with ⟨_, _, _, rfl⟩
  rcases mem_absorbPreventionItems_spec g o curAffected h2 with ⟨_, _, _, rfl⟩
  exact replacementPairCommutes_staticPartial_pair _ _ o.id o.id _ _ rfl rfl

private theorem list_zipIdx_nodup_snd {α : Type} (xs : List α) (start : Nat) :
    ((xs.zipIdx start).map Prod.snd).Nodup := by
  induction xs generalizing start with
  | nil => simp
  | cons x rest ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (start + 1)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨⟨_, idx⟩, hp, rfl⟩
    have hge := (List.mem_zipIdx hp).1
    omega

private theorem list_filterMap_absorb_ids_nodup (o : GameObject) (ctrl? : Option PlayerId)
    (curAffected : PlayerId) (ps : List (Nat × Nat))
    (hnodup : (ps.map Prod.snd).Nodup) :
    ((ps.filterMap (fun p => absorbPreventionItem? o ctrl? curAffected p.2 p.1)).map
      ReplacementOrPrevention.replacementId).Nodup := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨n, idx⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodupRest⟩
    simp only [List.filterMap_cons]
    by_cases hpos : 0 < n
    · rw [absorbPreventionItem?_pos o ctrl? curAffected idx n hpos]
      simp only [List.map_cons, ReplacementOrPrevention.replacementId, List.nodup_cons]
      refine ⟨?_, ih hnodupRest⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨it, hit, hid⟩
      rcases List.mem_filterMap.mp hit with ⟨⟨m, j⟩, hmj, hsome⟩
      by_cases hmpos : 0 < m
      · rw [absorbPreventionItem?_pos o ctrl? curAffected j m hmpos] at hsome
        cases hsome
        dsimp only [ReplacementOrPrevention.replacementId] at hid
        have hkind := congrArg ReplacementId.kind hid
        have hidx : j = idx := (ReplacementEffectKind.absorbPreventDamage.inj hkind).1
        subst hidx
        exact hnotmem (List.mem_map.mpr ⟨(m, j), hmj, rfl⟩)
      · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hmpos
        subst hm0
        rw [absorbPreventionItem?_zero] at hsome
        cases hsome
    · have h0 : n = 0 := Nat.eq_zero_of_not_pos hpos
      subst h0
      rw [absorbPreventionItem?_zero]
      exact ih hnodupRest

/-- CR 702.64c / CR 615.10 / CR 616.1: All `ReplacementId`s emitted by `absorbPreventionItems` are
pairwise distinct, ensuring every positive Absorb instance (even duplicate `Absorb N, Absorb N`)
applies separately during a damage event. -/
theorem absorbPreventionItems_ids_nodup (g : Game) (o : GameObject) (curAffected : PlayerId) :
    ((g.absorbPreventionItems o curAffected).toList.map
      ReplacementOrPrevention.replacementId).Nodup := by
  unfold absorbPreventionItems
  rw [Array.toList_filterMap, Array.toList_zipIdx]
  exact list_filterMap_absorb_ids_nodup o (g.controllerOf o) curAffected _
    (list_zipIdx_nodup_snd (g.absorbValues o).toList 0)

/-! ### 7. CR 702.64a–c / CR 615.6 / CR 615.7 / CR 615.10 — Static Prevention Step Arithmetic -/

private theorem applyStaticDamagePreventionStep_redirectedToPlayer (st : DamageReplacementResult)
    (amt : Nat) (curCause : Option EventCause) :
    (applyStaticDamagePreventionStep st amt curCause).redirectedToPlayer? = st.redirectedToPlayer? := by
  unfold applyStaticDamagePreventionStep
  split <;> rfl

/-- CR 702.64a / CR 615.6 / CR 615.10: Partial static prevention (`0 < st.amount` and
`amt < st.amount`) reduces `amount` by exact `amt`, adds `amt` to `preventedAmount`, preserves
`prevented` and `preventedByPermanentAll`, and consumes zero CR 615.7 finite prevention shields. -/
theorem applyStaticDamagePreventionStep_partial (st : DamageReplacementResult) (amt : Nat)
    (curCause : Option EventCause) (hpos : 0 < st.amount) (hlt : Int.ofNat amt < st.amount) :
    let st' := applyStaticDamagePreventionStep st amt curCause
    st'.amount = st.amount - Int.ofNat amt ∧
    0 < st'.amount ∧
    st'.prevented = st.prevented ∧
    st'.preventedAmount = st.preventedAmount + amt ∧
    st'.preventedByPermanentAll = st.preventedByPermanentAll ∧
    st'.consumedPreventions = st.consumedPreventions ∧
    st'.shieldRemoved = st.shieldRemoved ∧
    st'.redirectedTo? = st.redirectedTo? ∧
    st'.putCounters = st.putCounters ∧
    st'.removeCounters = st.removeCounters ∧
    st'.cause = curCause := by
  unfold applyStaticDamagePreventionStep
  simp only [Int.ofNat_eq_natCast] at hlt ⊢
  have hmin : min st.amount.toNat amt = amt := Nat.min_eq_right (by omega)
  have hleftPos : ¬(st.amount - (amt : Int) ≤ 0) := by omega
  have hnotLeB : decide (st.amount - (amt : Int) ≤ 0) = false := decide_eq_false hleftPos
  simp [hpos, hmin, hnotLeB]
  omega

/-- CR 702.64a / CR 615.6 / CR 615.10: Full static prevention (`0 < st.amount` and
`st.amount ≤ amt`) reduces `amount` to `0`, adds `st.amount.toNat` to `preventedAmount`, sets
`prevented = true` and `preventedByPermanentAll = true`, and consumes zero CR 615.7 finite
prevention shields. -/
theorem applyStaticDamagePreventionStep_full (st : DamageReplacementResult) (amt : Nat)
    (curCause : Option EventCause) (hpos : 0 < st.amount) (hle : st.amount ≤ Int.ofNat amt) :
    let st' := applyStaticDamagePreventionStep st amt curCause
    st'.amount = 0 ∧
    st'.prevented = true ∧
    st'.preventedAmount = st.preventedAmount + st.amount.toNat ∧
    st'.preventedByPermanentAll = true ∧
    st'.consumedPreventions = st.consumedPreventions ∧
    st'.shieldRemoved = st.shieldRemoved ∧
    st'.redirectedTo? = st.redirectedTo? ∧
    st'.putCounters = st.putCounters ∧
    st'.removeCounters = st.removeCounters ∧
    st'.cause = curCause := by
  unfold applyStaticDamagePreventionStep
  simp only [Int.ofNat_eq_natCast] at hle ⊢
  have hmin : min st.amount.toNat amt = st.amount.toNat := Nat.min_eq_left (by omega)
  have hmax : max st.amount 0 = st.amount := Int.max_eq_left (by omega)
  simp [hpos, hmin, hmax]

/-- CR 702.64a / CR 615.6: Exact damage-conservation invariant of `applyStaticDamagePreventionStep`
for every `st` with `0 ≤ st.amount`: `amount` stays in `[0, st.amount]`,
`amount' + preventedAmount' = amount + preventedAmount`, and `consumedPreventions` is unchanged. -/
theorem applyStaticDamagePreventionStep_conservation (st : DamageReplacementResult) (amt : Nat)
    (curCause : Option EventCause) (hnn : 0 ≤ st.amount) :
    let st' := applyStaticDamagePreventionStep st amt curCause
    st'.amount = Int.ofNat (st.amount.toNat - min st.amount.toNat amt) ∧
    0 ≤ st'.amount ∧
    st'.amount ≤ st.amount ∧
    st'.preventedAmount = st.preventedAmount + min st.amount.toNat amt ∧
    st'.amount + Int.ofNat st'.preventedAmount = st.amount + Int.ofNat st.preventedAmount ∧
    st'.consumedPreventions = st.consumedPreventions := by
  unfold applyStaticDamagePreventionStep
  simp only [Int.ofNat_eq_natCast]
  by_cases hpos : 0 < st.amount
  · simp only [hpos, ↓reduceIte]
    exact ⟨by omega, by omega, by omega, trivial, by omega, trivial⟩
  · have hzero : st.amount = 0 := by omega
    simp [hzero]

private theorem applyStaticDamagePreventionStep_flags (st : DamageReplacementResult) (amt : Nat)
    (curCause : Option EventCause) (hnn : 0 ≤ st.amount) :
    let st' := applyStaticDamagePreventionStep st amt curCause
    st'.prevented = (st.prevented || decide (st.amount.toNat ≤ amt)) ∧
    st'.preventedByPermanentAll = (st.preventedByPermanentAll || decide (st.amount.toNat ≤ amt)) := by
  unfold applyStaticDamagePreventionStep
  simp only [Int.ofNat_eq_natCast]
  by_cases hpos : 0 < st.amount
  · simp only [hpos, ↓reduceIte]
    have hiff : (st.amount - ((min st.amount.toNat amt : Nat) : Int) ≤ 0) ↔ st.amount.toNat ≤ amt := by
      omega
    have hdec : decide (st.amount - ((min st.amount.toNat amt : Nat) : Int) ≤ 0) =
        decide (st.amount.toNat ≤ amt) := Bool.eq_iff_iff.mpr (by simp [hiff])
    simp [hdec]
  · have hzero : st.amount = 0 := by omega
    simp [hzero]

private theorem nat_sub_min_add (m a b : Nat) :
    m - min m a - min (m - min m a) b = m - min m (a + b) ∧
    min m a + min (m - min m a) b = min m (a + b) ∧
    (decide (m ≤ a) || decide (m - min m a ≤ b)) = decide (m ≤ a + b) := by
  refine ⟨by omega, by omega,
    Bool.eq_iff_iff.mpr (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)⟩

/-- CR 702.64c / CR 615.10 / CR 616.1: Exact algebraic composition and commutativity of two
static partial damage preventions (`amt1` then `amt2` yields identical `amount`, `prevented`,
`preventedAmount`, `preventedByPermanentAll`, and `consumedPreventions` as `amt2` then `amt1`,
and equals a single prevention of `amt1 + amt2` for any `st` with `0 ≤ st.amount`). -/
theorem applyStaticDamagePreventionStep_compose_sum (st : DamageReplacementResult)
    (amt1 amt2 : Nat) (c1 c2 cSum : Option EventCause) (hnn : 0 ≤ st.amount) :
    let s12 := applyStaticDamagePreventionStep
      (applyStaticDamagePreventionStep st amt1 c1) amt2 c2
    let s21 := applyStaticDamagePreventionStep
      (applyStaticDamagePreventionStep st amt2 c2) amt1 c1
    let sSum := applyStaticDamagePreventionStep st (amt1 + amt2) cSum
    s12.amount = sSum.amount ∧
    s12.prevented = sSum.prevented ∧
    s12.preventedAmount = sSum.preventedAmount ∧
    s12.preventedByPermanentAll = sSum.preventedByPermanentAll ∧
    s12.consumedPreventions = st.consumedPreventions ∧
    s12.amount = s21.amount ∧
    s12.prevented = s21.prevented ∧
    s12.preventedAmount = s21.preventedAmount ∧
    s12.preventedByPermanentAll = s21.preventedByPermanentAll := by
  have h1 := applyStaticDamagePreventionStep_conservation st amt1 c1 hnn
  have h1f := applyStaticDamagePreventionStep_flags st amt1 c1 hnn
  have h12 := applyStaticDamagePreventionStep_conservation _ amt2 c2 h1.2.1
  have h12f := applyStaticDamagePreventionStep_flags _ amt2 c2 h1.2.1
  have h2 := applyStaticDamagePreventionStep_conservation st amt2 c2 hnn
  have h2f := applyStaticDamagePreventionStep_flags st amt2 c2 hnn
  have h21 := applyStaticDamagePreventionStep_conservation _ amt1 c1 h2.2.1
  have h21f := applyStaticDamagePreventionStep_flags _ amt1 c1 h2.2.1
  have hS := applyStaticDamagePreventionStep_conservation st (amt1 + amt2) cSum hnn
  have hSf := applyStaticDamagePreventionStep_flags st (amt1 + amt2) cSum hnn
  have htoNat1 : (applyStaticDamagePreventionStep st amt1 c1).amount.toNat =
      st.amount.toNat - min st.amount.toNat amt1 := by rw [h1.1]; rfl
  have htoNat2 : (applyStaticDamagePreventionStep st amt2 c2).amount.toNat =
      st.amount.toNat - min st.amount.toNat amt2 := by rw [h2.1]; rfl
  have ⟨hrem12, hprev12, hflag12⟩ := nat_sub_min_add st.amount.toNat amt1 amt2
  have ⟨hrem21', hprev21', hflag21'⟩ := nat_sub_min_add st.amount.toNat amt2 amt1
  rw [Nat.add_comm amt2 amt1] at hrem21' hprev21' hflag21'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h12.1, hS.1, htoNat1, hrem12]
  · rw [h12f.1, h1f.1, hSf.1, htoNat1, Bool.or_assoc, hflag12]
  · rw [h12.2.2.2.1, h1.2.2.2.1, hS.2.2.2.1, htoNat1, Nat.add_assoc, hprev12]
  · rw [h12f.2, h1f.2, hSf.2, htoNat1, Bool.or_assoc, hflag12]
  · rw [h12.2.2.2.2.2, h1.2.2.2.2.2]
  · rw [h12.1, h21.1, htoNat1, htoNat2, hrem12, hrem21']
  · rw [h12f.1, h1f.1, h21f.1, h2f.1, htoNat1, htoNat2, Bool.or_assoc, Bool.or_assoc, hflag12, hflag21']
  · rw [h12.2.2.2.1, h1.2.2.2.1, h21.2.2.2.1, h2.2.2.2.1, htoNat1, htoNat2, Nat.add_assoc, Nat.add_assoc, hprev12, hprev21']
  · rw [h12f.2, h1f.2, h21f.2, h2f.2, htoNat1, htoNat2, Bool.or_assoc, Bool.or_assoc, hflag12, hflag21']

/-- CR 702.64c / CR 615.10: Folding `applyStaticDamagePreventionStep` over an arbitrary list of
Absorb values `ns` reduces `amount` by `min st.amount.toNat ns.sum` and adds
`min st.amount.toNat ns.sum` to `preventedAmount`, while leaving `consumedPreventions` unchanged. -/
theorem applyStaticDamagePreventionStep_foldl_sum (ns : List Nat) (st : DamageReplacementResult)
    (mkCause : Nat → Option EventCause) (hnn : 0 ≤ st.amount) :
    let res := ns.foldl (fun acc a => applyStaticDamagePreventionStep acc a (mkCause a)) st
    res.amount = Int.ofNat (st.amount.toNat - min st.amount.toNat ns.sum) ∧
    res.preventedAmount = st.preventedAmount + min st.amount.toNat ns.sum ∧
    res.consumedPreventions = st.consumedPreventions := by
  induction ns generalizing st with
  | nil =>
    dsimp only [List.foldl_nil, List.sum_nil]
    simp only [Int.ofNat_eq_natCast]
    exact ⟨by omega, by omega, trivial⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons, List.sum_cons]
    have hstep := applyStaticDamagePreventionStep_conservation st a (mkCause a) hnn
    rcases hstep with ⟨hamt1, hnn1, _, hprev1, _, hcons1⟩
    rcases ih (applyStaticDamagePreventionStep st a (mkCause a)) hnn1 with ⟨hamt2, hprev2, hcons2⟩
    have htoNat1 : (applyStaticDamagePreventionStep st a (mkCause a)).amount.toNat =
        st.amount.toNat - min st.amount.toNat a := by rw [hamt1]; rfl
    refine ⟨?_, ?_, by rw [hcons2, hcons1]⟩
    · rw [hamt2, htoNat1]; congr 1; omega
    · rw [hprev2, hprev1, htoNat1]; omega

/-- CR 702.64a / CR 616.1: Clean non-commutativity inequality between Absorb `a` and a damage
multiplier `× factor` whenever `0 < a < n * factor` and `1 < factor`: applying Absorb first yields
strictly less damage than multiplying first. -/
theorem absorb_multiplier_order_strict_lt (n a factor : Nat) (ha : 0 < a)
    (hf : 1 < factor) (hsurv : a < n * factor) :
    (n - min n a) * factor < n * factor - min (n * factor) a := by
  have h2 : min (n * factor) a = a := Nat.min_eq_right (Nat.le_of_lt hsurv)
  rw [h2]
  by_cases hle : n ≤ a
  · have h1 : n - min n a = 0 := by omega
    rw [h1, Nat.zero_mul]
    omega
  · have h1 : min n a = a := Nat.min_eq_right (by omega)
    rw [h1, Nat.mul_sub_right_distrib]
    have hmul : a < a * factor := by
      calc a = a * 1 := (Nat.mul_one a).symm
        _ < a * factor := Nat.mul_lt_mul_of_pos_left hf ha
    have hle2 : a * factor ≤ n * factor := Nat.mul_le_mul_right factor (by omega)
    omega

/-- CR 702.64a / CR 615.6 / CR 616.1: Mathematical non-commutativity between Absorb `a` and an
additive damage modifier `+ bonus` (`0 < bonus`) when `n < a`: applying Absorb first reduces
`n` to `0` (so adding `bonus` afterward leaves `bonus`), whereas adding `bonus` first lets Absorb
absorb up to `a` from `n + bonus`, yielding strictly less damage `n + bonus - min (n + bonus) a < bonus`. -/
theorem absorb_additive_order_strict_lt (n a bonus : Nat) (hlt : n < a)
    (hb : 0 < bonus) :
    (n + bonus) - min (n + bonus) a < (n - min n a) + bonus := by
  have h1 : n - min n a = 0 := by omega
  rw [h1, Nat.zero_add]
  omega

/-! ### 8. CR 615.12 / CR 616.1 / CR 702.64a–c — End-to-End `Game.replaceDamage` Contracts -/

/-- CR 615.12: An active global `.gameRule (.damageCantBePrevented false) d` effect with
`g.durationActive d = true` makes `Game.damageCantBePrevented` return `true` for both combat and
noncombat damage. -/
theorem damageCantBePrevented_of_active_global (g : Game) (eid : EffectId) (d : EffectDuration)
    (isCombat : Bool) (src? : Option GameObject) (srcEvent? : Option EventObject)
    (hmem : (eid, .gameRule (.damageCantBePrevented false) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.damageCantBePrevented isCombat src? srcEvent? = true := by
  unfold damageCantBePrevented
  apply Bool.or_eq_true_iff.mpr
  left
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨(eid, .gameRule (.damageCantBePrevented false) d), Array.mem_toList_iff.mpr hmem, by
    simp [hdur]⟩

/-- CR 615.12: An active combat-only `.gameRule (.damageCantBePrevented true) d` effect makes
`damageCantBePrevented` return `true` for combat damage (`isCombat = true`), while leaving
noncombat damage preventable (`isCombat = false`) when no other rule prevents prevention. -/
theorem damageCantBePrevented_active_combatOnly (g : Game) (eid : EffectId) (d : EffectDuration)
    (src? : Option GameObject) (srcEvent? : Option EventObject)
    (hact : g.activeEffects = #[(eid, .gameRule (.damageCantBePrevented true) d)])
    (hdur : g.durationActive d = true)
    (hnoBf : ∀ s ∈ g.battlefieldAndEmblems, g.staticAbilities s = #[]) :
    g.damageCantBePrevented true src? srcEvent? = true ∧
    g.damageCantBePrevented false src? srcEvent? = false := by
  constructor
  · unfold damageCantBePrevented
    rw [hact]
    simp [hdur]
  · unfold damageCantBePrevented
    rw [hact]
    apply Bool.or_eq_false_iff.mpr
    constructor
    · simp
    · rw [← Array.any_toList]
      apply Bool.eq_false_iff.mpr
      intro h
      rcases List.any_eq_true.mp h with ⟨s, hs, hab⟩
      rw [hnoBf s (Array.mem_toList_iff.mp hs)] at hab
      simp at hab

/-- CR 120.8 / CR 702.64a: Non-positive damage (`n ≤ 0`) short-circuits `Game.replaceDamage`
immediately with zero prevention and `choice? = none`. -/
theorem replaceDamage_nonpositive (g : Game) (n : Int) (hn : n ≤ 0)
    (src? : Option GameObject) (srcEvent? : Option EventObject)
    (recipientPerm? : Option GameObject) (recipientPlayer? : Option PlayerId)
    (combat unpreventable : Bool) (applied : Array ReplacementId) (cause : Option EventCause) :
    g.replaceDamage n src? srcEvent? recipientPerm? recipientPlayer? combat unpreventable applied cause =
      { amount := n, applied := applied, cause := cause } := by
  unfold replaceDamage
  simp [hn]

/-- Isolation lemma for Phase 1 (`collectDirectDamagePreventions`): on a permanent recipient `o`
with no protection, no `staticAbilities`, no shield counter, and `alreadyRemovedShield = false`,
Phase 1 returns strictly `g.absorbPreventionItems o curAffected`. -/
theorem collectDirectDamagePreventions_absorb_only (g : Game)
    (effSrc? : Option GameObject) (srcView? : Option ObjectView) (o : GameObject)
    (curAffected : PlayerId) (combat : Bool) (st : DamageReplacementResult)
    (curApplied : Array ReplacementId)
    (hnoProt : match effSrc? with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hnoStat : g.staticAbilities o = #[])
    (hnoShield : o.status.shield = 0) :
    g.collectDirectDamagePreventions effSrc? srcView? (some o) none curAffected combat false
        st curApplied =
      g.absorbPreventionItems o curAffected := by
  unfold collectDirectDamagePreventions
  cases effSrc? with
  | none =>
    simp [hnoProt, hnoStat, hnoShield]
  | some src =>
    simp [hnoProt, hnoStat, hnoShield]

/-- Isolation lemma for Phase 1 (`collectDirectDamagePreventions`): on a permanent recipient `o`
with no `Absorb` keywords (`g.absorbValues o = #[]`), no protection, no shield counter, and the
explicit CR 702.64a static ability `absorbStaticAbility a`
(`"If a source would deal damage to this creature, prevent a of that damage."`), Phase 1 emits
the single `.preventStaticDamageToPermanent o.id a` item when `0 < a` (or `#[]` when `a = 0`). -/
theorem collectDirectDamagePreventions_explicit_static_only (g : Game)
    (effSrc? : Option GameObject) (srcView? : Option ObjectView) (o : GameObject)
    (curAffected : PlayerId) (combat : Bool) (st : DamageReplacementResult)
    (curApplied : Array ReplacementId) (a : Nat)
    (hnoProt : match effSrc? with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hstat : g.staticAbilities o = #[KeywordAbility.absorbStaticAbility a])
    (hnoAbsorb : g.absorbValues o = #[])
    (hnoShield : o.status.shield = 0) :
    g.collectDirectDamagePreventions effSrc? srcView? (some o) none curAffected combat false
        st curApplied =
      if 0 < a then
        #[.prevention {
          id := { kind := .preventStaticDamageAmount 0 a, object := some o.id }
          source := some o.id
          controller := g.controllerOf o
          affectedPlayer := curAffected
          kind := .preventStaticDamageToPermanent o.id a
        }]
      else #[] := by
  have habsEmpty : g.absorbPreventionItems o curAffected = #[] :=
    absorbPreventionItems_empty g o curAffected hnoAbsorb
  have hposIff : (0 < Int.ofNat a) ↔ (0 < a) := by
    simp only [Int.ofNat_eq_natCast]; omega
  have htoNat : (Int.ofNat a).toNat = a := rfl
  have hev : ∀ env, EvalExpr.evalValue g env (.const (Int.ofNat a)) = Int.ofNat a := fun _ => rfl
  have hflat : (StaticReplacementSpec.preventDamage .self (some (.const (Int.ofNat a)))).flatten =
      #[.preventDamage .self (some (.const (Int.ofNat a)))] := by
    unfold StaticReplacementSpec.flatten; rfl
  unfold collectDirectDamagePreventions
  cases effSrc? <;> (
    simp only [hnoProt, hstat, habsEmpty, hnoShield, KeywordAbility.absorbStaticAbility,
      Bool.false_eq_true, ↓reduceIte, Array.append_empty, Nat.lt_irrefl]
    rw [← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil, pure, bind, Option.all_none, hflat]
    rw [← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil, pure, bind,
      Option.all_none, Bool.and_true, Bool.not_false, hev, htoNat, hposIff, Id.run]
    by_cases ha : 0 < a <;> simp [ha])

private theorem array_forIn_const_id {α β : Type} (xs : Array α) (init : β)
    (f : α → β → Id (ForInStep β))
    (hconst : ∀ x ∈ xs, ∀ b, f x b = pure (ForInStep.yield b)) :
    ForIn.forIn (m := Id) xs init f = pure init := by
  rw [← Array.forIn_toList]
  have hgo : ∀ (ls : List α) (acc : β),
      (∀ x ∈ ls, ∀ b, f x b = pure (ForInStep.yield b)) →
      ForIn.forIn (m := Id) ls acc f = pure acc := by
    intro ls acc hls
    induction ls generalizing acc with
    | nil => simp [ForIn.forIn, Pure.pure]
    | cons x rest ih =>
      rw [List.forIn_cons]
      have hx : f x acc = pure (ForInStep.yield acc) := hls x List.mem_cons_self acc
      rw [hx]
      exact ih acc (fun y hy b => hls y (List.mem_cons_of_mem _ hy) b)
  exact hgo xs.toList init (fun x hx b => hconst x (Array.mem_toList_iff.mp hx) b)

/-- Isolation lemma for Phase 1 (`collectDirectDamagePreventions`): when damage is dealt to a
player (`curPerm? = none`, `curPlayer? = some pid`) with no player protection, Phase 1 is `#[]`
regardless of any permanent's Absorb keywords (CR 702.64a–b). -/
theorem collectDirectDamagePreventions_player_no_absorb (g : Game)
    (effSrc? : Option GameObject) (srcView? : Option ObjectView) (pid : PlayerId)
    (curAffected : PlayerId) (combat alreadyRemovedShield : Bool)
    (st : DamageReplacementResult) (curApplied : Array ReplacementId)
    (hnoProtAll : g.protectionFromEverything pid = false)
    (hnoEmProt : ∀ em ∈ g.battlefieldAndEmblems,
      g.permanentGrantsPlayerProtectionFrom em pid effSrc? = false) :
    g.collectDirectDamagePreventions effSrc? srcView? none (some pid) curAffected combat
        alreadyRemovedShield st curApplied = #[] := by
  unfold collectDirectDamagePreventions
  simp only [hnoProtAll, Bool.false_eq_true, ↓reduceIte]
  exact array_forIn_const_id g.battlefieldAndEmblems #[] _ (fun em hem items => by
    simp [hnoEmProt em hem])

/-- Isolation lemma for Phase 2 (`collectBattlefieldDamageReplacements`): when every permanent in
`bf` has empty `staticAbilities`, Phase 2 emits `#[]`. -/
theorem collectBattlefieldDamageReplacements_empty_of_no_statics (g : Game)
    (effSrc? : Option GameObject) (srcView? : Option ObjectView)
    (curPerm? : Option GameObject) (curPlayer? : Option PlayerId)
    (curAffected : PlayerId) (combat unpreventable : Bool) (bf : Array GameObject)
    (st : DamageReplacementResult)
    (hnoStat : ∀ b ∈ bf, g.staticAbilities b = #[]) :
    g.collectBattlefieldDamageReplacements effSrc? srcView? curPerm? curPlayer?
        curAffected combat unpreventable bf st = #[] := by
  unfold collectBattlefieldDamageReplacements
  dsimp only
  split
  · exact array_forIn_const_id bf #[] _ (fun bObj hb items => by
      simp [hnoStat bObj hb])
  · rfl

/-- Isolation lemma for Phase 2 (`collectBattlefieldDamageReplacements`): when every permanent in
`bf` has either empty `staticAbilities` or only explicit CR 702.64a static Absorb
(`KeywordAbility.absorbStaticAbility a`, i.e., `.preventDamage .self`), Phase 2 emits `#[]`
(because `.preventDamage .self` statics are collected exclusively in Phase 1). -/
theorem collectBattlefieldDamageReplacements_empty_of_no_statics_or_absorb (g : Game)
    (effSrc? : Option GameObject) (srcView? : Option ObjectView)
    (curPerm? : Option GameObject) (curPlayer? : Option PlayerId)
    (curAffected : PlayerId) (combat unpreventable : Bool) (bf : Array GameObject)
    (st : DamageReplacementResult)
    (hstat : ∀ b ∈ bf, g.staticAbilities b = #[] ∨
      ∃ a, g.staticAbilities b = #[KeywordAbility.absorbStaticAbility a]) :
    g.collectBattlefieldDamageReplacements effSrc? srcView? curPerm? curPlayer?
        curAffected combat unpreventable bf st = #[] := by
  unfold collectBattlefieldDamageReplacements
  dsimp only
  split
  · exact array_forIn_const_id bf #[] _ (fun bObj hb items => by
      rcases hstat bObj hb with hempty | ⟨a, habs⟩
      · simp [hempty]
      · have hflat : (StaticReplacementSpec.preventDamage .self (some (.const (Int.ofNat a)))).flatten =
            #[.preventDamage .self (some (.const (Int.ofNat a)))] := by
          unfold StaticReplacementSpec.flatten; rfl
        simp only [habs, KeywordAbility.absorbStaticAbility]
        rw [← Array.forIn_toList]
        simp only [List.forIn_cons, List.forIn_nil, pure, bind, Option.all_none, ↓reduceIte, hflat]
        rw [← Array.forIn_toList]
        simp only [List.forIn_cons, List.forIn_nil, pure, bind])
  · rfl

/-- Isolation lemma for Phase 3 (`collectActiveEffectDamageReplacements`): when `g.activeEffects`
is empty, Phase 3 returns `existing` unchanged. -/
theorem collectActiveEffectDamageReplacements_empty (g : Game)
    (effSrc? : Option GameObject) (srcView? : Option ObjectView)
    (curPerm? : Option GameObject) (curPlayer? : Option PlayerId)
    (curAffected : PlayerId) (combat unpreventable alreadyRemovedShield : Bool)
    (st : DamageReplacementResult) (curApplied : Array ReplacementId)
    (existing : Array ReplacementOrPrevention)
    (hact : g.activeEffects = #[]) :
    g.collectActiveEffectDamageReplacements effSrc? srcView? curPerm? curPlayer?
        curAffected combat unpreventable alreadyRemovedShield st curApplied existing =
      existing := by
  unfold collectActiveEffectDamageReplacements
  rw [hact]
  rfl

/-- Isolation lemma for Phase 3 (`collectActiveEffectDamageReplacements`): when `g.activeEffects`
contains a single active global damage multiplier `.replacement { spec with kind := .multiplyDamage none factor } dur`,
Phase 3 appends that exact multiplier onto `existing`. -/
theorem collectActiveEffectDamageReplacements_singleton_multiplier (g : Game)
    (effSrc? : Option GameObject) (srcView? : Option ObjectView)
    (curPerm? : Option GameObject) (curPlayer? : Option PlayerId)
    (curAffected : PlayerId) (combat unpreventable alreadyRemovedShield : Bool)
    (st : DamageReplacementResult) (curApplied : Array ReplacementId)
    (existing : Array ReplacementOrPrevention)
    (eid : EffectId) (spec : ReplacementSpec) (factor : Nat) (dur : EffectDuration)
    (hact : g.activeEffects = #[(eid, .replacement { spec with kind := .multiplyDamage none factor } dur)])
    (hdur : g.durationActive dur = true) :
    g.collectActiveEffectDamageReplacements effSrc? srcView? curPerm? curPlayer?
        curAffected combat unpreventable alreadyRemovedShield st curApplied existing =
      existing.push (.replacement { spec with kind := .multiplyDamage none factor, affectedPlayer := curAffected }) := by
  unfold collectActiveEffectDamageReplacements
  rw [hact]
  simp [hdur]

/-! #### Private `selectNextReplacementStep` & `runReplacementLoopGo` Evaluators -/

private theorem selectNextReplacementStep_empty (g : Game) (applied order : Array ReplacementId) :
    g.selectNextReplacementStep #[] applied order = .none := rfl

private theorem array_getElem_zero_of_eq {α : Type} {xs : Array α} (h : 0 < xs.size)
    {y : α} {ys : Array α} (heq : xs = #[y] ++ ys) :
    xs[0]'h = y := by
  subst heq; simp

private theorem selectNextReplacementStep_eq_of_pool (g : Game)
    (cs : Array ReplacementCandidate) (applied order : Array ReplacementId)
    (hne : 0 < (cs.filter (fun c => !applied.contains c.id)).size)
    (targetPool : Array ReplacementCandidate)
    (hpool :
      let unapplied := cs.filter (fun (c : ReplacementCandidate) => !applied.contains c.id)
      let minRank := unapplied.foldl (fun m (c : ReplacementCandidate) => min m c.tier.rank) 100
      let inTier := unapplied.filter (fun (c : ReplacementCandidate) => c.tier.rank == minRank)
      let eff (c : ReplacementCandidate) : PlayerId :=
        if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer
      let chooser? := g.apnapPlayers.find? (fun p => inTier.any (fun c => eff c == p))
      (match chooser? with
       | some p => inTier.filter (fun c => eff c == p)
       | none => inTier) = targetPool) :
    ∃ chooser,
      (let unapplied := cs.filter (fun (c : ReplacementCandidate) => !applied.contains c.id)
       let minRank := unapplied.foldl (fun m (c : ReplacementCandidate) => min m c.tier.rank) 100
       let inTier := unapplied.filter (fun (c : ReplacementCandidate) => c.tier.rank == minRank)
       let eff (c : ReplacementCandidate) : PlayerId :=
         if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer
       let chooser? := g.apnapPlayers.find? (fun p => inTier.any (fun c => eff c == p))
       chooser = chooser?.getD (eff (inTier[0]'(replacement_inTier_nonempty unapplied hne)))) ∧
      g.selectNextReplacementStep cs applied order = selectReplacementFromPool targetPool chooser order := by
  refine ⟨_, rfl, ?_⟩
  unfold selectNextReplacementStep
  simp only [hne, ↓reduceDIte]
  exact congrArg (fun p => selectReplacementFromPool p _ order) hpool

private theorem selectNextReplacementStep_singleton (g : Game) (c : ReplacementCandidate)
    (applied order : Array ReplacementId)
    (hnotApp : applied.contains c.id = false)
    (hnotOpen : (c.id.kind == .asEntersChooseCreatureTypePrompt ||
      c.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c.id.kind == .asEntersChooseCardNamePrompt ||
      c.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c.id.kind == .asEntersPayLifePrompt) = false) :
    ∃ rem, g.selectNextReplacementStep #[c] applied order = .chosen c rem := by
  have hfilt : (#[c] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id) = #[c] := by
    apply Array.ext'; simp [hnotApp]
  have hne : 0 < ((#[c] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id)).size := by
    rw [hfilt]; simp
  have hmin : (#[c] : Array ReplacementCandidate).foldl (fun m x => min m x.tier.rank) 100 = c.tier.rank := by
    change min 100 c.tier.rank = c.tier.rank
    exact Nat.min_eq_right (Nat.le_trans c.tier.rank_le_five (by decide))
  have hinTier : (#[c] : Array ReplacementCandidate).filter (fun x => x.tier.rank ==
      (#[c] : Array ReplacementCandidate).foldl (fun m x => min m x.tier.rank) 100) = #[c] := by
    rw [hmin]; apply Array.ext'; simp
  have hpool :
      (let unapplied := (#[c] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id)
       let minRank := unapplied.foldl (fun m x => min m x.tier.rank) 100
       let inTier := unapplied.filter (fun x => x.tier.rank == minRank)
       let eff (x : ReplacementCandidate) : PlayerId :=
         if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer
       let chooser? := g.apnapPlayers.find? (fun p => inTier.any (fun x => eff x == p))
       match chooser? with
       | some p => inTier.filter (fun x => eff x == p)
       | none => inTier) = #[c] := by
    dsimp only
    rw [hfilt, hinTier]
    cases hfind : g.apnapPlayers.find? (fun p =>
        (#[c] : Array ReplacementCandidate).any
          (fun x => (if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer) == p)) with
    | none => rfl
    | some p =>
      have hp := Array.find?_some hfind
      have hpred : ((if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer) == p) = true := by
        simpa using hp
      apply Array.ext'; simp [hpred]
  rcases selectNextReplacementStep_eq_of_pool g #[c] applied order hne #[c] hpool with ⟨chooser, _, hstep⟩
  rw [hstep]
  unfold selectReplacementFromPool
  dsimp only
  cases hord : order.findSome? (fun prefId =>
      (#[c] : Array ReplacementCandidate).find? (fun x =>
        x.id == prefId || (prefId.counterKind.isNone && x.id.counterKind.isSome && { x.id with counterKind := none } == prefId))) with
  | some c0 =>
    rcases Array.findSome?_eq_some_iff.mp hord with ⟨_, _, _, _, hfc, _⟩
    have hc0 : c0 = c := by
      have hmem := Array.mem_of_find?_eq_some hfc
      simpa using hmem
    subst hc0
    exact ⟨_, rfl⟩
  | none =>
    have ⟨⟨⟨⟨h1, h1p⟩, h2⟩, h3⟩, h4⟩ : ((((c.id.kind == .asEntersChooseCreatureTypePrompt) = false ∧
        (c.id.kind == .asEntersChoosePlaneswalkerTypePrompt) = false) ∧
        (c.id.kind == .asEntersChooseCardNamePrompt) = false) ∧
        (c.id.kind == .asEntersChooseAnyCardNamePrompt) = false) ∧
        (c.id.kind == .asEntersPayLifePrompt) = false := by
      simpa [Bool.or_eq_false_iff] using hnotOpen
    simp [h1, h1p, h2, h3, h4]

private theorem selectNextReplacementStep_pair_commuting (g : Game)
    (c1 c2 : ReplacementCandidate) (applied : Array ReplacementId)
    (hnot1 : applied.contains c1.id = false) (hnot2 : applied.contains c2.id = false)
    (htier1 : c1.tier = .other) (htier2 : c2.tier = .other)
    (haff : c1.affectedPlayer = c2.affectedPlayer)
    (hcomm : replacementPairCommutes c1.spec c2.spec = true)
    (hnotOpen1 : (c1.id.kind == .asEntersChooseCreatureTypePrompt ||
      c1.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c1.id.kind == .asEntersChooseCardNamePrompt ||
      c1.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c1.id.kind == .asEntersPayLifePrompt) = false)
    (hnotOpen2 : (c2.id.kind == .asEntersChooseCreatureTypePrompt ||
      c2.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c2.id.kind == .asEntersChooseCardNamePrompt ||
      c2.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c2.id.kind == .asEntersPayLifePrompt) = false) :
    g.selectNextReplacementStep #[c1, c2] applied #[] = .chosen c1 #[] := by
  have hfilt : (#[c1, c2] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id) =
      #[c1, c2] := by
    apply Array.ext'; simp [hnot1, hnot2]
  have hne : 0 < ((#[c1, c2] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id)).size := by
    rw [hfilt]; simp
  have hmin : (#[c1, c2] : Array ReplacementCandidate).foldl (fun m x => min m x.tier.rank) 100 = 5 := by
    change min (min 100 c1.tier.rank) c2.tier.rank = 5
    rw [htier1, htier2]; rfl
  have hinTier : (#[c1, c2] : Array ReplacementCandidate).filter (fun x => x.tier.rank ==
      (#[c1, c2] : Array ReplacementCandidate).foldl (fun m x => min m x.tier.rank) 100) = #[c1, c2] := by
    rw [hmin]; apply Array.ext'; simp [htier1, htier2, ReplacementTier.rank]
  have hpool :
      (let unapplied := (#[c1, c2] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id)
       let minRank := unapplied.foldl (fun m x => min m x.tier.rank) 100
       let inTier := unapplied.filter (fun x => x.tier.rank == minRank)
       let eff (x : ReplacementCandidate) : PlayerId :=
         if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer
       let chooser? := g.apnapPlayers.find? (fun p => inTier.any (fun x => eff x == p))
       match chooser? with
       | some p => inTier.filter (fun x => eff x == p)
       | none => inTier) = #[c1, c2] := by
    dsimp only
    rw [hfilt, hinTier]
    cases hfind : g.apnapPlayers.find? (fun p =>
        (#[c1, c2] : Array ReplacementCandidate).any
          (fun x => (if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer) == p)) with
    | none => rfl
    | some p =>
      have hp := Array.find?_some hfind
      have hp' : ((if g.stillInGame c1.affectedPlayer then c1.affectedPlayer else g.nextLiving c1.affectedPlayer) == p) = true ∨
          ((if g.stillInGame c2.affectedPlayer then c2.affectedPlayer else g.nextLiving c2.affectedPlayer) == p) = true := by
        simpa using hp
      have hpred : ((if g.stillInGame c1.affectedPlayer then c1.affectedPlayer else g.nextLiving c1.affectedPlayer) == p) = true := by
        rcases hp' with h1 | h2
        · exact h1
        · rw [haff]; exact h2
      have hpred2 : ((if g.stillInGame c2.affectedPlayer then c2.affectedPlayer else g.nextLiving c2.affectedPlayer) == p) = true := by
        rw [← haff]; exact hpred
      apply Array.ext'; simp [hpred, hpred2]
  rcases selectNextReplacementStep_eq_of_pool g #[c1, c2] applied #[] hne #[c1, c2] hpool with ⟨chooser, _, hstep⟩
  rw [hstep]
  unfold selectReplacementFromPool
  have ⟨⟨⟨⟨h1a, h1ap⟩, h1b⟩, h1c⟩, h1d⟩ : ((((c1.id.kind == .asEntersChooseCreatureTypePrompt) = false ∧
      (c1.id.kind == .asEntersChoosePlaneswalkerTypePrompt) = false) ∧
      (c1.id.kind == .asEntersChooseCardNamePrompt) = false) ∧
      (c1.id.kind == .asEntersChooseAnyCardNamePrompt) = false) ∧
      (c1.id.kind == .asEntersPayLifePrompt) = false := by
    simpa [Bool.or_eq_false_iff] using hnotOpen1
  have ⟨⟨⟨⟨h2a, h2ap⟩, h2b⟩, h2c⟩, h2d⟩ : ((((c2.id.kind == .asEntersChooseCreatureTypePrompt) = false ∧
      (c2.id.kind == .asEntersChoosePlaneswalkerTypePrompt) = false) ∧
      (c2.id.kind == .asEntersChooseCardNamePrompt) = false) ∧
      (c2.id.kind == .asEntersChooseAnyCardNamePrompt) = false) ∧
      (c2.id.kind == .asEntersPayLifePrompt) = false := by
    simpa [Bool.or_eq_false_iff] using hnotOpen2
  simp [h1a, h1ap, h1b, h1c, h1d, h2a, h2ap, h2b, h2c, h2d, hcomm]

private theorem selectNextReplacementStep_pair_noncommuting_prompts (g : Game)
    (c1 c2 : ReplacementCandidate) (applied : Array ReplacementId)
    (hnot1 : applied.contains c1.id = false) (hnot2 : applied.contains c2.id = false)
    (htier1 : c1.tier = .other) (htier2 : c2.tier = .other)
    (haff : c1.affectedPlayer = c2.affectedPlayer)
    (hlive : g.stillInGame c1.affectedPlayer = true)
    (hneq12 : (c1.id == c2.id) = false) (hneq21 : (c2.id == c1.id) = false)
    (hnoncomm12 : replacementPairCommutes c1.spec c2.spec = false)
    (hnoncomm21 : replacementPairCommutes c2.spec c1.spec = false)
    (hnotOpen1 : (c1.id.kind == .asEntersChooseCreatureTypePrompt ||
      c1.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c1.id.kind == .asEntersChooseCardNamePrompt ||
      c1.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c1.id.kind == .asEntersPayLifePrompt) = false)
    (hnotOpen2 : (c2.id.kind == .asEntersChooseCreatureTypePrompt ||
      c2.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c2.id.kind == .asEntersChooseCardNamePrompt ||
      c2.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c2.id.kind == .asEntersPayLifePrompt) = false) :
    g.selectNextReplacementStep #[c1, c2] applied #[] =
      .needChoice c1.affectedPlayer #[c1.id, c2.id] #[] := by
  have hfilt : (#[c1, c2] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id) =
      #[c1, c2] := by
    apply Array.ext'; simp [hnot1, hnot2]
  have hne : 0 < ((#[c1, c2] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id)).size := by
    rw [hfilt]; simp
  have hmin : (#[c1, c2] : Array ReplacementCandidate).foldl (fun m x => min m x.tier.rank) 100 = 5 := by
    change min (min 100 c1.tier.rank) c2.tier.rank = 5
    rw [htier1, htier2]; rfl
  have hinTier : (#[c1, c2] : Array ReplacementCandidate).filter (fun x => x.tier.rank ==
      (#[c1, c2] : Array ReplacementCandidate).foldl (fun m x => min m x.tier.rank) 100) = #[c1, c2] := by
    rw [hmin]; apply Array.ext'; simp [htier1, htier2, ReplacementTier.rank]
  have hpool :
      (let unapplied := (#[c1, c2] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id)
       let minRank := unapplied.foldl (fun m x => min m x.tier.rank) 100
       let inTier := unapplied.filter (fun x => x.tier.rank == minRank)
       let eff (x : ReplacementCandidate) : PlayerId :=
         if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer
       let chooser? := g.apnapPlayers.find? (fun p => inTier.any (fun x => eff x == p))
       match chooser? with
       | some p => inTier.filter (fun x => eff x == p)
       | none => inTier) = #[c1, c2] := by
    dsimp only
    rw [hfilt, hinTier]
    cases hfind : g.apnapPlayers.find? (fun p =>
        (#[c1, c2] : Array ReplacementCandidate).any
          (fun x => (if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer) == p)) with
    | none => rfl
    | some p =>
      have hp := Array.find?_some hfind
      have hp' : ((if g.stillInGame c1.affectedPlayer then c1.affectedPlayer else g.nextLiving c1.affectedPlayer) == p) = true ∨
          ((if g.stillInGame c2.affectedPlayer then c2.affectedPlayer else g.nextLiving c2.affectedPlayer) == p) = true := by
        simpa using hp
      have hpred : ((if g.stillInGame c1.affectedPlayer then c1.affectedPlayer else g.nextLiving c1.affectedPlayer) == p) = true := by
        rcases hp' with h1 | h2
        · exact h1
        · rw [haff]; exact h2
      have hpred2 : ((if g.stillInGame c2.affectedPlayer then c2.affectedPlayer else g.nextLiving c2.affectedPlayer) == p) = true := by
        rw [← haff]; exact hpred
      apply Array.ext'; simp [hpred, hpred2]
  rcases selectNextReplacementStep_eq_of_pool g #[c1, c2] applied #[] hne #[c1, c2] hpool with ⟨chooser, hch, hstep⟩
  have hinTierFull :
      let unapplied := (#[c1, c2] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id)
      let minRank := unapplied.foldl (fun m x => min m x.tier.rank) 100
      unapplied.filter (fun x => x.tier.rank == minRank) = #[c1] ++ #[c2] := by
    dsimp only
    rw [hfilt, hinTier]
    rfl
  have hchooser : chooser = c1.affectedPlayer := by
    dsimp only at hch
    have h0 := array_getElem_zero_of_eq (replacement_inTier_nonempty _ hne) hinTierFull
    rw [h0] at hch
    rw [hfilt, hinTier] at hch
    rw [hch]
    cases hfind : g.apnapPlayers.find? (fun p =>
        (#[c1, c2] : Array ReplacementCandidate).any
          (fun x => (if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer) == p)) with
    | none => simp [hlive]
    | some p =>
      have hp := Array.find?_some hfind
      have hp' : ((if g.stillInGame c1.affectedPlayer then c1.affectedPlayer else g.nextLiving c1.affectedPlayer) == p) = true ∨
          ((if g.stillInGame c2.affectedPlayer then c2.affectedPlayer else g.nextLiving c2.affectedPlayer) == p) = true := by
        simpa using hp
      have hpred : (c1.affectedPlayer == p) = true := by
        rcases hp' with h1 | h2
        · simpa [hlive] using h1
        · rw [← haff, hlive] at h2; simpa using h2
      have heq : c1.affectedPlayer = p := beq_iff_eq.mp hpred
      simpa using heq.symm
  rw [hstep, hchooser]
  unfold selectReplacementFromPool
  have ⟨⟨⟨⟨h1a, h1ap⟩, h1b⟩, h1c⟩, h1d⟩ : ((((c1.id.kind == .asEntersChooseCreatureTypePrompt) = false ∧
      (c1.id.kind == .asEntersChoosePlaneswalkerTypePrompt) = false) ∧
      (c1.id.kind == .asEntersChooseCardNamePrompt) = false) ∧
      (c1.id.kind == .asEntersChooseAnyCardNamePrompt) = false) ∧
      (c1.id.kind == .asEntersPayLifePrompt) = false := by
    simpa [Bool.or_eq_false_iff] using hnotOpen1
  have ⟨⟨⟨⟨h2a, h2ap⟩, h2b⟩, h2c⟩, h2d⟩ : ((((c2.id.kind == .asEntersChooseCreatureTypePrompt) = false ∧
      (c2.id.kind == .asEntersChoosePlaneswalkerTypePrompt) = false) ∧
      (c2.id.kind == .asEntersChooseCardNamePrompt) = false) ∧
      (c2.id.kind == .asEntersChooseAnyCardNamePrompt) = false) ∧
      (c2.id.kind == .asEntersPayLifePrompt) = false := by
    simpa [Bool.or_eq_false_iff] using hnotOpen2
  have hpac : poolAllCommute #[c1, c2] = false := by
    rw [poolAllCommute_pair, hnoncomm12]
  simp [h1a, h1ap, h1b, h1c, h1d, h2a, h2ap, h2b, h2c, h2d, hneq12, hneq21, hnoncomm12, hnoncomm21, hpac]

private theorem selectNextReplacementStep_ordered_first (g : Game)
    (cs : Array ReplacementCandidate) (c : ReplacementCandidate)
    (applied : Array ReplacementId) (restOrder : Array ReplacementId)
    (hne : 0 < cs.size)
    (hallNotApp : ∀ x ∈ cs, applied.contains x.id = false)
    (hallTier : ∀ x ∈ cs, x.tier = .other)
    (hallAff : ∀ x ∈ cs, x.affectedPlayer = c.affectedPlayer)
    (hallCkNone : ∀ x ∈ cs, x.id.counterKind = none)
    (hfindC : cs.find? (fun x => x.id == c.id) = some c) :
    g.selectNextReplacementStep cs applied (#[c.id] ++ restOrder) = .chosen c restOrder := by
  have hfilt : cs.filter (fun x => !applied.contains x.id) = cs := by
    apply Array.ext'
    rw [Array.toList_filter, List.filter_eq_self]
    intro x hx
    simp [hallNotApp x (Array.mem_toList_iff.mp hx)]
  have hne' : 0 < (cs.filter (fun x => !applied.contains x.id)).size := by
    rw [hfilt]; exact hne
  have hmin : cs.foldl (fun m x => min m x.tier.rank) 100 = 5 := by
    have hgo : ∀ (xs : List ReplacementCandidate) (m : Nat),
        (∀ x ∈ xs, x.tier = .other) → xs ≠ [] → 5 ≤ m →
        xs.foldl (fun acc x => min acc x.tier.rank) m = 5 := by
      intro xs m hxs hneL hm
      induction xs generalizing m with
      | nil => exact absurd rfl hneL
      | cons x rest ih =>
        simp only [List.foldl_cons, hxs x List.mem_cons_self]
        have hm' : min m (ReplacementTier.other.rank) = 5 := Nat.min_eq_right hm
        rw [hm']
        cases rest with
        | nil => rfl
        | cons y ys =>
          exact ih 5 (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) (by simp) (Nat.le_refl 5)
    rw [← Array.foldl_toList]
    apply hgo cs.toList 100 (fun x hx => hallTier x (Array.mem_toList_iff.mp hx))
    · intro hnil; have : cs.size = 0 := by rw [← Array.length_toList, hnil]; rfl
      omega
    · decide
  have hinTier : cs.filter (fun x => x.tier.rank ==
      cs.foldl (fun m x => min m x.tier.rank) 100) = cs := by
    rw [hmin]
    apply Array.ext'
    rw [Array.toList_filter, List.filter_eq_self]
    intro x hx
    simp [hallTier x (Array.mem_toList_iff.mp hx), ReplacementTier.rank]
  have hpool :
      (let unapplied := cs.filter (fun x => !applied.contains x.id)
       let minRank := unapplied.foldl (fun m x => min m x.tier.rank) 100
       let inTier := unapplied.filter (fun x => x.tier.rank == minRank)
       let eff (x : ReplacementCandidate) : PlayerId :=
         if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer
       let chooser? := g.apnapPlayers.find? (fun p => inTier.any (fun x => eff x == p))
       match chooser? with
       | some p => inTier.filter (fun x => eff x == p)
       | none => inTier) = cs := by
    dsimp only
    rw [hfilt, hinTier]
    cases hfind : g.apnapPlayers.find? (fun p =>
        cs.any (fun x => (if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer) == p)) with
    | none => rfl
    | some p =>
      have hp := Array.find?_some hfind
      rw [← Array.any_toList, List.any_eq_true] at hp
      rcases hp with ⟨y, hy, hpy⟩
      have haffY := hallAff y (Array.mem_toList_iff.mp hy)
      rw [haffY] at hpy
      apply Array.ext'
      rw [Array.toList_filter, List.filter_eq_self]
      intro x hx
      rw [hallAff x (Array.mem_toList_iff.mp hx)]
      exact hpy
  rcases selectNextReplacementStep_eq_of_pool g cs applied (#[c.id] ++ restOrder) hne' cs hpool with ⟨chooser, _, hstep⟩
  rw [hstep]
  unfold selectReplacementFromPool
  have hfindPref : cs.find? (fun x =>
      x.id == c.id || (c.id.counterKind.isNone && x.id.counterKind.isSome &&
        { x.id with counterKind := none } == c.id)) = some c := by
    rw [← Array.find?_toList] at hfindC ⊢
    have hgo : ∀ (xs : List ReplacementCandidate), (∀ x ∈ xs, x.id.counterKind = none) →
        xs.find? (fun x => x.id == c.id || (c.id.counterKind.isNone && x.id.counterKind.isSome &&
          { x.id with counterKind := none } == c.id)) = xs.find? (fun x => x.id == c.id) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.find?_cons, hxs x List.mem_cons_self, Option.isSome_none,
          Bool.and_false, Bool.false_and, Bool.or_false]
        cases (x.id == c.id) with
        | true => rfl
        | false => exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    rw [hgo cs.toList (fun x hx => hallCkNone x (Array.mem_toList_iff.mp hx)), hfindC]
  have hfindSome : (#[c.id] ++ restOrder).findSome? (fun prefId =>
      cs.find? (fun x => x.id == prefId || (prefId.counterKind.isNone && x.id.counterKind.isSome &&
        { x.id with counterKind := none } == prefId))) = some c := by
    rw [← Array.findSome?_toList, Array.toList_append]
    simp [hfindPref]
  have hself : (c.id == c.id) = true := beq_self_eq_true c.id
  have hfindIdx : (#[c.id] ++ restOrder).findIdx? (fun prefId =>
      c.id == prefId || (prefId.counterKind.isNone && c.id.counterKind.isSome &&
        { c.id with counterKind := none } == prefId)) = some 0 := by
    apply Array.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨by rw [Array.size_append]; simp; omega, ?_, fun j hj => by omega⟩
    rw [Array.getElem_append_left (by simp)]
    simp
  dsimp only
  rw [hfindSome]
  dsimp only
  have hmem0 : (0 : Nat) < (#[c.id] ++ restOrder).size := by rw [Array.size_append]; simp; omega
  have herase : (#[c.id] ++ restOrder).eraseIdx 0 hmem0 = restOrder := by
    apply Array.ext'
    simp [Array.toList_eraseIdx]
  split
  · rename_i idx hidx
    rw [hfindIdx] at hidx
    cases hidx
    exact congrArg (ReplacementSelection.chosen c) herase
  · rename_i hnone
    rw [hfindIdx] at hnone
    cases hnone

private theorem initUnpreventableDamageState_clean_perm (g : Game) (n : Int)
    (srcView? : Option ObjectView) (o : GameObject)
    (combat alreadyRemovedShield : Bool) (bf : Array GameObject)
    (applied : Array ReplacementId) (cause : Option EventCause)
    (hnoShield : o.status.shield = 0)
    (hnoStatO : g.staticAbilities o = #[]) :
    g.initUnpreventableDamageState n srcView? (some o) none combat alreadyRemovedShield bf applied cause =
      ({ amount := n, cause := cause }, applied) := by
  unfold initUnpreventableDamageState
  simp [hnoShield, hnoStatO]

/-! #### End-to-End `Game.replaceDamage` Theorems -/

/-- CR 615.12 / CR 702.64a: When damage cannot be prevented (`unpreventable = true` or
`g.damageCantBePrevented combat src? srcEvent? = true`), a clean permanent with any Absorb
instances (`g.absorbValues o`) takes the full `n` damage (`amount = n`, `prevented = false`,
`preventedAmount = 0`, `choice? = none`). -/
theorem replaceDamage_unpreventable_ignores_absorb (g : Game) (n : Nat) (hn : 0 < n)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (o : GameObject)
    (combat unpreventable : Bool) (cause : Option EventCause)
    (hunp : (unpreventable || g.damageCantBePrevented combat src? srcEvent?) = true)
    (hnoShield : o.status.shield = 0)
    (hnoStatO : g.staticAbilities o = #[])
    (hnoBfStat : ∀ b ∈ g.battlefieldAndEmblems, g.staticAbilities b = #[])
    (hnoAct : g.activeEffects = #[]) :
    let rep := g.replaceDamage (Int.ofNat n) src? srcEvent? (some o) none combat unpreventable #[] cause
    rep.amount = Int.ofNat n ∧
    rep.prevented = false ∧
    rep.preventedAmount = 0 ∧
    rep.preventedByPermanentAll = false ∧
    rep.applied = #[] ∧
    rep.choice? = none := by
  unfold replaceDamage
  have hnotLe : ¬(Int.ofNat n ≤ 0) := by simp only [Int.ofNat_eq_natCast]; omega
  have hwatch : ∀ (se : EventObject) (pc : EventCause),
      (some (GameEvent.damaged g.turnNumber se (g.snapshot o) (Int.ofNat n).toNat combat
        (cause := pc))).any (!·.watches .wouldDealDamage) = false := fun _ _ => rfl
  simp only [hunp, hnotLe, ↓reduceIte, hwatch, Bool.false_eq_true]
  rw [initUnpreventableDamageState_clean_perm g (Int.ofNat n) _ o combat _ g.battlefieldAndEmblems #[] cause
    hnoShield hnoStatO]
  unfold runReplacementLoop runReplacementLoopGo
  dsimp only
  have hcol : ∀ effSrc? srcView? affected ar st curApp,
      g.collectDamageReplacements effSrc? srcView? (some o) none affected combat true ar
          g.battlefieldAndEmblems st curApp = (st, #[]) := by
    intro effSrc? srcView? affected ar st curApp
    unfold collectDamageReplacements
    split
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.empty_append]
      rw [collectBattlefieldDamageReplacements_empty_of_no_statics g _ _ _ _ _ _ _ _ _ hnoBfStat,
        collectActiveEffectDamageReplacements_empty g _ _ _ _ _ _ _ _ _ _ _ hnoAct]
      simp
  rw [hcol]
  simp [selectNextReplacementStep_empty]

private theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem ofNat_nonneg (n : Nat) : (0 : Int) ≤ Int.ofNat n := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem ofNat_le_ofNat {a b : Nat} (h : a ≤ b) : Int.ofNat a ≤ Int.ofNat b := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem ofNat_lt_ofNat {a b : Nat} (h : a < b) : Int.ofNat a < Int.ofNat b := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem ofNat_sub_ofNat {a b : Nat} (h : b ≤ a) :
    Int.ofNat a - Int.ofNat b = Int.ofNat (a - b) := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem ofNat_mul_ofNat (a b : Nat) :
    Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := by
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul]

private theorem arr_push0 {α : Type} (x : α) : (#[] : Array α).push x = #[x] := by simp
private theorem arr_push1 {α : Type} (x y : α) : (#[x] : Array α).push y = #[x, y] := by simp
private theorem arr_push2 {α : Type} (x y z : α) : (#[x, y] : Array α).push z = #[x, y, z] := by simp

private theorem applyDamageReplacementItem_staticPrev (g : Game)
    (effSrc? : Option GameObject) (srcEvent : EventObject) (affected : PlayerId)
    (unpreventable alreadyRemovedShield : Bool) (st : DamageReplacementResult)
    (chosen : ReplacementCandidate) (pspec : PreventionSpec) (tid : ObjectId) (amt : Nat)
    (hkind : pspec.kind = .preventStaticDamageToPermanent tid amt) :
    g.applyDamageReplacementItem effSrc? srcEvent affected unpreventable alreadyRemovedShield
      st chosen (.prevention pspec) =
      applyStaticDamagePreventionStep st amt (g.wrapReplacedCause chosen.id st.cause (some affected)) := by
  unfold applyDamageReplacementItem
  dsimp only
  rw [hkind]

private theorem applyDamageReplacementItem_mult (g : Game)
    (effSrc? : Option GameObject) (srcEvent : EventObject) (affected : PlayerId)
    (unpreventable alreadyRemovedShield : Bool) (st : DamageReplacementResult)
    (chosen : ReplacementCandidate) (spec : ReplacementSpec) (srcFilter? : Option ObjectId) (factor : Nat)
    (hkind : spec.kind = .multiplyDamage srcFilter? factor) :
    g.applyDamageReplacementItem effSrc? srcEvent affected unpreventable alreadyRemovedShield
      st chosen (.replacement spec) =
      ({ st with
          amount := st.amount * Int.ofNat factor
          cause := g.wrapReplacedCause chosen.id st.cause (some affected) } : DamageReplacementResult) := by
  unfold applyDamageReplacementItem
  dsimp only
  rw [hkind]

private def effDamageSrc? (g : Game) (src? : Option GameObject)
    (srcEvent? : Option EventObject) : Option GameObject :=
  let srcEvent : EventObject :=
    srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
      |>.orElse (fun _ => g.resolvingDamageSourceEvent?)
      |>.getD default
  src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
    |>.orElse (fun _ => if srcEvent.id.isSome then g.damageSourceObjFromSnapshot? (some srcEvent) else none)

private theorem selectNextReplacementStep_eq_of_filter_eq (g : Game)
    (cs1 cs2 : Array ReplacementCandidate) (applied order : Array ReplacementId)
    (hfilt : cs1.filter (fun x => !applied.contains x.id) = cs2.filter (fun x => !applied.contains x.id)) :
    g.selectNextReplacementStep cs1 applied order = g.selectNextReplacementStep cs2 applied order := by
  unfold selectNextReplacementStep
  rw [hfilt]

private theorem selectNextReplacementStep_all_applied (g : Game)
    (cs : Array ReplacementCandidate) (applied order : Array ReplacementId)
    (hfilt : cs.filter (fun x => !applied.contains x.id) = #[]) :
    g.selectNextReplacementStep cs applied order = .none := by
  unfold selectNextReplacementStep
  rw [hfilt]; rfl

private theorem selectNextReplacementStep_singleton_empty_order (g : Game)
    (c : ReplacementCandidate) (applied : Array ReplacementId)
    (hnotApp : applied.contains c.id = false)
    (hnotOpen : (c.id.kind == .asEntersChooseCreatureTypePrompt ||
      c.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c.id.kind == .asEntersChooseCardNamePrompt ||
      c.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c.id.kind == .asEntersPayLifePrompt) = false) :
    g.selectNextReplacementStep #[c] applied #[] = .chosen c #[] := by
  have hfilt : (#[c] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id) = #[c] := by
    apply Array.ext'; simp [hnotApp]
  have hne : 0 < ((#[c] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id)).size := by
    rw [hfilt]; simp
  have hmin : (#[c] : Array ReplacementCandidate).foldl (fun m x => min m x.tier.rank) 100 = c.tier.rank := by
    change min 100 c.tier.rank = c.tier.rank
    exact Nat.min_eq_right (Nat.le_trans c.tier.rank_le_five (by decide))
  have hinTier : (#[c] : Array ReplacementCandidate).filter (fun x => x.tier.rank ==
      (#[c] : Array ReplacementCandidate).foldl (fun m x => min m x.tier.rank) 100) = #[c] := by
    rw [hmin]; apply Array.ext'; simp
  have hpool :
      (let unapplied := (#[c] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id)
       let minRank := unapplied.foldl (fun m x => min m x.tier.rank) 100
       let inTier := unapplied.filter (fun x => x.tier.rank == minRank)
       let eff (x : ReplacementCandidate) : PlayerId :=
         if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer
       let chooser? := g.apnapPlayers.find? (fun p => inTier.any (fun x => eff x == p))
       match chooser? with
       | some p => inTier.filter (fun x => eff x == p)
       | none => inTier) = #[c] := by
    dsimp only
    rw [hfilt, hinTier]
    cases hfind : g.apnapPlayers.find? (fun p =>
        (#[c] : Array ReplacementCandidate).any
          (fun x => (if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer) == p)) with
    | none => rfl
    | some p =>
      have hp := Array.find?_some hfind
      have hpred : ((if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer) == p) = true := by
        simpa using hp
      apply Array.ext'; simp [hpred]
  rcases selectNextReplacementStep_eq_of_pool g #[c] applied #[] hne #[c] hpool with ⟨chooser, _, hstep⟩
  rw [hstep]
  unfold selectReplacementFromPool
  have ⟨⟨⟨⟨h1, h1p⟩, h2⟩, h3⟩, h4⟩ : ((((c.id.kind == .asEntersChooseCreatureTypePrompt) = false ∧
      (c.id.kind == .asEntersChoosePlaneswalkerTypePrompt) = false) ∧
      (c.id.kind == .asEntersChooseCardNamePrompt) = false) ∧
      (c.id.kind == .asEntersChooseAnyCardNamePrompt) = false) ∧
      (c.id.kind == .asEntersPayLifePrompt) = false := by
    simpa [Bool.or_eq_false_iff] using hnotOpen
  simp [h1, h1p, h2, h3, h4]

private theorem replaceDamage_perm_preventable (g : Game) (n : Nat) (hn : 0 < n)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (o : GameObject)
    (combat : Bool) (cause : Option EventCause)
    (hprev : g.damageCantBePrevented combat src? srcEvent? = false)
    (hnoAlrShield : combat = false ∨ g.shieldRemovedInCurrentCombatBatch o.id = false) :
    let affected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
      |>.orElse (fun _ => src?.bind g.controllerOf)).getD g.activePlayer
    let srcEvent := (srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
      |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
    let effSrc? := effDamageSrc? g src? srcEvent?
    let srcView? := effSrc?.map fun src =>
      if src.isLkiSnapshot then .lki (g.snapshot src) else .live src
    let res :=
      g.runReplacementLoop { amount := Int.ofNat n, cause := cause }
        (fun st curApplied _ =>
          g.collectDamageReplacements effSrc? srcView? (some o) none
            affected combat false false g.battlefieldAndEmblems st curApplied)
        (fun st chosen item =>
          (g.applyDamageReplacementItem effSrc? srcEvent affected false
            false st chosen item, #[], false))
        (applied := #[]) (maxSteps := 32)
    g.replaceDamage (Int.ofNat n) src? srcEvent? (some o) none combat false #[] cause =
      { res.state with applied := res.applied, choice? := res.choice? } := by
  have halr : (combat && (some o).any (fun x => g.shieldRemovedInCurrentCombatBatch x.id)) = false := by
    rcases hnoAlrShield with rfl | hs
    · rfl
    · simp [hs]
  have hnotLe : ¬(Int.ofNat n ≤ 0) := by simp only [Int.ofNat_eq_natCast]; omega
  have hwatch : ∀ (se : EventObject) (pc : EventCause),
      (some (GameEvent.damaged g.turnNumber se (g.snapshot o) (Int.ofNat n).toNat combat
        (cause := pc))).any (!·.watches .wouldDealDamage) = false := fun _ _ => rfl
  unfold replaceDamage effDamageSrc?
  simp only [Bool.false_or, hprev, hnotLe, ↓reduceIte, Option.orElse_none, hwatch, halr,
    Bool.false_eq_true]

private theorem replaceDamage_player_preventable (g : Game) (n : Nat) (hn : 0 < n)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (pid : PlayerId)
    (combat : Bool) (cause : Option EventCause)
    (hprev : g.damageCantBePrevented combat src? srcEvent? = false) :
    let srcEvent := (srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
      |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
    let effSrc? := effDamageSrc? g src? srcEvent?
    let srcView? := effSrc?.map fun src =>
      if src.isLkiSnapshot then .lki (g.snapshot src) else .live src
    let res :=
      g.runReplacementLoop { amount := Int.ofNat n, cause := cause }
        (fun st curApplied _ =>
          g.collectDamageReplacements effSrc? srcView? none (some pid)
            pid combat false false g.battlefieldAndEmblems st curApplied)
        (fun st chosen item =>
          (g.applyDamageReplacementItem effSrc? srcEvent pid false
            false st chosen item, #[], false))
        (applied := #[]) (maxSteps := 32)
    g.replaceDamage (Int.ofNat n) src? srcEvent? none (some pid) combat false #[] cause =
      { res.state with applied := res.applied, choice? := res.choice? } := by
  have hnotLe : ¬(Int.ofNat n ≤ 0) := by simp only [Int.ofNat_eq_natCast]; omega
  have hwatch : ∀ (se : EventObject) (pc : EventCause),
      (some (GameEvent.damagedPlayer g.turnNumber se pid (Int.ofNat n).toNat combat
        (cause := pc))).any (!·.watches .wouldDealDamage) = false := fun _ _ => rfl
  unfold replaceDamage effDamageSrc?
  simp only [Bool.false_or, hprev, hnotLe, ↓reduceIte, Option.orElse_some, Option.getD_some,
    hwatch, Option.any_none, Bool.and_false, Bool.false_eq_true]

/-- CR 702.64a: `Absorb 0` on an otherwise clean permanent prevents `0` damage, emits no
`ReplacementId` in `applied`, opens no `choice?`, and leaves `amount = n` and `prevented = false`. -/
theorem replaceDamage_absorb_zero_noop (g : Game) (n : Nat) (hn : 0 < n)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (o : GameObject)
    (combat : Bool) (cause : Option EventCause)
    (hprev : g.damageCantBePrevented combat src? srcEvent? = false)
    (hnoProt : match src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
        |>.orElse (fun _ =>
          let se := (srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
            |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
          if se.id.isSome then g.damageSourceObjFromSnapshot? (some se) else none) with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hvals : g.absorbValues o = #[0])
    (hnoStatO : g.staticAbilities o = #[])
    (hnoShield : o.status.shield = 0)
    (hnoAlrShield : combat = false ∨ g.shieldRemovedInCurrentCombatBatch o.id = false)
    (hnoBfStat : ∀ b ∈ g.battlefieldAndEmblems, g.staticAbilities b = #[])
    (hnoAct : g.activeEffects = #[]) :
    let rep := g.replaceDamage (Int.ofNat n) src? srcEvent? (some o) none combat false #[] cause
    rep.amount = Int.ofNat n ∧
    rep.prevented = false ∧
    rep.preventedAmount = 0 ∧
    rep.preventedByPermanentAll = false ∧
    rep.consumedPreventions = #[] ∧
    rep.applied = #[] ∧
    rep.choice? = none := by
  dsimp only
  rw [replaceDamage_perm_preventable g n hn src? srcEvent? o combat cause hprev hnoAlrShield]
  dsimp only
  have hnoProt' : match effDamageSrc? g src? srcEvent? with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false := hnoProt
  have hnotLe : ¬(Int.ofNat n ≤ 0) := by simp only [Int.ofNat_eq_natCast]; omega
  unfold runReplacementLoop runReplacementLoopGo
  dsimp only
  have hcol : g.collectDamageReplacements (effDamageSrc? g src? srcEvent?)
      ((effDamageSrc? g src? srcEvent?).map fun src =>
        if src.isLkiSnapshot then .lki (g.snapshot src) else .live src)
      (some o) none
      ((((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
        |>.orElse (fun _ => src?.bind g.controllerOf)).getD g.activePlayer)
      combat false false g.battlefieldAndEmblems
      { amount := Int.ofNat n, cause := cause } #[] =
      ({ amount := Int.ofNat n, cause := cause }, #[]) := by
    unfold collectDamageReplacements
    simp only [hnotLe, ↓reduceIte, Bool.not_false, Option.isSome_none, Bool.false_eq_true,
      Option.orElse_none]
    rw [collectDirectDamagePreventions_absorb_only g _ _ o _ combat _ #[] hnoProt' hnoStatO hnoShield,
      absorbPreventionItems_singleton_zero g o _ hvals,
      collectBattlefieldDamageReplacements_empty_of_no_statics g _ _ _ _ _ _ _ _ _ hnoBfStat,
      collectActiveEffectDamageReplacements_empty g _ _ _ _ _ _ _ _ _ _ _ hnoAct]
    simp
  rw [hcol]
  simp [selectNextReplacementStep_empty]

/-- CR 702.64a / CR 615.6 / CR 615.10 / CR 700.7: End-to-end `Game.replaceDamage` contract for a
single positive `Absorb a` (`0 < a`) on a clean permanent `o` (creature, Planeswalker, Battle, or
other noncreature permanent; combat or noncombat; live or departed LKI source): runs with no
CR 616.1 prompt (`choice? = none`), applies `.absorbPreventDamage 0 a` once, prevents `min n a`
damage, leaves `n - min n a` damage (`prevented = decide (n ≤ a)`), and consumes zero finite
prevention shields (`consumedPreventions = #[]`). -/
theorem replaceDamage_absorb_single (g : Game) (n a : Nat) (hn : 0 < n) (ha : 0 < a)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (o : GameObject)
    (combat : Bool) (cause : Option EventCause)
    (hprev : g.damageCantBePrevented combat src? srcEvent? = false)
    (hnoProt : match src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
        |>.orElse (fun _ =>
          let se := (srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
            |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
          if se.id.isSome then g.damageSourceObjFromSnapshot? (some se) else none) with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hvals : g.absorbValues o = #[a])
    (hnoStatO : g.staticAbilities o = #[])
    (hnoShield : o.status.shield = 0)
    (hnoAlrShield : combat = false ∨ g.shieldRemovedInCurrentCombatBatch o.id = false)
    (hnoBfStat : ∀ b ∈ g.battlefieldAndEmblems, g.staticAbilities b = #[])
    (hnoAct : g.activeEffects = #[]) :
    let rep := g.replaceDamage (Int.ofNat n) src? srcEvent? (some o) none combat false #[] cause
    rep.amount = Int.ofNat (n - min n a) ∧
    rep.prevented = decide (n ≤ a) ∧
    rep.preventedAmount = min n a ∧
    rep.preventedByPermanentAll = decide (n ≤ a) ∧
    rep.consumedPreventions = #[] ∧
    rep.applied = #[{ kind := .absorbPreventDamage 0 a, object := some o.id }] ∧
    rep.choice? = none := by
  dsimp only
  rw [replaceDamage_perm_preventable g n hn src? srcEvent? o combat cause hprev hnoAlrShield]
  dsimp only
  have hnoProt' : match effDamageSrc? g src? srcEvent? with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false := hnoProt
  let effSrc? := effDamageSrc? g src? srcEvent?
  let srcView? : Option ObjectView := effSrc?.map fun src =>
    if src.isLkiSnapshot then .lki (g.snapshot src) else .live src
  let affected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
    |>.orElse (fun _ => src?.bind g.controllerOf)).getD g.activePlayer
  let curAffected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))).getD affected
  let item : ReplacementOrPrevention := .prevention {
    id := { kind := .absorbPreventDamage 0 a, object := some o.id }
    source := some o.id
    controller := g.controllerOf o
    affectedPlayer := curAffected
    kind := .preventStaticDamageToPermanent o.id a
  }
  let cand : ReplacementCandidate := item.toCandidate
  have hcolPos : ∀ (st : DamageReplacementResult) (curApp : Array ReplacementId),
      0 < st.amount → st.redirectedTo? = none → st.redirectedToPlayer? = none →
      g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
          g.battlefieldAndEmblems st curApp = (st, #[(cand, item)]) := by
    intro st curApp hstPos hredir hredirP
    unfold collectDamageReplacements
    have hnotLe : ¬(st.amount ≤ 0) := by omega
    simp only [hnotLe, ↓reduceIte, hredir, hredirP, Bool.not_false, Option.isSome_none, Bool.false_eq_true,
      Option.orElse_none]
    rw [collectDirectDamagePreventions_absorb_only g effSrc? srcView? o curAffected combat st curApp
          hnoProt' hnoStatO hnoShield,
      absorbPreventionItems_singleton_pos g o curAffected a hvals ha,
      collectBattlefieldDamageReplacements_empty_of_no_statics g _ _ _ _ _ _ _ _ _ hnoBfStat,
      collectActiveEffectDamageReplacements_empty g _ _ _ _ _ _ _ _ _ _ _ hnoAct]
    simp [cand, item]
  unfold runReplacementLoop runReplacementLoopGo
  dsimp only
  rw [hcolPos _ #[] (ofNat_pos hn) rfl rfl]
  have hmap1 : (#[(cand, item)]).map Prod.fst = #[cand] := by simp
  rw [hmap1]
  rcases selectNextReplacementStep_singleton g cand #[] g.replacementOrder (by simp) rfl with ⟨rem1, hsel1⟩
  rw [hsel1]
  dsimp only
  have hfind1 : (#[(cand, item)]).find? (fun p => p.1.id == cand.id) = some (cand, item) := by
    simp
  rw [hfind1]
  simp only [pushExtraApplied, Array.foldl_empty, Bool.false_eq_true, ↓reduceIte, arr_push0]
  rw [applyDamageReplacementItem_staticPrev g _ _ _ _ _ _ _ _ o.id a rfl]
  let curCause := g.wrapReplacedCause cand.id cause (some affected)
  let st1 := applyStaticDamagePreventionStep { amount := Int.ofNat n, cause := cause } a curCause
  have hst1_fields :
      st1.amount = Int.ofNat (n - min n a) ∧
      st1.prevented = decide (n ≤ a) ∧
      st1.preventedAmount = min n a ∧
      st1.preventedByPermanentAll = decide (n ≤ a) ∧
      st1.consumedPreventions = #[] ∧
      st1.redirectedTo? = none := by
    by_cases hle : n ≤ a
    · have hfull := applyStaticDamagePreventionStep_full
        { amount := Int.ofNat n, cause := cause } a curCause (ofNat_pos hn) (ofNat_le_ofNat hle)
      have hmin : min n a = n := Nat.min_eq_left hle
      simp only [st1, hmin, Nat.sub_self, hle, decide_true] at hfull ⊢
      exact ⟨hfull.1, hfull.2.1, by simpa using hfull.2.2.1, hfull.2.2.2.1, hfull.2.2.2.2.1, hfull.2.2.2.2.2.2.1⟩
    · have hpart := applyStaticDamagePreventionStep_partial
        { amount := Int.ofNat n, cause := cause } a curCause (ofNat_pos hn) (ofNat_lt_ofNat (by omega))
      have hmin : min n a = a := Nat.min_eq_right (by omega)
      have hsub : Int.ofNat n - Int.ofNat a = Int.ofNat (n - a) := ofNat_sub_ofNat (by omega)
      simp only [st1, hmin, hle, decide_false] at hpart ⊢
      exact ⟨by rw [hpart.1, hsub], hpart.2.2.1, by simpa using hpart.2.2.2.1, hpart.2.2.2.2.1,
        hpart.2.2.2.2.2.1, hpart.2.2.2.2.2.2.2.1⟩
  unfold runReplacementLoopGo
  dsimp only
  by_cases hle : n ≤ a
  · have hzero : st1.amount ≤ 0 := by
      rw [hst1_fields.1, Nat.min_eq_left hle, Nat.sub_self]; exact Int.le_refl 0
    have hcol2 : g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
        g.battlefieldAndEmblems st1 #[cand.id] = (st1, #[]) := by
      unfold collectDamageReplacements; simp [hzero]
    rw [hcol2, show (#[] : Array (ReplacementCandidate × ReplacementOrPrevention)).map Prod.fst = #[] from by simp,
      selectNextReplacementStep_empty]
    exact ⟨hst1_fields.1, hst1_fields.2.1, hst1_fields.2.2.1, hst1_fields.2.2.2.1,
      hst1_fields.2.2.2.2.1, rfl, rfl⟩
  · have hpos1 : 0 < st1.amount := by
      rw [hst1_fields.1]; exact ofNat_pos (by omega)
    rw [hcolPos st1 #[cand.id] hpos1 hst1_fields.2.2.2.2.2 (applyStaticDamagePreventionStep_redirectedToPlayer _ _ _), hmap1]
    have hsel2 : g.selectNextReplacementStep #[cand] #[cand.id] rem1 = .none :=
      selectNextReplacementStep_all_applied g #[cand] #[cand.id] rem1 (by simp)
    rw [hsel2]
    exact ⟨hst1_fields.1, hst1_fields.2.1, hst1_fields.2.2.1, hst1_fields.2.2.2.1,
      hst1_fields.2.2.2.2.1, rfl, rfl⟩

/-- CR 702.64a (Wording Equivalence): `Game.replaceDamage` on a clean permanent with explicit
CR 702.64a static wording `g.staticAbilities o = #[KeywordAbility.absorbStaticAbility a]`
(`"If a source would deal damage to this creature, prevent a of that damage."`) and no Absorb
keyword produces the exact same `amount`, `prevented`, `preventedAmount`,
`preventedByPermanentAll`, `consumedPreventions`, and `choice? = none` as `Keyword.absorb a`
(including `a = 0`!). -/
theorem replaceDamage_explicit_absorb_static_eq (g : Game) (n a : Nat) (hn : 0 < n)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (o : GameObject)
    (combat : Bool) (cause : Option EventCause)
    (hprev : g.damageCantBePrevented combat src? srcEvent? = false)
    (hnoProt : match src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
        |>.orElse (fun _ =>
          let se := (srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
            |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
          if se.id.isSome then g.damageSourceObjFromSnapshot? (some se) else none) with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hstat : g.staticAbilities o = #[KeywordAbility.absorbStaticAbility a])
    (hnoAbsorb : g.absorbValues o = #[])
    (hnoShield : o.status.shield = 0)
    (hnoAlrShield : combat = false ∨ g.shieldRemovedInCurrentCombatBatch o.id = false)
    (hnoBfStat : ∀ b ∈ g.battlefieldAndEmblems, b ≠ o → g.staticAbilities b = #[])
    (hnoAct : g.activeEffects = #[]) :
    let rep := g.replaceDamage (Int.ofNat n) src? srcEvent? (some o) none combat false #[] cause
    rep.amount = Int.ofNat (n - min n a) ∧
    rep.prevented = decide (n ≤ a) ∧
    rep.preventedAmount = min n a ∧
    rep.preventedByPermanentAll = decide (n ≤ a) ∧
    rep.consumedPreventions = #[] ∧
    rep.choice? = none := by
  dsimp only
  rw [replaceDamage_perm_preventable g n hn src? srcEvent? o combat cause hprev hnoAlrShield]
  dsimp only
  have hnoProt' : match effDamageSrc? g src? srcEvent? with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false := hnoProt
  have hbfStat : ∀ b ∈ g.battlefieldAndEmblems, g.staticAbilities b = #[] ∨
      ∃ k, g.staticAbilities b = #[KeywordAbility.absorbStaticAbility k] := by
    intro b hb
    by_cases hbo : b = o
    · exact Or.inr ⟨a, by subst hbo; exact hstat⟩
    · exact Or.inl (hnoBfStat b hb hbo)
  let effSrc? := effDamageSrc? g src? srcEvent?
  let srcView? : Option ObjectView := effSrc?.map fun src =>
    if src.isLkiSnapshot then .lki (g.snapshot src) else .live src
  let affected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
    |>.orElse (fun _ => src?.bind g.controllerOf)).getD g.activePlayer
  let curAffected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))).getD affected
  unfold runReplacementLoop runReplacementLoopGo
  dsimp only
  by_cases ha : 0 < a
  · let item : ReplacementOrPrevention := .prevention {
      id := { kind := .preventStaticDamageAmount 0 a, object := some o.id }
      source := some o.id
      controller := g.controllerOf o
      affectedPlayer := curAffected
      kind := .preventStaticDamageToPermanent o.id a
    }
    let cand : ReplacementCandidate := item.toCandidate
    have hcolPos : ∀ (st : DamageReplacementResult) (curApp : Array ReplacementId),
        0 < st.amount → st.redirectedTo? = none → st.redirectedToPlayer? = none →
        g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
            g.battlefieldAndEmblems st curApp = (st, #[(cand, item)]) := by
      intro st curApp hstPos hredir hredirP
      unfold collectDamageReplacements
      have hnl : ¬(st.amount ≤ 0) := by omega
      simp only [hnl, ↓reduceIte, hredir, hredirP, Bool.not_false, Option.isSome_none, Bool.false_eq_true,
      Option.orElse_none]
      rw [collectDirectDamagePreventions_explicit_static_only g effSrc? srcView? o curAffected
            combat st curApp a hnoProt' hstat hnoAbsorb hnoShield]
      simp only [ha, ↓reduceIte]
      rw [collectBattlefieldDamageReplacements_empty_of_no_statics_or_absorb g _ _ _ _ _ _ _ _ _ hbfStat,
        collectActiveEffectDamageReplacements_empty g _ _ _ _ _ _ _ _ _ _ _ hnoAct]
      simp [cand, item]
    rw [hcolPos _ #[] (ofNat_pos hn) rfl rfl]
    have hmap1 : (#[(cand, item)]).map Prod.fst = #[cand] := by simp
    rw [hmap1]
    rcases selectNextReplacementStep_singleton g cand #[] g.replacementOrder (by simp) rfl with ⟨rem1, hsel1⟩
    rw [hsel1]
    dsimp only
    have hfind1 : (#[(cand, item)]).find? (fun p => p.1.id == cand.id) = some (cand, item) := by
      simp
    rw [hfind1]
    simp only [pushExtraApplied, Array.foldl_empty, Bool.false_eq_true, ↓reduceIte, arr_push0]
    rw [applyDamageReplacementItem_staticPrev g _ _ _ _ _ _ _ _ o.id a rfl]
    let curCause := g.wrapReplacedCause cand.id cause (some affected)
    let st1 := applyStaticDamagePreventionStep { amount := Int.ofNat n, cause := cause } a curCause
    have hst1_fields :
        st1.amount = Int.ofNat (n - min n a) ∧
        st1.prevented = decide (n ≤ a) ∧
        st1.preventedAmount = min n a ∧
        st1.preventedByPermanentAll = decide (n ≤ a) ∧
        st1.consumedPreventions = #[] ∧
        st1.redirectedTo? = none := by
      by_cases hle : n ≤ a
      · have hfull := applyStaticDamagePreventionStep_full
          { amount := Int.ofNat n, cause := cause } a curCause (ofNat_pos hn) (ofNat_le_ofNat hle)
        have hmin : min n a = n := Nat.min_eq_left hle
        simp only [st1, hmin, Nat.sub_self, hle, decide_true] at hfull ⊢
        exact ⟨hfull.1, hfull.2.1, by simpa using hfull.2.2.1, hfull.2.2.2.1, hfull.2.2.2.2.1, hfull.2.2.2.2.2.2.1⟩
      · have hpart := applyStaticDamagePreventionStep_partial
          { amount := Int.ofNat n, cause := cause } a curCause (ofNat_pos hn) (ofNat_lt_ofNat (by omega))
        have hmin : min n a = a := Nat.min_eq_right (by omega)
        have hsub : Int.ofNat n - Int.ofNat a = Int.ofNat (n - a) := ofNat_sub_ofNat (by omega)
        simp only [st1, hmin, hle, decide_false] at hpart ⊢
        exact ⟨by rw [hpart.1, hsub], hpart.2.2.1, by simpa using hpart.2.2.2.1, hpart.2.2.2.2.1,
          hpart.2.2.2.2.2.1, hpart.2.2.2.2.2.2.2.1⟩
    unfold runReplacementLoopGo
    dsimp only
    by_cases hle : n ≤ a
    · have hzero : st1.amount ≤ 0 := by
        rw [hst1_fields.1, Nat.min_eq_left hle, Nat.sub_self]; exact Int.le_refl 0
      have hcol2 : g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
          g.battlefieldAndEmblems st1 #[cand.id] = (st1, #[]) := by
        unfold collectDamageReplacements; simp [hzero]
      rw [hcol2, show (#[] : Array (ReplacementCandidate × ReplacementOrPrevention)).map Prod.fst = #[] from by simp,
        selectNextReplacementStep_empty]
      exact ⟨hst1_fields.1, hst1_fields.2.1, hst1_fields.2.2.1, hst1_fields.2.2.2.1,
        hst1_fields.2.2.2.2.1, rfl⟩
    · have hpos1 : 0 < st1.amount := by
        rw [hst1_fields.1]; exact ofNat_pos (by omega)
      rw [hcolPos st1 #[cand.id] hpos1 hst1_fields.2.2.2.2.2 (applyStaticDamagePreventionStep_redirectedToPlayer _ _ _), hmap1]
      have hsel2 : g.selectNextReplacementStep #[cand] #[cand.id] rem1 = .none :=
        selectNextReplacementStep_all_applied g #[cand] #[cand.id] rem1 (by simp)
      rw [hsel2]
      exact ⟨hst1_fields.1, hst1_fields.2.1, hst1_fields.2.2.1, hst1_fields.2.2.2.1,
        hst1_fields.2.2.2.2.1, rfl⟩
  · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
    subst ha0
    have hnotLe : ¬(Int.ofNat n ≤ 0) := by simp only [Int.ofNat_eq_natCast]; omega
    have hcol0 : g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
        g.battlefieldAndEmblems { amount := Int.ofNat n, cause := cause } #[] =
        ({ amount := Int.ofNat n, cause := cause }, #[]) := by
      unfold collectDamageReplacements
      simp only [hnotLe, ↓reduceIte, Bool.not_false, Option.isSome_none, Bool.false_eq_true,
      Option.orElse_none]
      rw [collectDirectDamagePreventions_explicit_static_only g effSrc? srcView? o curAffected
            combat _ #[] 0 hnoProt' hstat hnoAbsorb hnoShield]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [collectBattlefieldDamageReplacements_empty_of_no_statics_or_absorb g _ _ _ _ _ _ _ _ _ hbfStat,
        collectActiveEffectDamageReplacements_empty g _ _ _ _ _ _ _ _ _ _ _ hnoAct]
      simp
    rw [hcol0, show (#[] : Array (ReplacementCandidate × ReplacementOrPrevention)).map Prod.fst = #[] from by simp,
      selectNextReplacementStep_empty]
    have hnotLe0 : ¬(n ≤ 0) := by omega
    simp [hnotLe0]

/-- CR 702.64c / CR 615.10 / CR 616.1: End-to-end `Game.replaceDamage` contract for two cumulative
positive Absorb instances `#[a, b]` (including identical `a = b`) with `g.replacementOrder = #[]`:
runs WITHOUT prompting (`choice? = none`, because Absorb instances commute!), applies each
instance separately (stopping after the first if `n ≤ a`, applying both distinct IDs when `a < n`),
and produces exact `amount = Int.ofNat (n - min n (a + b))`, `prevented = decide (n ≤ a + b)`,
`preventedAmount = min n (a + b)`, and `consumedPreventions = #[]`. -/
theorem replaceDamage_absorb_two (g : Game) (n a b : Nat) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (o : GameObject)
    (combat : Bool) (cause : Option EventCause)
    (hord : g.replacementOrder = #[])
    (hprev : g.damageCantBePrevented combat src? srcEvent? = false)
    (hnoProt : match src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
        |>.orElse (fun _ =>
          let se := (srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
            |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
          if se.id.isSome then g.damageSourceObjFromSnapshot? (some se) else none) with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hvals : g.absorbValues o = #[a, b])
    (hnoStatO : g.staticAbilities o = #[])
    (hnoShield : o.status.shield = 0)
    (hnoAlrShield : combat = false ∨ g.shieldRemovedInCurrentCombatBatch o.id = false)
    (hnoBfStat : ∀ bObj ∈ g.battlefieldAndEmblems, g.staticAbilities bObj = #[])
    (hnoAct : g.activeEffects = #[]) :
    let rep := g.replaceDamage (Int.ofNat n) src? srcEvent? (some o) none combat false #[] cause
    rep.amount = Int.ofNat (n - min n (a + b)) ∧
    rep.prevented = decide (n ≤ a + b) ∧
    rep.preventedAmount = min n (a + b) ∧
    rep.preventedByPermanentAll = decide (n ≤ a + b) ∧
    rep.consumedPreventions = #[] ∧
    rep.applied = (if n ≤ a then #[{ kind := .absorbPreventDamage 0 a, object := some o.id }]
      else #[{ kind := .absorbPreventDamage 0 a, object := some o.id },
             { kind := .absorbPreventDamage 1 b, object := some o.id }]) ∧
    rep.choice? = none := by
  dsimp only
  rw [replaceDamage_perm_preventable g n hn src? srcEvent? o combat cause hprev hnoAlrShield]
  dsimp only
  have hnoProt' : match effDamageSrc? g src? srcEvent? with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false := hnoProt
  let effSrc? := effDamageSrc? g src? srcEvent?
  let srcView? : Option ObjectView := effSrc?.map fun src =>
    if src.isLkiSnapshot then .lki (g.snapshot src) else .live src
  let affected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
    |>.orElse (fun _ => src?.bind g.controllerOf)).getD g.activePlayer
  let curAffected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))).getD affected
  let item0 : ReplacementOrPrevention := .prevention {
    id := { kind := .absorbPreventDamage 0 a, object := some o.id }
    source := some o.id
    controller := g.controllerOf o
    affectedPlayer := curAffected
    kind := .preventStaticDamageToPermanent o.id a
  }
  let item1 : ReplacementOrPrevention := .prevention {
    id := { kind := .absorbPreventDamage 1 b, object := some o.id }
    source := some o.id
    controller := g.controllerOf o
    affectedPlayer := curAffected
    kind := .preventStaticDamageToPermanent o.id b
  }
  let c0 := item0.toCandidate
  let c1 := item1.toCandidate
  have hcolPos : ∀ (st : DamageReplacementResult) (curApp : Array ReplacementId),
      0 < st.amount → st.redirectedTo? = none → st.redirectedToPlayer? = none →
      g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
          g.battlefieldAndEmblems st curApp = (st, #[(c0, item0), (c1, item1)]) := by
    intro st curApp hstPos hredir hredirP
    unfold collectDamageReplacements
    have hnl : ¬(st.amount ≤ 0) := by omega
    simp only [hnl, ↓reduceIte, hredir, hredirP, Bool.not_false, Option.isSome_none, Bool.false_eq_true,
      Option.orElse_none]
    rw [collectDirectDamagePreventions_absorb_only g effSrc? srcView? o curAffected combat st curApp
          hnoProt' hnoStatO hnoShield,
      absorbPreventionItems_pair_pos g o curAffected a b hvals ha hb,
      collectBattlefieldDamageReplacements_empty_of_no_statics g _ _ _ _ _ _ _ _ _ hnoBfStat,
      collectActiveEffectDamageReplacements_empty g _ _ _ _ _ _ _ _ _ _ _ hnoAct]
    simp [c0, c1, item0, item1]
  unfold runReplacementLoop
  rw [hord]
  unfold runReplacementLoopGo
  dsimp only
  rw [hcolPos _ #[] (ofNat_pos hn) rfl rfl]
  have hmap : (#[(c0, item0), (c1, item1)]).map Prod.fst = #[c0, c1] := by simp
  rw [hmap]
  have hcomm : replacementPairCommutes c0.spec c1.spec = true :=
    replacementPairCommutes_staticPartial_pair _ _ o.id o.id a b rfl rfl
  rw [selectNextReplacementStep_pair_commuting g c0 c1 #[] (by simp) (by simp) rfl rfl rfl hcomm rfl rfl]
  dsimp only
  have hfind0 : (#[(c0, item0), (c1, item1)]).find? (fun p => p.1.id == c0.id) = some (c0, item0) := by
    simp
  rw [hfind0]
  simp only [pushExtraApplied, Array.foldl_empty, Bool.false_eq_true, ↓reduceIte, arr_push0]
  rw [applyDamageReplacementItem_staticPrev g _ _ _ _ _ _ _ _ o.id a rfl]
  let cause1 := g.wrapReplacedCause c0.id cause (some affected)
  let st1 := applyStaticDamagePreventionStep { amount := Int.ofNat n, cause := cause } a cause1
  by_cases hle1 : n ≤ a
  · have hfull := applyStaticDamagePreventionStep_full
      { amount := Int.ofNat n, cause := cause } a cause1 (ofNat_pos hn) (ofNat_le_ofNat hle1)
    have hzero : st1.amount ≤ 0 := by rw [hfull.1]; exact Int.le_refl 0
    unfold runReplacementLoopGo
    dsimp only
    have hcolStop : g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
        g.battlefieldAndEmblems st1 #[c0.id] = (st1, #[]) := by
      unfold collectDamageReplacements; simp [hzero]
    rw [hcolStop, show (#[] : Array (ReplacementCandidate × ReplacementOrPrevention)).map Prod.fst = #[] from by simp,
      selectNextReplacementStep_empty]
    have hleSum : n ≤ a + b := by omega
    have hminSum : min n (a + b) = n := Nat.min_eq_left hleSum
    simp only [hminSum, Nat.sub_self, hleSum, decide_true, hle1, ↓reduceIte]
    exact ⟨hfull.1, hfull.2.1, by rw [hfull.2.2.1]; simp, hfull.2.2.2.1, hfull.2.2.2.2.1, rfl, trivial⟩
  · have hpart := applyStaticDamagePreventionStep_partial
      { amount := Int.ofNat n, cause := cause } a cause1 (ofNat_pos hn) (ofNat_lt_ofNat (by omega))
    unfold runReplacementLoopGo
    dsimp only
    rw [hcolPos st1 #[c0.id] hpart.2.1 hpart.2.2.2.2.2.2.2.1 (applyStaticDamagePreventionStep_redirectedToPlayer _ _ _), hmap]
    have hne10 : (c1.id == c0.id) = false := absorbReplId_ne_of_idx_ne (by decide)
    have hne01 : (c0.id == c1.id) = false := absorbReplId_ne_of_idx_ne (by decide)
    have hcont1 : (#[c0.id] : Array ReplacementId).contains c1.id = false := by simp [hne10]
    have hsel2 : g.selectNextReplacementStep #[c0, c1] #[c0.id] #[] = .chosen c1 #[] := by
      rw [selectNextReplacementStep_eq_of_filter_eq g #[c0, c1] #[c1] #[c0.id] #[] (by simp [hne10])]
      exact selectNextReplacementStep_singleton_empty_order g c1 #[c0.id] hcont1 rfl
    rw [hsel2]
    dsimp only
    have hfind1 : (#[(c0, item0), (c1, item1)]).find? (fun p => p.1.id == c1.id) = some (c1, item1) := by
      simp [hne01]
    rw [hfind1]
    simp only [pushExtraApplied, Array.foldl_empty, Bool.false_eq_true, ↓reduceIte, arr_push1]
    rw [applyDamageReplacementItem_staticPrev g _ _ _ _ _ _ _ _ o.id b rfl]
    let cause2 := g.wrapReplacedCause c1.id st1.cause (some affected)
    let st2 := applyStaticDamagePreventionStep st1 b cause2
    have hcomp := applyStaticDamagePreventionStep_compose_sum
      { amount := Int.ofNat n, cause := cause } a b cause1 cause2 none (ofNat_nonneg n)
    have hst2_fields :
        st2.amount = Int.ofNat (n - min n (a + b)) ∧
        st2.prevented = decide (n ≤ a + b) ∧
        st2.preventedAmount = min n (a + b) ∧
        st2.preventedByPermanentAll = decide (n ≤ a + b) ∧
        st2.consumedPreventions = #[] ∧
        st2.redirectedTo? = none := by
      have hcons := applyStaticDamagePreventionStep_conservation
        { amount := Int.ofNat n, cause := cause } (a + b) none (ofNat_nonneg n)
      have hprevSum :
          (applyStaticDamagePreventionStep { amount := Int.ofNat n, cause := cause } (a + b) none).prevented =
            decide (n ≤ a + b) ∧
          (applyStaticDamagePreventionStep { amount := Int.ofNat n, cause := cause } (a + b) none).preventedByPermanentAll =
            decide (n ≤ a + b) := by
        by_cases hs : n ≤ a + b
        · have hf := applyStaticDamagePreventionStep_full
            { amount := Int.ofNat n, cause := cause } (a + b) none (ofNat_pos hn) (ofNat_le_ofNat hs)
          exact ⟨by rw [hf.2.1]; simp [hs], by rw [hf.2.2.2.1]; simp [hs]⟩
        · have hp := applyStaticDamagePreventionStep_partial
            { amount := Int.ofNat n, cause := cause } (a + b) none (ofNat_pos hn) (ofNat_lt_ofNat (by omega))
          exact ⟨by rw [hp.2.2.1]; simp [hs], by rw [hp.2.2.2.2.1]; simp [hs]⟩
      refine ⟨by rw [hcomp.1, hcons.1]; rfl,
        by rw [hcomp.2.1, hprevSum.1],
        by rw [hcomp.2.2.1, hcons.2.2.2.1]; simp,
        by rw [hcomp.2.2.2.1, hprevSum.2],
        hcomp.2.2.2.2.1,
        by
          show (applyStaticDamagePreventionStep st1 b cause2).redirectedTo? = none
          unfold applyStaticDamagePreventionStep
          exact hpart.2.2.2.2.2.2.2.1⟩
    unfold runReplacementLoopGo
    dsimp only
    by_cases hleSum : n ≤ a + b
    · have hzero2 : st2.amount ≤ 0 := by
        rw [hst2_fields.1, Nat.min_eq_left hleSum, Nat.sub_self]; exact Int.le_refl 0
      have hcol3 : g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
          g.battlefieldAndEmblems st2 #[c0.id, c1.id] = (st2, #[]) := by
        unfold collectDamageReplacements; simp [hzero2]
      rw [hcol3, show (#[] : Array (ReplacementCandidate × ReplacementOrPrevention)).map Prod.fst = #[] from by simp,
        selectNextReplacementStep_empty]
      simp only [hle1, ↓reduceIte]
      exact ⟨hst2_fields.1, hst2_fields.2.1, hst2_fields.2.2.1, hst2_fields.2.2.2.1,
        hst2_fields.2.2.2.2.1, rfl, trivial⟩
    · have hpos2 : 0 < st2.amount := by
        rw [hst2_fields.1]; exact ofNat_pos (by omega)
      rw [hcolPos st2 #[c0.id, c1.id] hpos2 hst2_fields.2.2.2.2.2 (by simp [st2, st1, applyStaticDamagePreventionStep_redirectedToPlayer]), hmap]
      have hsel3 : g.selectNextReplacementStep #[c0, c1] #[c0.id, c1.id] #[] = .none :=
        selectNextReplacementStep_all_applied g #[c0, c1] #[c0.id, c1.id] #[] (by simp)
      rw [hsel3]
      simp only [hle1, ↓reduceIte]
      exact ⟨hst2_fields.1, hst2_fields.2.1, hst2_fields.2.2.1, hst2_fields.2.2.2.1,
        hst2_fields.2.2.2.2.1, rfl, trivial⟩

/-- CR 702.64b (Per-Source & Per-Event Independence): Because Absorb is a static prevention ability
(CR 615.10) that consumes zero finite shields (`consumedPreventions = #[]`) and `replaceDamage`
is evaluated independently per `(source, event)`, two simultaneous or sequential damage events
`(n1, src1?)` and `(n2, src2?)` against the same permanent `o` with `Absorb a` each independently
prevent `min n1 a` and `min n2 a` damage respectively (covering multi-blocker combat, Double strike
first-strike + regular steps, and repeated spells/activations). -/
theorem replaceDamage_absorb_per_source_and_per_event (g : Game) (n1 n2 a : Nat)
    (hn1 : 0 < n1) (hn2 : 0 < n2) (ha : 0 < a)
    (src1? src2? : Option GameObject) (srcEv1? srcEv2? : Option EventObject)
    (o : GameObject) (combat1 combat2 : Bool) (cause1 cause2 : Option EventCause)
    (hprev1 : g.damageCantBePrevented combat1 src1? srcEv1? = false)
    (hprev2 : g.damageCantBePrevented combat2 src2? srcEv2? = false)
    (hnoProt1 : match src1?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEv1?)
        |>.orElse (fun _ =>
          let se := (srcEv1?.orElse (fun _ => src1?.map g.snapshotDamageSource)
            |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
          if se.id.isSome then g.damageSourceObjFromSnapshot? (some se) else none) with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hnoProt2 : match src2?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEv2?)
        |>.orElse (fun _ =>
          let se := (srcEv2?.orElse (fun _ => src2?.map g.snapshotDamageSource)
            |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
          if se.id.isSome then g.damageSourceObjFromSnapshot? (some se) else none) with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hvals : g.absorbValues o = #[a])
    (hnoStatO : g.staticAbilities o = #[])
    (hnoShield : o.status.shield = 0)
    (hnoAlr1 : combat1 = false ∨ g.shieldRemovedInCurrentCombatBatch o.id = false)
    (hnoAlr2 : combat2 = false ∨ g.shieldRemovedInCurrentCombatBatch o.id = false)
    (hnoBfStat : ∀ b ∈ g.battlefieldAndEmblems, g.staticAbilities b = #[])
    (hnoAct : g.activeEffects = #[]) :
    let rep1 := g.replaceDamage (Int.ofNat n1) src1? srcEv1? (some o) none combat1 false #[] cause1
    let rep2 := g.replaceDamage (Int.ofNat n2) src2? srcEv2? (some o) none combat2 false #[] cause2
    rep1.amount = Int.ofNat (n1 - min n1 a) ∧ rep1.preventedAmount = min n1 a ∧
    rep1.consumedPreventions = #[] ∧
    rep2.amount = Int.ofNat (n2 - min n2 a) ∧ rep2.preventedAmount = min n2 a ∧
    rep2.consumedPreventions = #[] := by
  have h1 := replaceDamage_absorb_single g n1 a hn1 ha src1? srcEv1? o combat1 cause1
    hprev1 hnoProt1 hvals hnoStatO hnoShield hnoAlr1 hnoBfStat hnoAct
  have h2 := replaceDamage_absorb_single g n2 a hn2 ha src2? srcEv2? o combat2 cause2
    hprev2 hnoProt2 hvals hnoStatO hnoShield hnoAlr2 hnoBfStat hnoAct
  exact ⟨h1.1, h1.2.2.1, h1.2.2.2.2.1, h2.1, h2.2.2.1, h2.2.2.2.2.1⟩

/-- CR 702.64a–b: Absorb applies only to damage dealt to the permanent with Absorb — damage dealt
to a player (`recipientPerm? = none`, `recipientPlayer? = some pid`) on a clean board is never
prevented by any permanent's Absorb. -/
theorem replaceDamage_player_unaffected_by_absorb (g : Game) (n : Nat) (hn : 0 < n)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (pid : PlayerId)
    (combat : Bool) (cause : Option EventCause)
    (hprev : g.damageCantBePrevented combat src? srcEvent? = false)
    (hnoProtAll : g.protectionFromEverything pid = false)
    (hnoEmProt : ∀ em ∈ g.battlefieldAndEmblems,
      g.permanentGrantsPlayerProtectionFrom em pid
        (src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
          |>.orElse (fun _ =>
            let se := (srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
              |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
            if se.id.isSome then g.damageSourceObjFromSnapshot? (some se) else none)) = false)
    (hnoBfStat : ∀ b ∈ g.battlefieldAndEmblems, g.staticAbilities b = #[])
    (hnoAct : g.activeEffects = #[]) :
    let rep := g.replaceDamage (Int.ofNat n) src? srcEvent? none (some pid) combat false #[] cause
    rep.amount = Int.ofNat n ∧
    rep.prevented = false ∧
    rep.preventedAmount = 0 ∧
    rep.applied = #[] ∧
    rep.choice? = none := by
  dsimp only
  rw [replaceDamage_player_preventable g n hn src? srcEvent? pid combat cause hprev]
  dsimp only
  have hnoEmProt' : ∀ em ∈ g.battlefieldAndEmblems,
      g.permanentGrantsPlayerProtectionFrom em pid (effDamageSrc? g src? srcEvent?) = false := hnoEmProt
  have hnotLe : ¬(Int.ofNat n ≤ 0) := by simp only [Int.ofNat_eq_natCast]; omega
  unfold runReplacementLoop runReplacementLoopGo
  dsimp only
  have hcol : g.collectDamageReplacements (effDamageSrc? g src? srcEvent?)
      ((effDamageSrc? g src? srcEvent?).map fun src =>
        if src.isLkiSnapshot then .lki (g.snapshot src) else .live src)
      none (some pid) pid combat false false g.battlefieldAndEmblems
      { amount := Int.ofNat n, cause := cause } #[] =
      ({ amount := Int.ofNat n, cause := cause }, #[]) := by
    unfold collectDamageReplacements
    simp only [hnotLe, ↓reduceIte, Bool.not_false, Option.isSome_none, Bool.false_eq_true,
      Option.orElse_some, Option.getD_some]
    rw [collectDirectDamagePreventions_player_no_absorb g _ _ pid pid combat false _ #[]
          hnoProtAll hnoEmProt',
      collectBattlefieldDamageReplacements_empty_of_no_statics g _ _ _ _ _ _ _ _ _ hnoBfStat,
      collectActiveEffectDamageReplacements_empty g _ _ _ _ _ _ _ _ _ _ _ hnoAct]
    simp
  rw [hcol]
  simp [selectNextReplacementStep_empty]

/-- CR 702.64a / CR 616.1: When a permanent with positive `Absorb a` (`0 < a`) is dealt damage
under an active global damage multiplier (`.multiplyDamage none factor`, `tier = .other`) and
`g.replacementOrder = #[]`, `Game.replaceDamage` pauses with
`choice? = some (affected, #[absorbId, multId])` so the affected permanent's controller chooses
application order. -/
theorem replaceDamage_absorb_with_multiplier_prompts (g : Game) (n a factor : Nat)
    (hn : 0 < n) (ha : 0 < a)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (o : GameObject)
    (combat : Bool) (cause : Option EventCause)
    (eid : EffectId) (spec : ReplacementSpec) (dur : EffectDuration)
    (hord : g.replacementOrder = #[])
    (hprev : g.damageCantBePrevented combat src? srcEvent? = false)
    (hnoProt : match src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
        |>.orElse (fun _ =>
          let se := (srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
            |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
          if se.id.isSome then g.damageSourceObjFromSnapshot? (some se) else none) with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hvals : g.absorbValues o = #[a])
    (hnoStatO : g.staticAbilities o = #[])
    (hnoShield : o.status.shield = 0)
    (hnoAlrShield : combat = false ∨ g.shieldRemovedInCurrentCombatBatch o.id = false)
    (hnoBfStat : ∀ b ∈ g.battlefieldAndEmblems, g.staticAbilities b = #[])
    (hact : g.activeEffects = #[(eid, .replacement { spec with kind := .multiplyDamage none factor } dur)])
    (hdur : g.durationActive dur = true)
    (htier : spec.tier = .other)
    (hspecKind : spec.id.kind = .multiplyDamage)
    (hlive : g.stillInGame (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
      |>.getD ((((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
        |>.orElse (fun _ => src?.bind g.controllerOf)).getD g.activePlayer)) = true) :
    let affected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
      |>.orElse (fun _ => src?.bind g.controllerOf)).getD g.activePlayer
    let curAffected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))).getD affected
    let rep := g.replaceDamage (Int.ofNat n) src? srcEvent? (some o) none combat false #[] cause
    rep.choice? = some (curAffected, #[{ kind := .absorbPreventDamage 0 a, object := some o.id }, spec.id]) := by
  dsimp only
  rw [replaceDamage_perm_preventable g n hn src? srcEvent? o combat cause hprev hnoAlrShield]
  dsimp only
  have hnoProt' : match effDamageSrc? g src? srcEvent? with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false := hnoProt
  let effSrc? := effDamageSrc? g src? srcEvent?
  let srcView? : Option ObjectView := effSrc?.map fun src =>
    if src.isLkiSnapshot then .lki (g.snapshot src) else .live src
  let affected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
    |>.orElse (fun _ => src?.bind g.controllerOf)).getD g.activePlayer
  let curAffected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))).getD affected
  let itemAbs : ReplacementOrPrevention := .prevention {
    id := { kind := .absorbPreventDamage 0 a, object := some o.id }
    source := some o.id
    controller := g.controllerOf o
    affectedPlayer := curAffected
    kind := .preventStaticDamageToPermanent o.id a
  }
  let itemMult : ReplacementOrPrevention := .replacement
    { spec with kind := .multiplyDamage none factor, affectedPlayer := curAffected }
  let cAbs := itemAbs.toCandidate
  let cMult := itemMult.toCandidate
  have hnotLe : ¬(Int.ofNat n ≤ 0) := by simp only [Int.ofNat_eq_natCast]; omega
  unfold runReplacementLoop
  rw [hord]
  unfold runReplacementLoopGo
  dsimp only
  have hcol : g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
      g.battlefieldAndEmblems { amount := Int.ofNat n, cause := cause } #[] =
      ({ amount := Int.ofNat n, cause := cause }, #[(cAbs, itemAbs), (cMult, itemMult)]) := by
    unfold collectDamageReplacements
    simp only [hnotLe, ↓reduceIte, Bool.not_false, Option.isSome_none, Bool.false_eq_true,
      Option.orElse_none]
    rw [collectDirectDamagePreventions_absorb_only g effSrc? srcView? o curAffected combat _ #[]
          hnoProt' hnoStatO hnoShield,
      absorbPreventionItems_singleton_pos g o curAffected a hvals ha,
      collectBattlefieldDamageReplacements_empty_of_no_statics g _ _ _ _ _ _ _ _ _ hnoBfStat,
      collectActiveEffectDamageReplacements_singleton_multiplier g _ _ _ _ _ _ _ _ _ _ _ eid spec factor dur hact hdur]
    simp [cAbs, cMult, itemAbs, itemMult, curAffected]
  rw [hcol]
  have hmap : (#[(cAbs, itemAbs), (cMult, itemMult)]).map Prod.fst = #[cAbs, cMult] := by simp
  rw [hmap]
  have hneq := absorbReplId_ne_of_kind_ne 0 a o.id spec.id (by intro _ _ h; rw [hspecKind] at h; cases h)
  have hnc12 : replacementPairCommutes cAbs.spec cMult.spec = false := rfl
  have hnc21 : replacementPairCommutes cMult.spec cAbs.spec = false := rfl
  have hnotOpenMult : (cMult.id.kind == .asEntersChooseCreatureTypePrompt ||
      cMult.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      cMult.id.kind == .asEntersChooseCardNamePrompt ||
      cMult.id.kind == .asEntersChooseAnyCardNamePrompt ||
      cMult.id.kind == .asEntersPayLifePrompt) = false := by
    change (spec.id.kind == .asEntersChooseCreatureTypePrompt ||
      spec.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      spec.id.kind == .asEntersChooseCardNamePrompt ||
      spec.id.kind == .asEntersChooseAnyCardNamePrompt ||
      spec.id.kind == .asEntersPayLifePrompt) = false
    rw [hspecKind]; rfl
  rw [selectNextReplacementStep_pair_noncommuting_prompts g cAbs cMult #[] (by simp) (by simp) rfl htier rfl
      hlive hneq.1 hneq.2 hnc12 hnc21 rfl hnotOpenMult]
  rfl

/-- CR 702.64a / CR 616.1: `Absorb 0` paired with a damage multiplier emits no Absorb candidate,
so `Game.replaceDamage` does NOT prompt (`choice? = none`) and applies only the multiplier
(`amount = n * factor`). -/
theorem replaceDamage_absorb_zero_with_multiplier_no_prompt (g : Game) (n factor : Nat)
    (hn : 0 < n) (hf : 0 < factor)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (o : GameObject)
    (combat : Bool) (cause : Option EventCause)
    (eid : EffectId) (spec : ReplacementSpec) (dur : EffectDuration)
    (hprev : g.damageCantBePrevented combat src? srcEvent? = false)
    (hnoProt : match src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
        |>.orElse (fun _ =>
          let se := (srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
            |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
          if se.id.isSome then g.damageSourceObjFromSnapshot? (some se) else none) with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hvals : g.absorbValues o = #[0])
    (hnoStatO : g.staticAbilities o = #[])
    (hnoShield : o.status.shield = 0)
    (hnoAlrShield : combat = false ∨ g.shieldRemovedInCurrentCombatBatch o.id = false)
    (hnoBfStat : ∀ b ∈ g.battlefieldAndEmblems, g.staticAbilities b = #[])
    (hact : g.activeEffects = #[(eid, .replacement { spec with kind := .multiplyDamage none factor } dur)])
    (hdur : g.durationActive dur = true)
    (hspecKind : spec.id.kind = .multiplyDamage) :
    let rep := g.replaceDamage (Int.ofNat n) src? srcEvent? (some o) none combat false #[] cause
    rep.amount = Int.ofNat (n * factor) ∧
    rep.prevented = false ∧
    rep.preventedAmount = 0 ∧
    rep.applied = #[spec.id] ∧
    rep.choice? = none := by
  dsimp only
  rw [replaceDamage_perm_preventable g n hn src? srcEvent? o combat cause hprev hnoAlrShield]
  dsimp only
  have hnoProt' : match effDamageSrc? g src? srcEvent? with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false := hnoProt
  let effSrc? := effDamageSrc? g src? srcEvent?
  let srcView? : Option ObjectView := effSrc?.map fun src =>
    if src.isLkiSnapshot then .lki (g.snapshot src) else .live src
  let affected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
    |>.orElse (fun _ => src?.bind g.controllerOf)).getD g.activePlayer
  let curAffected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))).getD affected
  let itemMult : ReplacementOrPrevention := .replacement
    { spec with kind := .multiplyDamage none factor, affectedPlayer := curAffected }
  let cMult := itemMult.toCandidate
  have hcolPos : ∀ (st : DamageReplacementResult) (curApp : Array ReplacementId),
      0 < st.amount → st.redirectedTo? = none → st.redirectedToPlayer? = none →
      g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
          g.battlefieldAndEmblems st curApp = (st, #[(cMult, itemMult)]) := by
    intro st curApp hstPos hredir hredirP
    unfold collectDamageReplacements
    have hnl : ¬(st.amount ≤ 0) := by omega
    simp only [hnl, ↓reduceIte, hredir, hredirP, Bool.not_false, Option.isSome_none, Bool.false_eq_true,
      Option.orElse_none]
    rw [collectDirectDamagePreventions_absorb_only g effSrc? srcView? o curAffected combat st curApp
          hnoProt' hnoStatO hnoShield,
      absorbPreventionItems_singleton_zero g o curAffected hvals,
      collectBattlefieldDamageReplacements_empty_of_no_statics g _ _ _ _ _ _ _ _ _ hnoBfStat,
      collectActiveEffectDamageReplacements_singleton_multiplier g _ _ _ _ _ _ _ _ _ _ _ eid spec factor dur hact hdur]
    simp [cMult, itemMult, curAffected]
  unfold runReplacementLoop runReplacementLoopGo
  dsimp only
  rw [hcolPos _ #[] (ofNat_pos hn) rfl rfl]
  have hmap1 : (#[(cMult, itemMult)]).map Prod.fst = #[cMult] := by simp
  rw [hmap1]
  have hnotOpenMult : (cMult.id.kind == .asEntersChooseCreatureTypePrompt ||
      cMult.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      cMult.id.kind == .asEntersChooseCardNamePrompt ||
      cMult.id.kind == .asEntersChooseAnyCardNamePrompt ||
      cMult.id.kind == .asEntersPayLifePrompt) = false := by
    change (spec.id.kind == .asEntersChooseCreatureTypePrompt ||
      spec.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      spec.id.kind == .asEntersChooseCardNamePrompt ||
      spec.id.kind == .asEntersChooseAnyCardNamePrompt ||
      spec.id.kind == .asEntersPayLifePrompt) = false
    rw [hspecKind]; rfl
  rcases selectNextReplacementStep_singleton g cMult #[] g.replacementOrder (by simp) hnotOpenMult with ⟨rem1, hsel1⟩
  rw [hsel1]
  dsimp only
  have hfind1 : (#[(cMult, itemMult)]).find? (fun p => p.1.id == cMult.id) = some (cMult, itemMult) := by
    simp
  rw [hfind1]
  simp only [pushExtraApplied, Array.foldl_empty, Bool.false_eq_true, ↓reduceIte, arr_push0]
  rw [applyDamageReplacementItem_mult g _ _ _ _ _ _ _ _ none factor rfl]
  unfold runReplacementLoopGo
  dsimp only
  have hmulEq : Int.ofNat n * Int.ofNat factor = Int.ofNat (n * factor) := ofNat_mul_ofNat n factor
  have hposMul : (0 : Int) < Int.ofNat n * Int.ofNat factor := by
    rw [hmulEq]; exact ofNat_pos (Nat.mul_pos hn hf)
  rw [hcolPos _ #[cMult.id] hposMul rfl rfl, hmap1]
  have hsel2 : g.selectNextReplacementStep #[cMult] #[cMult.id] rem1 = .none :=
    selectNextReplacementStep_all_applied g #[cMult] #[cMult.id] rem1 (by simp)
  rw [hsel2]
  exact ⟨hmulEq, rfl, rfl, rfl, rfl⟩

/-- CR 702.64a / CR 616.1 (Absorb Before Multiplier): When the affected permanent's controller
orders `Absorb a` before a global damage multiplier (`× factor`) via
`g.replacementOrder = #[absorbId]`, `Game.replaceDamage` applies Absorb first and then multiplies
the remaining damage, producing `(n - min n a) * factor` with `choice? = none`. (In particular,
when `n ≤ a`, Absorb reduces damage to `0` so the multiplier never even runs!) -/
theorem replaceDamage_absorb_with_multiplier_absorb_first (g : Game) (n a factor : Nat)
    (hn : 0 < n) (ha : 0 < a) (hf : 0 < factor)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (o : GameObject)
    (combat : Bool) (cause : Option EventCause)
    (eid : EffectId) (spec : ReplacementSpec) (dur : EffectDuration)
    (hord : g.replacementOrder = #[{ kind := .absorbPreventDamage 0 a, object := some o.id }])
    (hprev : g.damageCantBePrevented combat src? srcEvent? = false)
    (hnoProt : match src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
        |>.orElse (fun _ =>
          let se := (srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
            |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
          if se.id.isSome then g.damageSourceObjFromSnapshot? (some se) else none) with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hvals : g.absorbValues o = #[a])
    (hnoStatO : g.staticAbilities o = #[])
    (hnoShield : o.status.shield = 0)
    (hnoAlrShield : combat = false ∨ g.shieldRemovedInCurrentCombatBatch o.id = false)
    (hnoBfStat : ∀ b ∈ g.battlefieldAndEmblems, g.staticAbilities b = #[])
    (hact : g.activeEffects = #[(eid, .replacement { spec with kind := .multiplyDamage none factor } dur)])
    (hdur : g.durationActive dur = true)
    (htier : spec.tier = .other)
    (hspecKind : spec.id.kind = .multiplyDamage)
    (hspecCk : spec.id.counterKind = none) :
    let rep := g.replaceDamage (Int.ofNat n) src? srcEvent? (some o) none combat false #[] cause
    rep.amount = Int.ofNat ((n - min n a) * factor) ∧
    rep.prevented = decide (n ≤ a) ∧
    rep.preventedAmount = min n a ∧
    rep.choice? = none := by
  dsimp only
  rw [replaceDamage_perm_preventable g n hn src? srcEvent? o combat cause hprev hnoAlrShield]
  dsimp only
  have hnoProt' : match effDamageSrc? g src? srcEvent? with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false := hnoProt
  let effSrc? := effDamageSrc? g src? srcEvent?
  let srcView? : Option ObjectView := effSrc?.map fun src =>
    if src.isLkiSnapshot then .lki (g.snapshot src) else .live src
  let affected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
    |>.orElse (fun _ => src?.bind g.controllerOf)).getD g.activePlayer
  let curAffected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))).getD affected
  let itemAbs : ReplacementOrPrevention := .prevention {
    id := { kind := .absorbPreventDamage 0 a, object := some o.id }
    source := some o.id
    controller := g.controllerOf o
    affectedPlayer := curAffected
    kind := .preventStaticDamageToPermanent o.id a
  }
  let itemMult : ReplacementOrPrevention := .replacement
    { spec with kind := .multiplyDamage none factor, affectedPlayer := curAffected }
  let cAbs := itemAbs.toCandidate
  let cMult := itemMult.toCandidate
  have hcolPos : ∀ (st : DamageReplacementResult) (curApp : Array ReplacementId),
      0 < st.amount → st.redirectedTo? = none → st.redirectedToPlayer? = none →
      g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
          g.battlefieldAndEmblems st curApp = (st, #[(cAbs, itemAbs), (cMult, itemMult)]) := by
    intro st curApp hstPos hredir hredirP
    unfold collectDamageReplacements
    have hnl : ¬(st.amount ≤ 0) := by omega
    simp only [hnl, ↓reduceIte, hredir, hredirP, Bool.not_false, Option.isSome_none, Bool.false_eq_true,
      Option.orElse_none]
    rw [collectDirectDamagePreventions_absorb_only g effSrc? srcView? o curAffected combat st curApp
          hnoProt' hnoStatO hnoShield,
      absorbPreventionItems_singleton_pos g o curAffected a hvals ha,
      collectBattlefieldDamageReplacements_empty_of_no_statics g _ _ _ _ _ _ _ _ _ hnoBfStat,
      collectActiveEffectDamageReplacements_singleton_multiplier g _ _ _ _ _ _ _ _ _ _ _ eid spec factor dur hact hdur]
    simp [cAbs, cMult, itemAbs, itemMult, curAffected]
  have hneq := absorbReplId_ne_of_kind_ne 0 a o.id spec.id (by intro _ _ h; rw [hspecKind] at h; cases h)
  have hneqAM : (cAbs.id == cMult.id) = false := hneq.1
  have hneqMA : (cMult.id == cAbs.id) = false := hneq.2
  have hnotOpenMult : (cMult.id.kind == .asEntersChooseCreatureTypePrompt ||
      cMult.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      cMult.id.kind == .asEntersChooseCardNamePrompt ||
      cMult.id.kind == .asEntersChooseAnyCardNamePrompt ||
      cMult.id.kind == .asEntersPayLifePrompt) = false := by
    change (spec.id.kind == .asEntersChooseCreatureTypePrompt ||
      spec.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      spec.id.kind == .asEntersChooseCardNamePrompt ||
      spec.id.kind == .asEntersChooseAnyCardNamePrompt ||
      spec.id.kind == .asEntersPayLifePrompt) = false
    rw [hspecKind]; rfl
  unfold runReplacementLoop
  rw [hord]
  unfold runReplacementLoopGo
  dsimp only
  rw [hcolPos _ #[] (ofNat_pos hn) rfl rfl]
  have hmap : (#[(cAbs, itemAbs), (cMult, itemMult)]).map Prod.fst = #[cAbs, cMult] := by simp
  rw [hmap]
  have hsel1 : g.selectNextReplacementStep #[cAbs, cMult] #[]
      #[{ kind := .absorbPreventDamage 0 a, object := some o.id }] = .chosen cAbs #[] := by
    change g.selectNextReplacementStep #[cAbs, cMult] #[] (#[cAbs.id] ++ #[]) = .chosen cAbs #[]
    exact selectNextReplacementStep_ordered_first g #[cAbs, cMult] cAbs #[] #[] (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | rfl | exact htier)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | rfl | exact hspecCk)
      (by simp)
  rw [hsel1]
  dsimp only
  have hfind1 : (#[(cAbs, itemAbs), (cMult, itemMult)]).find? (fun p => p.1.id == cAbs.id) =
      some (cAbs, itemAbs) := by simp
  rw [hfind1]
  simp only [pushExtraApplied, Array.foldl_empty, Bool.false_eq_true, ↓reduceIte, arr_push0]
  rw [applyDamageReplacementItem_staticPrev g _ _ _ _ _ _ _ _ o.id a rfl]
  let cause1 := g.wrapReplacedCause cAbs.id cause (some affected)
  let st1 := applyStaticDamagePreventionStep { amount := Int.ofNat n, cause := cause } a cause1
  by_cases hle : n ≤ a
  · have hfull := applyStaticDamagePreventionStep_full
      { amount := Int.ofNat n, cause := cause } a cause1 (ofNat_pos hn) (ofNat_le_ofNat hle)
    have hzero : st1.amount ≤ 0 := by rw [hfull.1]; exact Int.le_refl 0
    unfold runReplacementLoopGo
    dsimp only
    have hcolStop : g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
        g.battlefieldAndEmblems st1 #[cAbs.id] = (st1, #[]) := by
      unfold collectDamageReplacements; simp [hzero]
    rw [hcolStop, show (#[] : Array (ReplacementCandidate × ReplacementOrPrevention)).map Prod.fst = #[] from by simp,
      selectNextReplacementStep_empty]
    have hmin : min n a = n := Nat.min_eq_left hle
    simp only [hmin, Nat.sub_self, Nat.zero_mul, hle, decide_true]
    exact ⟨hfull.1, hfull.2.1, by rw [hfull.2.2.1]; simp, trivial⟩
  · have hpart := applyStaticDamagePreventionStep_partial
      { amount := Int.ofNat n, cause := cause } a cause1 (ofNat_pos hn) (ofNat_lt_ofNat (by omega))
    unfold runReplacementLoopGo
    dsimp only
    rw [hcolPos st1 #[cAbs.id] hpart.2.1 hpart.2.2.2.2.2.2.2.1 (applyStaticDamagePreventionStep_redirectedToPlayer _ _ _), hmap]
    have hcontM : (#[cAbs.id] : Array ReplacementId).contains cMult.id = false := by simp [hneqMA]
    have hsel2 : g.selectNextReplacementStep #[cAbs, cMult] #[cAbs.id] #[] = .chosen cMult #[] := by
      rw [selectNextReplacementStep_eq_of_filter_eq g #[cAbs, cMult] #[cMult] #[cAbs.id] #[] (by simp [hneqMA])]
      exact selectNextReplacementStep_singleton_empty_order g cMult #[cAbs.id] hcontM hnotOpenMult
    rw [hsel2]
    dsimp only
    have hfind2 : (#[(cAbs, itemAbs), (cMult, itemMult)]).find? (fun p => p.1.id == cMult.id) =
        some (cMult, itemMult) := by simp [hneqAM]
    rw [hfind2]
    simp only [pushExtraApplied, Array.foldl_empty, Bool.false_eq_true, ↓reduceIte, arr_push1]
    rw [applyDamageReplacementItem_mult g _ _ _ _ _ _ _ _ none factor rfl]
    unfold runReplacementLoopGo
    dsimp only
    have hmulEq : st1.amount * Int.ofNat factor = Int.ofNat ((n - a) * factor) := by
      rw [hpart.1, ofNat_sub_ofNat (by omega)]
      exact ofNat_mul_ofNat (n - a) factor
    have hposMul : (0 : Int) < st1.amount * Int.ofNat factor := by
      rw [hmulEq]; exact ofNat_pos (Nat.mul_pos (by omega) hf)
    let st2 : DamageReplacementResult :=
      { st1 with amount := st1.amount * Int.ofNat factor, cause := g.wrapReplacedCause cMult.id st1.cause (some affected) }
    rw [hcolPos st2 #[cAbs.id, cMult.id] hposMul hpart.2.2.2.2.2.2.2.1 (by simp [st2, st1, applyStaticDamagePreventionStep_redirectedToPlayer]), hmap]
    have hsel3 : g.selectNextReplacementStep #[cAbs, cMult] #[cAbs.id, cMult.id] #[] = .none :=
      selectNextReplacementStep_all_applied g #[cAbs, cMult] #[cAbs.id, cMult.id] #[] (by simp)
    rw [hsel3]
    have hmin : min n a = a := Nat.min_eq_right (by omega)
    simp only [hmin, hle, decide_false]
    exact ⟨hmulEq, hpart.2.2.1, by rw [hpart.2.2.2.1]; simp, trivial⟩

/-- CR 702.64a / CR 616.1 (Multiplier Before Absorb): When the affected permanent's controller
orders the global damage multiplier (`× factor`) before `Absorb a` via
`g.replacementOrder = #[spec.id]`, `Game.replaceDamage` multiplies first and then applies Absorb,
producing `n * factor - min (n * factor) a` with `choice? = none`. -/
theorem replaceDamage_absorb_with_multiplier_mult_first (g : Game) (n a factor : Nat)
    (hn : 0 < n) (ha : 0 < a) (hf : 0 < factor)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (o : GameObject)
    (combat : Bool) (cause : Option EventCause)
    (eid : EffectId) (spec : ReplacementSpec) (dur : EffectDuration)
    (hord : g.replacementOrder = #[spec.id])
    (hprev : g.damageCantBePrevented combat src? srcEvent? = false)
    (hnoProt : match src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
        |>.orElse (fun _ =>
          let se := (srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
            |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
          if se.id.isSome then g.damageSourceObjFromSnapshot? (some se) else none) with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hvals : g.absorbValues o = #[a])
    (hnoStatO : g.staticAbilities o = #[])
    (hnoShield : o.status.shield = 0)
    (hnoAlrShield : combat = false ∨ g.shieldRemovedInCurrentCombatBatch o.id = false)
    (hnoBfStat : ∀ b ∈ g.battlefieldAndEmblems, g.staticAbilities b = #[])
    (hact : g.activeEffects = #[(eid, .replacement { spec with kind := .multiplyDamage none factor } dur)])
    (hdur : g.durationActive dur = true)
    (htier : spec.tier = .other)
    (hspecKind : spec.id.kind = .multiplyDamage)
    (hspecCk : spec.id.counterKind = none) :
    let rep := g.replaceDamage (Int.ofNat n) src? srcEvent? (some o) none combat false #[] cause
    rep.amount = Int.ofNat (n * factor - min (n * factor) a) ∧
    rep.prevented = decide (n * factor ≤ a) ∧
    rep.preventedAmount = min (n * factor) a ∧
    rep.choice? = none := by
  dsimp only
  rw [replaceDamage_perm_preventable g n hn src? srcEvent? o combat cause hprev hnoAlrShield]
  dsimp only
  have hnoProt' : match effDamageSrc? g src? srcEvent? with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false := hnoProt
  let effSrc? := effDamageSrc? g src? srcEvent?
  let srcView? : Option ObjectView := effSrc?.map fun src =>
    if src.isLkiSnapshot then .lki (g.snapshot src) else .live src
  let affected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
    |>.orElse (fun _ => src?.bind g.controllerOf)).getD g.activePlayer
  let curAffected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))).getD affected
  let itemAbs : ReplacementOrPrevention := .prevention {
    id := { kind := .absorbPreventDamage 0 a, object := some o.id }
    source := some o.id
    controller := g.controllerOf o
    affectedPlayer := curAffected
    kind := .preventStaticDamageToPermanent o.id a
  }
  let itemMult : ReplacementOrPrevention := .replacement
    { spec with kind := .multiplyDamage none factor, affectedPlayer := curAffected }
  let cAbs := itemAbs.toCandidate
  let cMult := itemMult.toCandidate
  have hcolPos : ∀ (st : DamageReplacementResult) (curApp : Array ReplacementId),
      0 < st.amount → st.redirectedTo? = none → st.redirectedToPlayer? = none →
      g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
          g.battlefieldAndEmblems st curApp = (st, #[(cAbs, itemAbs), (cMult, itemMult)]) := by
    intro st curApp hstPos hredir hredirP
    unfold collectDamageReplacements
    have hnl : ¬(st.amount ≤ 0) := by omega
    simp only [hnl, ↓reduceIte, hredir, hredirP, Bool.not_false, Option.isSome_none, Bool.false_eq_true,
      Option.orElse_none]
    rw [collectDirectDamagePreventions_absorb_only g effSrc? srcView? o curAffected combat st curApp
          hnoProt' hnoStatO hnoShield,
      absorbPreventionItems_singleton_pos g o curAffected a hvals ha,
      collectBattlefieldDamageReplacements_empty_of_no_statics g _ _ _ _ _ _ _ _ _ hnoBfStat,
      collectActiveEffectDamageReplacements_singleton_multiplier g _ _ _ _ _ _ _ _ _ _ _ eid spec factor dur hact hdur]
    simp [cAbs, cMult, itemAbs, itemMult, curAffected]
  have hneq := absorbReplId_ne_of_kind_ne 0 a o.id spec.id (by intro _ _ h; rw [hspecKind] at h; cases h)
  have hneqAM : (cAbs.id == cMult.id) = false := hneq.1
  unfold runReplacementLoop
  rw [hord]
  unfold runReplacementLoopGo
  dsimp only
  rw [hcolPos _ #[] (ofNat_pos hn) rfl rfl]
  have hmap : (#[(cAbs, itemAbs), (cMult, itemMult)]).map Prod.fst = #[cAbs, cMult] := by simp
  rw [hmap]
  have hsel1 : g.selectNextReplacementStep #[cAbs, cMult] #[] #[spec.id] = .chosen cMult #[] := by
    change g.selectNextReplacementStep #[cAbs, cMult] #[] (#[cMult.id] ++ #[]) = .chosen cMult #[]
    exact selectNextReplacementStep_ordered_first g #[cAbs, cMult] cMult #[] #[] (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | rfl | exact htier)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | rfl | exact hspecCk)
      (by simp [hneqAM])
  rw [hsel1]
  dsimp only
  have hfind1 : (#[(cAbs, itemAbs), (cMult, itemMult)]).find? (fun p => p.1.id == cMult.id) =
      some (cMult, itemMult) := by simp [hneqAM]
  rw [hfind1]
  simp only [pushExtraApplied, Array.foldl_empty, Bool.false_eq_true, ↓reduceIte, arr_push0]
  rw [applyDamageReplacementItem_mult g _ _ _ _ _ _ _ _ none factor rfl]
  have hmulEq : Int.ofNat n * Int.ofNat factor = Int.ofNat (n * factor) := ofNat_mul_ofNat n factor
  have hposMul : (0 : Int) < Int.ofNat n * Int.ofNat factor := by
    rw [hmulEq]; exact ofNat_pos (Nat.mul_pos hn hf)
  unfold runReplacementLoopGo
  dsimp only
  rw [hcolPos _ #[cMult.id] hposMul rfl rfl, hmap]
  have hcontA : (#[cMult.id] : Array ReplacementId).contains cAbs.id = false := by simp [hneqAM]
  have hsel2 : g.selectNextReplacementStep #[cAbs, cMult] #[cMult.id] #[] = .chosen cAbs #[] := by
    rw [selectNextReplacementStep_eq_of_filter_eq g #[cAbs, cMult] #[cAbs] #[cMult.id] #[] (by simp [hneqAM])]
    exact selectNextReplacementStep_singleton_empty_order g cAbs #[cMult.id] hcontA rfl
  rw [hsel2]
  dsimp only
  have hfind2 : (#[(cAbs, itemAbs), (cMult, itemMult)]).find? (fun p => p.1.id == cAbs.id) =
      some (cAbs, itemAbs) := by simp
  rw [hfind2]
  simp only [pushExtraApplied, Array.foldl_empty, Bool.false_eq_true, ↓reduceIte, arr_push1]
  rw [applyDamageReplacementItem_staticPrev g _ _ _ _ _ _ _ _ o.id a rfl]
  let cause1 := g.wrapReplacedCause cMult.id cause (some affected)
  let st1 : DamageReplacementResult :=
    { amount := Int.ofNat n * Int.ofNat factor, cause := cause1 }
  let cause2 := g.wrapReplacedCause cAbs.id cause1 (some affected)
  let st2 := applyStaticDamagePreventionStep st1 a cause2
  have hst1Amt : st1.amount = Int.ofNat (n * factor) := hmulEq
  have hst2_fields :
      st2.amount = Int.ofNat (n * factor - min (n * factor) a) ∧
      st2.prevented = decide (n * factor ≤ a) ∧
      st2.preventedAmount = min (n * factor) a ∧
      st2.redirectedTo? = none := by
    by_cases hle : n * factor ≤ a
    · have hfull := applyStaticDamagePreventionStep_full st1 a cause2 hposMul
        (by rw [hst1Amt]; exact ofNat_le_ofNat hle)
      have hmin : min (n * factor) a = n * factor := Nat.min_eq_left hle
      have htoNat : st1.amount.toNat = n * factor := by rw [hst1Amt]; rfl
      simp only [st2, hmin, Nat.sub_self, hle, decide_true, htoNat] at hfull ⊢
      exact ⟨hfull.1, hfull.2.1, by rw [hfull.2.2.1]; simp [st1], hfull.2.2.2.2.2.2.1⟩
    · have hpart := applyStaticDamagePreventionStep_partial st1 a cause2 hposMul
        (by rw [hst1Amt]; exact ofNat_lt_ofNat (by omega))
      have hmin : min (n * factor) a = a := Nat.min_eq_right (by omega)
      have hsub : st1.amount - Int.ofNat a = Int.ofNat (n * factor - a) := by
        rw [hst1Amt]; exact ofNat_sub_ofNat (by omega)
      simp only [st2, hmin, hle, decide_false] at hpart ⊢
      exact ⟨by rw [hpart.1, hsub], hpart.2.2.1, by rw [hpart.2.2.2.1]; simp [st1], hpart.2.2.2.2.2.2.2.1⟩
  unfold runReplacementLoopGo
  dsimp only
  by_cases hle : n * factor ≤ a
  · have hzero : st2.amount ≤ 0 := by
      rw [hst2_fields.1, Nat.min_eq_left hle, Nat.sub_self]; exact Int.le_refl 0
    have hcolStop : g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
        g.battlefieldAndEmblems st2 #[cMult.id, cAbs.id] = (st2, #[]) := by
      unfold collectDamageReplacements; simp [hzero]
    rw [hcolStop, show (#[] : Array (ReplacementCandidate × ReplacementOrPrevention)).map Prod.fst = #[] from by simp,
      selectNextReplacementStep_empty]
    exact ⟨hst2_fields.1, hst2_fields.2.1, hst2_fields.2.2.1, rfl⟩
  · have hpos2 : 0 < st2.amount := by
      rw [hst2_fields.1]; exact ofNat_pos (by omega)
    rw [hcolPos st2 #[cMult.id, cAbs.id] hpos2 hst2_fields.2.2.2 (applyStaticDamagePreventionStep_redirectedToPlayer _ _ _), hmap]
    have hsel3 : g.selectNextReplacementStep #[cAbs, cMult] #[cMult.id, cAbs.id] #[] = .none :=
      selectNextReplacementStep_all_applied g #[cAbs, cMult] #[cMult.id, cAbs.id] #[] (by simp)
    rw [hsel3]
    exact ⟨hst2_fields.1, hst2_fields.2.1, hst2_fields.2.2.1, rfl⟩

/-- CR 702.64c / CR 616.1 (3-Step Interleaved Multi-Absorb + Multiplier): When a permanent has
TWO separate Absorb instances `#[a, b]` (`0 < a < n`, `0 < b`) alongside a global damage multiplier
(`× factor`, `0 < factor`), the affected permanent's controller can interleave `Absorb a` →
`× factor` → `Absorb b` via `g.replacementOrder = #[absorb0Id, multId]`, proving formally that
multiple Absorb instances apply as distinct prevention effects rather than a single combined
`Absorb (a + b)` effect. -/
theorem replaceDamage_absorb_two_with_multiplier_interleaved (g : Game) (n a b factor : Nat)
    (ha : 0 < a) (hb : 0 < b) (hlt : a < n) (hf : 0 < factor)
    (src? : Option GameObject) (srcEvent? : Option EventObject) (o : GameObject)
    (combat : Bool) (cause : Option EventCause)
    (eid : EffectId) (spec : ReplacementSpec) (dur : EffectDuration)
    (hord : g.replacementOrder =
      #[{ kind := .absorbPreventDamage 0 a, object := some o.id }, spec.id])
    (hprev : g.damageCantBePrevented combat src? srcEvent? = false)
    (hnoProt : match src?.orElse (fun _ => g.damageSourceObjFromSnapshot? srcEvent?)
        |>.orElse (fun _ =>
          let se := (srcEvent?.orElse (fun _ => src?.map g.snapshotDamageSource)
            |>.orElse (fun _ => g.resolvingDamageSourceEvent?)).getD default
          if se.id.isSome then g.damageSourceObjFromSnapshot? (some se) else none) with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false)
    (hvals : g.absorbValues o = #[a, b])
    (hnoStatO : g.staticAbilities o = #[])
    (hnoShield : o.status.shield = 0)
    (hnoAlrShield : combat = false ∨ g.shieldRemovedInCurrentCombatBatch o.id = false)
    (hnoBfStat : ∀ bObj ∈ g.battlefieldAndEmblems, g.staticAbilities bObj = #[])
    (hact : g.activeEffects = #[(eid, .replacement { spec with kind := .multiplyDamage none factor } dur)])
    (hdur : g.durationActive dur = true)
    (htier : spec.tier = .other)
    (hspecKind : spec.id.kind = .multiplyDamage)
    (hspecCk : spec.id.counterKind = none) :
    let mid := (n - a) * factor
    let rep := g.replaceDamage (Int.ofNat n) src? srcEvent? (some o) none combat false #[] cause
    rep.amount = Int.ofNat (mid - min mid b) ∧
    rep.prevented = decide (mid ≤ b) ∧
    rep.preventedAmount = a + min mid b ∧
    rep.applied = #[{ kind := .absorbPreventDamage 0 a, object := some o.id }, spec.id,
      { kind := .absorbPreventDamage 1 b, object := some o.id }] ∧
    rep.choice? = none := by
  dsimp only
  have hn : 0 < n := Nat.lt_trans ha hlt
  rw [replaceDamage_perm_preventable g n hn src? srcEvent? o combat cause hprev hnoAlrShield]
  dsimp only
  have hnoProt' : match effDamageSrc? g src? srcEvent? with
      | some src => g.protectedFrom o src = false
      | none => (g.effectiveKeywords o).contains (.protection .everything) = false := hnoProt
  let effSrc? := effDamageSrc? g src? srcEvent?
  let srcView? : Option ObjectView := effSrc?.map fun src =>
    if src.isLkiSnapshot then .lki (g.snapshot src) else .live src
  let affected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))
    |>.orElse (fun _ => src?.bind g.controllerOf)).getD g.activePlayer
  let curAffected := (((some o).bind g.controllerOf).orElse (fun _ => (some o).map (·.owner))).getD affected
  let item0 : ReplacementOrPrevention := .prevention {
    id := { kind := .absorbPreventDamage 0 a, object := some o.id }
    source := some o.id
    controller := g.controllerOf o
    affectedPlayer := curAffected
    kind := .preventStaticDamageToPermanent o.id a
  }
  let item1 : ReplacementOrPrevention := .prevention {
    id := { kind := .absorbPreventDamage 1 b, object := some o.id }
    source := some o.id
    controller := g.controllerOf o
    affectedPlayer := curAffected
    kind := .preventStaticDamageToPermanent o.id b
  }
  let itemM : ReplacementOrPrevention := .replacement
    { spec with kind := .multiplyDamage none factor, affectedPlayer := curAffected }
  let c0 := item0.toCandidate
  let c1 := item1.toCandidate
  let cM := itemM.toCandidate
  have hcolPos : ∀ (st : DamageReplacementResult) (curApp : Array ReplacementId),
      0 < st.amount → st.redirectedTo? = none → st.redirectedToPlayer? = none →
      g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
          g.battlefieldAndEmblems st curApp = (st, #[(c0, item0), (c1, item1), (cM, itemM)]) := by
    intro st curApp hstPos hredir hredirP
    unfold collectDamageReplacements
    have hnl : ¬(st.amount ≤ 0) := by omega
    simp only [hnl, ↓reduceIte, hredir, hredirP, Bool.not_false, Option.isSome_none, Bool.false_eq_true,
      Option.orElse_none]
    rw [collectDirectDamagePreventions_absorb_only g effSrc? srcView? o curAffected combat st curApp
          hnoProt' hnoStatO hnoShield,
      absorbPreventionItems_pair_pos g o curAffected a b hvals ha hb,
      collectBattlefieldDamageReplacements_empty_of_no_statics g _ _ _ _ _ _ _ _ _ hnoBfStat,
      collectActiveEffectDamageReplacements_singleton_multiplier g _ _ _ _ _ _ _ _ _ _ _ eid spec factor dur hact hdur]
    simp [c0, c1, cM, item0, item1, itemM, curAffected]
  have hne01 : (c0.id == c1.id) = false := absorbReplId_ne_of_idx_ne (by decide)
  have hne10 : (c1.id == c0.id) = false := absorbReplId_ne_of_idx_ne (by decide)
  have hne0M := absorbReplId_ne_of_kind_ne 0 a o.id spec.id (by intro _ _ h; rw [hspecKind] at h; cases h)
  have hne1M := absorbReplId_ne_of_kind_ne 1 b o.id spec.id (by intro _ _ h; rw [hspecKind] at h; cases h)
  have hne0M' : (c0.id == cM.id) = false := hne0M.1
  have hneM0' : (cM.id == c0.id) = false := hne0M.2
  have hne1M' : (c1.id == cM.id) = false := hne1M.1
  unfold runReplacementLoop
  rw [hord]
  unfold runReplacementLoopGo
  dsimp only
  rw [hcolPos _ #[] (ofNat_pos hn) rfl rfl]
  have hmap : (#[(c0, item0), (c1, item1), (cM, itemM)]).map Prod.fst = #[c0, c1, cM] := by simp
  rw [hmap]
  -- Step 1: choose c0 (Absorb a)
  have hsel1 : g.selectNextReplacementStep #[c0, c1, cM] #[]
      #[{ kind := .absorbPreventDamage 0 a, object := some o.id }, spec.id] = .chosen c0 #[cM.id] := by
    change g.selectNextReplacementStep #[c0, c1, cM] #[] (#[c0.id] ++ #[cM.id]) = .chosen c0 #[cM.id]
    exact selectNextReplacementStep_ordered_first g #[c0, c1, cM] c0 #[] #[cM.id] (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | rfl | exact htier)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> rfl)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | rfl | exact hspecCk)
      (by simp)
  rw [hsel1]
  dsimp only
  have hfind1 : (#[(c0, item0), (c1, item1), (cM, itemM)]).find? (fun p => p.1.id == c0.id) =
      some (c0, item0) := by simp
  rw [hfind1]
  simp only [pushExtraApplied, Array.foldl_empty, Bool.false_eq_true, ↓reduceIte, arr_push0]
  rw [applyDamageReplacementItem_staticPrev g _ _ _ _ _ _ _ _ o.id a rfl]
  let cause1 := g.wrapReplacedCause c0.id cause (some affected)
  let st1 := applyStaticDamagePreventionStep { amount := Int.ofNat n, cause := cause } a cause1
  have hpart1 := applyStaticDamagePreventionStep_partial
    { amount := Int.ofNat n, cause := cause } a cause1 (ofNat_pos hn) (ofNat_lt_ofNat hlt)
  -- Step 2: choose cM (multiply by factor)
  unfold runReplacementLoopGo
  dsimp only
  rw [hcolPos st1 #[c0.id] hpart1.2.1 hpart1.2.2.2.2.2.2.2.1 (applyStaticDamagePreventionStep_redirectedToPlayer _ _ _), hmap]
  have hc1_in0 : (#[c0.id] : Array ReplacementId).contains c1.id = false := by simp [hne10]
  have hcM_in0 : (#[c0.id] : Array ReplacementId).contains cM.id = false := by simp [hneM0']
  have hsel2 : g.selectNextReplacementStep #[c0, c1, cM] #[c0.id] #[cM.id] = .chosen cM #[] := by
    rw [selectNextReplacementStep_eq_of_filter_eq g #[c0, c1, cM] #[c1, cM] #[c0.id] #[cM.id]
      (by simp [hne10, hneM0'])]
    change g.selectNextReplacementStep #[c1, cM] #[c0.id] (#[cM.id] ++ #[]) = .chosen cM #[]
    exact selectNextReplacementStep_ordered_first g #[c1, cM] cM #[c0.id] #[] (by simp)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | exact hc1_in0 | exact hcM_in0)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | rfl | exact htier)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> first | rfl | exact hspecCk)
      (by simp [hne1M'])
  rw [hsel2]
  dsimp only
  have hfind2 : (#[(c0, item0), (c1, item1), (cM, itemM)]).find? (fun p => p.1.id == cM.id) =
      some (cM, itemM) := by simp [hne0M', hne1M']
  rw [hfind2]
  simp only [pushExtraApplied, Array.foldl_empty, Bool.false_eq_true, ↓reduceIte, arr_push1]
  rw [applyDamageReplacementItem_mult g _ _ _ _ _ _ _ _ none factor rfl]
  let cause2 := g.wrapReplacedCause cM.id st1.cause (some affected)
  let st2 : DamageReplacementResult := { st1 with amount := st1.amount * Int.ofNat factor, cause := cause2 }
  have hst2Amt : st2.amount = Int.ofNat ((n - a) * factor) := by
    change st1.amount * Int.ofNat factor = Int.ofNat ((n - a) * factor)
    rw [hpart1.1, ofNat_sub_ofNat (Nat.le_of_lt hlt)]
    exact ofNat_mul_ofNat (n - a) factor
  have hpos2 : 0 < st2.amount := by
    rw [hst2Amt]; exact ofNat_pos (Nat.mul_pos (by omega) hf)
  -- Step 3: choose c1 (Absorb b) as sole remaining candidate
  unfold runReplacementLoopGo
  dsimp only
  rw [hcolPos st2 #[c0.id, cM.id] hpos2 hpart1.2.2.2.2.2.2.2.1 (by simp [st2, st1, applyStaticDamagePreventionStep_redirectedToPlayer]), hmap]
  have hc1_in0M : (#[c0.id, cM.id] : Array ReplacementId).contains c1.id = false := by
    simp [hne10, hne1M']
  have hsel3 : g.selectNextReplacementStep #[c0, c1, cM] #[c0.id, cM.id] #[] = .chosen c1 #[] := by
    rw [selectNextReplacementStep_eq_of_filter_eq g #[c0, c1, cM] #[c1] #[c0.id, cM.id] #[]
      (by simp [hne10, hne1M'])]
    exact selectNextReplacementStep_singleton_empty_order g c1 #[c0.id, cM.id] hc1_in0M rfl
  rw [hsel3]
  dsimp only
  have hfind3 : (#[(c0, item0), (c1, item1), (cM, itemM)]).find? (fun p => p.1.id == c1.id) =
      some (c1, item1) := by simp [hne01]
  rw [hfind3]
  simp only [pushExtraApplied, Array.foldl_empty, Bool.false_eq_true, ↓reduceIte, arr_push2]
  rw [applyDamageReplacementItem_staticPrev g _ _ _ _ _ _ _ _ o.id b rfl]
  let mid := (n - a) * factor
  let cause3 := g.wrapReplacedCause c1.id cause2 (some affected)
  let st3 := applyStaticDamagePreventionStep st2 b cause3
  have hst2PrevAmt : st2.preventedAmount = a := by
    change st1.preventedAmount = a
    rw [hpart1.2.2.2.1]; simp
  have hst2Prev : st2.prevented = false := hpart1.2.2.1
  have hst3_fields :
      st3.amount = Int.ofNat (mid - min mid b) ∧
      st3.prevented = decide (mid ≤ b) ∧
      st3.preventedAmount = a + min mid b ∧
      st3.redirectedTo? = none := by
    by_cases hle : mid ≤ b
    · have hfull := applyStaticDamagePreventionStep_full st2 b cause3 hpos2
        (by rw [hst2Amt]; exact ofNat_le_ofNat hle)
      have hmin : min mid b = mid := Nat.min_eq_left hle
      have htoNat : st2.amount.toNat = mid := by rw [hst2Amt]; rfl
      simp only [st3, hmin, Nat.sub_self, hle, decide_true, htoNat, hst2PrevAmt] at hfull ⊢
      exact ⟨hfull.1, hfull.2.1, hfull.2.2.1,
        by rw [hfull.2.2.2.2.2.2.1]; exact hpart1.2.2.2.2.2.2.2.1⟩
    · have hpart3 := applyStaticDamagePreventionStep_partial st2 b cause3 hpos2
        (by rw [hst2Amt]; exact ofNat_lt_ofNat (by omega))
      have hmin : min mid b = b := Nat.min_eq_right (by omega)
      have hsub : st2.amount - Int.ofNat b = Int.ofNat (mid - b) := by
        rw [hst2Amt]; exact ofNat_sub_ofNat (by omega)
      simp only [st3, hmin, hle, decide_false, hst2Prev, hst2PrevAmt] at hpart3 ⊢
      exact ⟨by rw [hpart3.1, hsub], hpart3.2.2.1, hpart3.2.2.2.1,
        by rw [hpart3.2.2.2.2.2.2.2.1]; exact hpart1.2.2.2.2.2.2.2.1⟩
  unfold runReplacementLoopGo
  dsimp only
  by_cases hle : mid ≤ b
  · have hzero3 : st3.amount ≤ 0 := by
      rw [hst3_fields.1, Nat.min_eq_left hle, Nat.sub_self]; exact Int.le_refl 0
    have hcolStop : g.collectDamageReplacements effSrc? srcView? (some o) none affected combat false false
        g.battlefieldAndEmblems st3 #[c0.id, cM.id, c1.id] = (st3, #[]) := by
      unfold collectDamageReplacements; simp [hzero3]
    rw [hcolStop, show (#[] : Array (ReplacementCandidate × ReplacementOrPrevention)).map Prod.fst = #[] from by simp,
      selectNextReplacementStep_empty]
    exact ⟨hst3_fields.1, hst3_fields.2.1, hst3_fields.2.2.1, rfl, rfl⟩
  · have hpos3 : 0 < st3.amount := by
      rw [hst3_fields.1]; exact ofNat_pos (by omega)
    rw [hcolPos st3 #[c0.id, cM.id, c1.id] hpos3 hst3_fields.2.2.2 (by simp [st3, st2, st1, applyStaticDamagePreventionStep_redirectedToPlayer]), hmap]
    have hsel4 : g.selectNextReplacementStep #[c0, c1, cM] #[c0.id, cM.id, c1.id] #[] = .none :=
      selectNextReplacementStep_all_applied g #[c0, c1, cM] #[c0.id, cM.id, c1.id] #[] (by simp)
    rw [hsel4]
    exact ⟨hst3_fields.1, hst3_fields.2.1, hst3_fields.2.2.1, rfl, rfl⟩

/-! ### 9. CR 702.64a–b / CR 120.3c–f,h / CR 120.8 / CR 120.10 / CR 701.14 / CR 702.2 / CR 702.15 / CR 702.19b — Downstream Damage, Combat, Fight & Trample -/

/-- CR 702.64a / CR 120.8: `recordDamagePrevented` with `amount = 0` (such as `Absorb 0`) is a
pure no-op and emits no `DamageEvent.prevented` event. -/
theorem recordDamagePrevented_zero (g : Game) (srcEvent : EventObject)
    (recipient : DamageRecipient) (cause : Option EventCause) (fallbackCtrl : Option PlayerId) :
    g.recordDamagePrevented srcEvent recipient 0 cause fallbackCtrl = g := rfl

/-- CR 702.64a / CR 615.6: `recordDamagePrevented` with positive `amount > 0` records the exact
`GameEvent.damagePrevented` event with `amount`. -/
theorem recordDamagePrevented_pos (g : Game) (srcEvent : EventObject)
    (recipient : DamageRecipient) (amount : Nat) (hpos : 0 < amount)
    (cause : Option EventCause) (fallbackCtrl : Option PlayerId) :
    g.recordDamagePrevented srcEvent recipient amount cause fallbackCtrl =
      g.record (GameEvent.damagePrevented g.turnNumber srcEvent recipient amount
        (g.resolveOptionalCause cause (fallbackSrc := srcEvent.id) (fallbackCtrl := fallbackCtrl))) := by
  unfold recordDamagePrevented
  have hne : (amount == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp [hne]

/-- CR 702.64a / CR 120.8 / CR 120.3c–e,h / CR 120.10 / CR 702.2b / CR 702.80a / CR 702.90c:
When Absorb prevents all damage (`amt = 0`), `applyMarkedDamage` is an exact no-op — emitting zero
`DamageEvent.dealt` (suppressing damage triggers), zero marked damage, zero Wither/Infect `-1 / -1`
counters, zero Deathtouch SBA, zero Planeswalker loyalty loss, and zero Battle defense loss. -/
theorem applyMarkedDamage_zero_noop (g : Game) (o : GameObject) (srcEvent : EventObject)
    (combat : Bool) (dmgCause : EventCause) (msg : String) (infect deathtouch : Bool) :
    g.applyMarkedDamage o srcEvent 0 combat dmgCause msg infect deathtouch = g := by
  unfold applyMarkedDamage
  simp

/-- CR 702.64a / CR 615.6 / CR 120.8: When `Game.markDamageOn` receives a clean fully-prevented
Absorb `DamageReplacementResult` (`rep.prevented = true`, `rep.preventedAmount = prevAmt`,
`rep.shieldRemoved = false`, no counter/deal-back/redirect side effects, `rep.choice? = none`),
it records `DamageEvent.prevented` for `prevAmt` and logs prevention WITHOUT calling
`applyMarkedDamage` (so no damage is dealt, marked, or triggers damage abilities). -/
theorem markDamageOn_full_absorb_prevented (g : Game) (o : GameObject) (n : Int) (hn : 0 < n)
    (msg : String) (deathtouch combat : Bool)
    (source : Option EventObject) (sourceObj : Option GameObject)
    (rep : DamageReplacementResult) (cause : Option EventCause)
    (hbf : o.isOnBattlefield = true)
    (hprevOk : g.damageCantBePrevented combat
      (sourceObj.orElse (fun _ => g.damageSourceObjFromSnapshot?
        ((source.map g.refreshOrKeepDamageSnapshot).orElse (fun _ => sourceObj.map g.snapshotDamageSource)
          |>.orElse (fun _ => g.resolvingDamageSourceEvent?)))
        |>.orElse (fun _ => g.resolvingMovedDamageSource?))
      ((source.map g.refreshOrKeepDamageSnapshot).orElse (fun _ => sourceObj.map g.snapshotDamageSource)
        |>.orElse (fun _ => g.resolvingDamageSourceEvent?)) = false)
    (hchoice : rep.choice? = none)
    (hredir : rep.redirectedTo? = none)
    (hredirP : rep.redirectedToPlayer? = none := by rfl)
    (hprevented : rep.prevented = true)
    (hnoShield : rep.shieldRemoved = false)
    (hnoPut : rep.putCounters = #[])
    (hnoRem : rep.removeCounters = #[])
    (hnoRemCnt : rep.removeCounterCounts = #[])
    (hnoSrcPut : rep.putCountersOnSource = #[])
    (hnoBack : rep.dealBackSpecs = #[])
    (hnoGain : rep.gainLifeSpecs = #[] := by rfl)
    (hnoReflPrev : rep.reflexivePreventSpecs = #[] := by rfl)
    (hnoCons : rep.consumedPreventions = #[])
    (hnoConsRedir : rep.consumedRedirects = #[])
    (hnoSplitRedir : rep.splitRedirectSpecs = #[])
    (hnoShuf : rep.shuffleCreatureTargets = #[] := by rfl) :
    let srcSnap := (source.map g.refreshOrKeepDamageSnapshot)
      |>.orElse (fun _ => sourceObj.map g.snapshotDamageSource)
      |>.orElse (fun _ => g.resolvingDamageSourceEvent?)
    let src? := sourceObj.orElse (fun _ => g.damageSourceObjFromSnapshot? srcSnap)
      |>.orElse (fun _ => g.resolvingMovedDamageSource?)
    let g1 := g.consumeReplacementOrder rep.applied
    let base := srcSnap.getD default
    let srcEvent : EventObject :=
      { base with keywords := if deathtouch then KeywordAbility.add base.keywords Keyword.deathtouch else base.keywords }
    let fallbackCtrl := (src?.bind g1.controllerOf).orElse (fun _ => g1.controllerOf o)
    let g2 := g1.recordDamagePrevented srcEvent (.permanent (g1.snapshot o)) rep.preventedAmount rep.cause fallbackCtrl
    g.markDamageOn o n msg deathtouch combat false source sourceObj (some rep) #[] true cause false =
      g2.logMsg s!"Damage that would be dealt to {g2.name o} is prevented" := by
  unfold markDamageOn
  simp only [Bool.false_or, hprevOk, Bool.not_false, Option.isNone_some, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hbf, Bool.not_true, Option.getD_some, hchoice,
    hredir, hredirP, redirectedPlayerInfectChoice?, Option.bind_none, Option.filter_none, hn, hprevented, hnoShield, hnoCons, hnoConsRedir,
    hnoSplitRedir, hnoShuf, consumeFinitePreventions, consumeFiniteRedirects, Array.isEmpty_empty, Array.foldl_empty, hnoPut, hnoRem, hnoRemCnt, hnoSrcPut, hnoBack, hnoGain,
    hnoReflPrev, queuePreventedDamageReflexive, Bool.and_true, decide_true]

/-- CR 702.64a / CR 615.6 / CR 120.3c–e,h / CR 702.2b / CR 702.80a / CR 702.90c: When
`Game.markDamageOn` receives a clean partially-prevented Absorb `DamageReplacementResult`
(`rep.prevented = false`, `rep.amount = Int.ofNat rem` with `0 < rem`, `rep.preventedAmount = prevAmt`
with `0 < prevAmt`, `rep.shieldRemoved = false`, no counter/redirect side effects, `rep.choice? = none`),
it records `DamageEvent.prevented` for `prevAmt` and then applies `applyMarkedDamage` for the exact
reduced post-Absorb damage `rem` (scaling marked damage, Wither/Infect `-1 / -1` counters,
Planeswalker loyalty loss, Battle defense loss, and excess damage to `rem`). -/
theorem markDamageOn_partial_absorb_prevented (g : Game) (o : GameObject) (n : Int) (hn : 0 < n)
    (msg : String) (deathtouch combat : Bool)
    (source : Option EventObject) (sourceObj : Option GameObject)
    (rep : DamageReplacementResult) (rem prevAmt : Nat) (cause : Option EventCause)
    (hbf : o.isOnBattlefield = true)
    (hprevOk : g.damageCantBePrevented combat
      (sourceObj.orElse (fun _ => g.damageSourceObjFromSnapshot?
        ((source.map g.refreshOrKeepDamageSnapshot).orElse (fun _ => sourceObj.map g.snapshotDamageSource)
          |>.orElse (fun _ => g.resolvingDamageSourceEvent?)))
        |>.orElse (fun _ => g.resolvingMovedDamageSource?))
      ((source.map g.refreshOrKeepDamageSnapshot).orElse (fun _ => sourceObj.map g.snapshotDamageSource)
        |>.orElse (fun _ => g.resolvingDamageSourceEvent?)) = false)
    (hchoice : rep.choice? = none)
    (hredir : rep.redirectedTo? = none)
    (hredirP : rep.redirectedToPlayer? = none := by rfl)
    (hnotPrev : rep.prevented = false)
    (hremAmt : rep.amount = Int.ofNat rem) (hremPos : 0 < rem)
    (hprevAmt : rep.preventedAmount = prevAmt) (hprevPos : 0 < prevAmt)
    (hnoShield : rep.shieldRemoved = false)
    (hnoPut : rep.putCounters = #[])
    (hnoRem : rep.removeCounters = #[])
    (hnoRemCnt : rep.removeCounterCounts = #[])
    (hnoSrcPut : rep.putCountersOnSource = #[])
    (hnoCons : rep.consumedPreventions = #[])
    (hnoConsRedir : rep.consumedRedirects = #[])
    (hnoSplitRedir : rep.splitRedirectSpecs = #[]) :
    let srcSnap := (source.map g.refreshOrKeepDamageSnapshot)
      |>.orElse (fun _ => sourceObj.map g.snapshotDamageSource)
      |>.orElse (fun _ => g.resolvingDamageSourceEvent?)
    let src? := sourceObj.orElse (fun _ => g.damageSourceObjFromSnapshot? srcSnap)
      |>.orElse (fun _ => g.resolvingMovedDamageSource?)
    let g1 := g.consumeReplacementOrder rep.applied
    let base := srcSnap.getD default
    let srcEvent : EventObject :=
      { base with keywords := if deathtouch then KeywordAbility.add base.keywords Keyword.deathtouch else base.keywords }
    let srcHasInfect := g1.damageSourceHasInfect src? srcEvent || g1.damageSourceHasWither src? srcEvent
    let defaultCause := rep.cause.orElse (fun _ =>
      g1.currentResolvingContext?.map fun (src, ctrl) => .oneShotEffect none src ctrl)
    g.markDamageOn o n msg deathtouch combat false source sourceObj (some rep) #[] true cause false =
      g1.withBatch defaultCause fun g2 =>
        let dmgCause := g2.resolveOptionalCause rep.cause
          (fallbackSrc := srcEvent.id) (fallbackCtrl := src?.bind g2.controllerOf)
        let o1 := (g2.findObject? o.id).getD o
        let o2 := (g2.findObject? o1.id).getD o1
        let fallbackCtrl := (src?.bind g2.controllerOf).orElse (fun _ => g2.controllerOf o2)
        let g3 := g2.recordDamagePrevented srcEvent (.permanent (g2.snapshot o2)) prevAmt rep.cause fallbackCtrl
        g3.applyMarkedDamage o2 srcEvent rem combat dmgCause msg (infect := srcHasInfect) (deathtouch := deathtouch) := by
  unfold markDamageOn
  have hnotLeN : ¬(n ≤ 0) := by omega
  have hremPosI : (0 : Int) < Int.ofNat rem := ofNat_pos hremPos
  have htoNat : (Int.ofNat rem).toNat = rem := rfl
  simp only [Bool.false_or, hprevOk, Bool.not_false, Option.isNone_some, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hbf, Bool.not_true, Option.getD_some, hchoice,
    hredir, hredirP, redirectedPlayerInfectChoice?, Option.bind_none, Option.filter_none, hn, hnotPrev, hnoShield, hnoCons, hnoConsRedir,
    hnoSplitRedir, consumeFinitePreventions, consumeFiniteRedirects, Array.isEmpty_empty, Array.foldl_empty, hnoPut, hnoRem, hnoRemCnt, hnoSrcPut, hnotLeN,
    hremAmt, hremPosI, hprevAmt, hprevPos, Bool.and_true, decide_true, htoNat]

/-- CR 702.64a / CR 702.15a–b (Lifelink): When `dealDamageToPermanentCore` resolves a named-source
damage event with a fully prevented Absorb result (`rep.prevented = true`,
`rep.preventedByPermanentAll = true`, `rep.choice? = none`), Lifelink is completely suppressed
(`suppressLifelink = false` produces the exact same `Game` state as `suppressLifelink = true`,
gaining `0` life). -/
theorem dealDamageToPermanentCore_lifelink_post_absorb (g : Game) (o : GameObject) (n : Int)
    (sourceName : String) (deathtouch : Bool) (srcObj? : Option GameObject)
    (srcEvent? : Option EventObject) (cause : Option EventCause)
    (mkWorkStep : Option EventObject → WorkStep)
    (rep : DamageReplacementResult)
    (hrep : g.replaceDamage n (src? := srcObj?) (srcEvent? := srcEvent?) (recipientPerm? := some o)
      (combat := false) (cause := cause) = rep)
    (hchoice : rep.choice? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hfull : rep.prevented = true ∧ rep.preventedByPermanentAll = true)
    (hnoSplitRedir : rep.splitRedirectSpecs = #[]) :
    g.dealDamageToPermanentCore o n (some sourceName) deathtouch srcObj? srcEvent? cause false mkWorkStep =
      g.dealDamageToPermanentCore o n (some sourceName) deathtouch srcObj? srcEvent? cause true mkWorkStep := by
  unfold dealDamageToPermanentCore
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, hrep, hchoice, hnoRedirP,
    redirectedPlayerInfectChoice?, Option.isNone_none, Option.isSome_none, hfull.1, hfull.2,
    hnoSplitRedir, Array.isEmpty_empty, Bool.and_false, Bool.false_and, Bool.or_true, Bool.or_false, BEq.rfl]

/-- CR 702.64a–b / CR 510.2: Combat damage from a battlefield attacker/blocker `src` to a
battlefield creature `t` (`dealCombatStepToCreature`) routes directly through `Game.replaceDamage`
with `recipientPerm? = some t` and `combat = true`, pausing for CR 616.1 `Pending.chooseReplacement`
whenever `rep.choice? = some (chooser, choices)`. -/
theorem dealCombatStepToCreature_absorb_choice (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (combatCause : Option EventCause) (k evBefore : Nat)
    (src t : GameObject) (amt : Int) (chooser : PlayerId) (choices : Array ReplacementId)
    (hsrc : (g.findObject? src.id).filter (·.isOnBattlefield) = some src)
    (ht : (g.findObject? t.id).filter (·.isOnBattlefield) = some t)
    (hch : (g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
      (recipientPerm? := some t) (combat := true) (cause := combatCause)).choice? =
      some (chooser, choices)) :
    g.dealCombatStepToCreature dealtBySrc combatCause k evBefore src.id t.id amt =
      (g.promptChooseReplacement chooser choices (.dealAssignedCombatDamage k), dealtBySrc, true) := by
  unfold dealCombatStepToCreature
  simp [hsrc, ht, hch]

/-- CR 702.64a / CR 700.7 / CR 120.3c,h / CR 510.2: Combat damage from an attacking creature `src`
to an attacked Planeswalker or Battle `pw` (`dealCombatStepToPlayerOrPw`) routes directly through
`Game.replaceDamage` with `recipientPerm? = some pw` and `combat = true`, honoring Absorb on
noncreature Planeswalkers and Battles per CR 700.7. -/
theorem dealCombatStepToPlayerOrPw_pw_absorb_choice (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (combatCause : Option EventCause) (k evBefore : Nat)
    (src pw : GameObject) (amt : Int) (chooser : PlayerId) (choices : Array ReplacementId)
    (hsrc : (g.findObject? src.id).filter (·.isOnBattlefield) = some src)
    (htgt : src.status.attackingTarget = some (.planeswalker pw.id) ∨
      src.status.attackingTarget = some (.battle pw.id))
    (hpw : g.findObject? pw.id = some pw)
    (hpwBf : pw.isOnBattlefield = true)
    (hch : (g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
      (recipientPerm? := some pw) (combat := true) (cause := combatCause)).choice? =
      some (chooser, choices)) :
    g.dealCombatStepToPlayerOrPw dealtBySrc fs combatCause k evBefore src.id amt =
      (g.promptChooseReplacement chooser choices (.dealAssignedCombatDamage k), dealtBySrc, true) := by
  unfold dealCombatStepToPlayerOrPw
  rcases htgt with h1 | h1 <;> simp [hsrc, h1, hpw, hpwBf, hch]

/-- CR 701.14c / CR 702.64b: When a creature fights itself (`src.id = dest.id`), `fightCreatures`
deals a single `2 * power` damage event (`dealFightDamage src src (amount := some (2 * power))`),
so each Absorb instance on `src` applies ONCE to `2 * power` rather than twice to `power`. -/
theorem fightCreatures_self_single_event (g : Game) (src : GameObject) (cause : Option EventCause)
    (hnotPaused : g.sbaPaused = false)
    (hbf : src.isOnBattlefield = true)
    (hcr : g.isCreature src = true) :
    let defaultCause := cause.orElse (fun _ =>
      g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
        .oneShotEffect none (ctxSrc.orElse (fun _ => some src.id))
          (ctrl.orElse (fun _ => g.controllerOf src)))
    g.fightCreatures src src cause =
      g.withBatch defaultCause fun g1 =>
        g1.dealFightDamage src src (cause := cause.orElse (fun _ => g1.currentBatch.bind (·.2)))
          (amount := some (2 * (g1.power src).toNat)) := by
  unfold fightCreatures
  simp [hnotPaused, hbf, hcr]

/-- CR 701.14a / CR 702.64b: When two distinct creatures fight (`src.id ≠ dest.id`),
`fightCreatures` issues two separate per-source `dealFightDamage` calls (`src → dest` and
`dest → src`), so Absorb on each creature applies independently to its incoming source. -/
theorem fightCreatures_distinct_two_events (g : Game) (src dest : GameObject)
    (cause : Option EventCause)
    (hnotPaused : g.sbaPaused = false)
    (hbfSrc : src.isOnBattlefield = true) (hbfDest : dest.isOnBattlefield = true)
    (hcrSrc : g.isCreature src = true) (hcrDest : g.isCreature dest = true)
    (hne : src.id ≠ dest.id) :
    let defaultCause := cause.orElse (fun _ =>
      g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
        .oneShotEffect none (ctxSrc.orElse (fun _ => some src.id))
          (ctrl.orElse (fun _ => g.controllerOf src)))
    g.fightCreatures src dest cause =
      g.withBatch defaultCause fun g1 =>
        let c := cause.orElse (fun _ => g1.currentBatch.bind (·.2))
        let srcAmt := (g1.power src).toNat
        let destAmt := (g1.power dest).toNat
        let g2 := g1.dealFightDamage src dest (cause := c) (amount := some srcAmt)
        if g2.sbaPaused then
          g2.chainWork (.dealFightDamage dest.id src.id c (some destAmt))
        else
          match g2.findObject? dest.id, g2.findObject? src.id with
          | some dest', some src' =>
            if dest'.isOnBattlefield && src'.isOnBattlefield && g2.isCreature dest' && g2.isCreature src' then
              g2.dealFightDamage dest' src' (cause := c) (amount := some destAmt)
            else g2
          | _, _ => g2 := by
  unfold fightCreatures
  have hneB : (src.id == dest.id) = false := beq_false_of_ne hne
  simp only [hnotPaused, hbfSrc, hbfDest, hcrSrc, hcrDest, hneB, Bool.not_true, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- CR 702.19b / CR 702.2c / CR 702.64a: Lethal combat damage assignment (`Game.lethalRemaining`)
never consults `Game.absorbValues` or `Game.hasAbsorb`: for Trample and Deathtouch+Trample,
required lethal damage on a blocker depends solely on `g.toughness o`, `o.status.damage`, prior
assignments `already`, and `fromDeathtouch` — ignoring Absorb prevention during assignment (so
Absorb then prevents `N` of the assigned damage when combat damage is actually dealt). -/
theorem lethalRemaining_ignores_absorb (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) (fromDeathtouch : Bool) :
    let remaining := max (g.lethalDamageStat o - o.status.damage - damageAssignedTo already o.id) 0
    let alreadyDeathtouch := already.any (fun a =>
      a.toCreatures.any (fun (tid, amt) => tid == o.id && amt > 0) &&
        match g.findObject? a.source with
        | some src => g.hasDeathtouch src
        | none => false)
    g.lethalRemaining o already fromDeathtouch =
      if remaining == 0 || alreadyDeathtouch then 0
      else if fromDeathtouch then 1
      else remaining := rfl

end Game
end Mtg.Engine
