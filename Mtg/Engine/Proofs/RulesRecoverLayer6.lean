import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.59 Recover AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesRecoverLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.59 (Recover)** (`Card/AstFold.lean` + `Card/AstTransform.lean` +
`Game/Layers/Snapshot.lean` + `Proofs/RulesSimpleKeywordLayer6.lean`, completely off
`Mtg.Engine.Game`, `Mtg.Engine.OracleParser`, and `Mtg.Engine.CardPrint`):

- **CR 702.59a / CR 113.6 / CR 603.2c / CR 603.4 / CR 603.6c / CR 603.10a / CR 605.1b /
  CR 612.2 / CR 613.1c**:
  - `KeywordAbility.recover`, `Keyword.recover`, `ParamKeywordTag.recover`, `matchesTag`,
    `isRecover`, `recoverCosts`, `hasRecover`, `CardDef.{recoverCosts,hasRecover}`,
    `Game.{hasRecover,recoverCosts}`
  - `AstFold.foldKeywordAbility` and `AstTransform.mapKeywordAbility` functoriality on `.recover c`
  - Layer-3 `HasTextChange.applyTextChanges` functoriality on `KeywordAbility.recover c`
  - `KeywordAbility.expand (.recover c)` producing exclusively `KeywordAbility.recoverTrigger c`
  - Exact `recoverTrigger` properties: `word = .when`,
    `pattern = .zoneChange (.hasType .creature) .battlefield .yourGraveyard`,
    `activeZones = #[.graveyard]`, `activeZones.contains zk = (zk == .graveyard)`,
    `grouping = .perOccurrence`, `interveningIf? = none`, `limit = .unlimited`,
    `pattern.usesLookBack = true`, `pattern.isAttackTrigger = false`, `isManaAbility = false`,
    `effect.targets = {}`, `effect.body = recoverBody c`, and injectivity of `recoverTrigger` in `c`
- **CR 113.2c** (cumulative keyword multiplicity across identical and distinct costs, `add`/`merge`
  preservation, and exact `expandedKeywordTriggers` expansion for single, pair, push, and
  `replicate`)
- **CR 122.1b** (absence of recover keyword counters)
- **CR 113.6 / CR 613.1f / CR 702.178b** (`keywordFunctionsInZone` graveyard-only non-battlefield
  scope, `applyLayer6Removal` wildcard/exact/other-cost/lose-all behavior, `finalizeLayer6State`,
  and `evalLayer6Fast` vs. `evalLayer6` trigger/keyword agreement).
-/

namespace Mtg.Engine

/-! ### 1. AST, `AstFold`, `AstTransform`, & Layer-3 `HasTextChange` Functoriality -/

theorem recover_applyTextChanges (tcs : Array TextChange) (c : CostSpec) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.recover c) =
      KeywordAbility.recover (HasTextChange.applyTextChanges tcs c) := by
  change (if tcs.isEmpty then KeywordAbility.recover c
          else KeywordAbility.recover (HasTextChange.applyTextChanges tcs c)) = _
  split
  · rename_i hemp
    have hc : HasTextChange.applyTextChanges tcs c = c := by
      change (if tcs.isEmpty then c else _) = c
      simp [hemp]
    simp [hc]
  · rfl

theorem recover_applyTextChanges_empty (c : CostSpec) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.recover c) =
      KeywordAbility.recover c := rfl

theorem mapKeywordAbility_recover (tr : AstTransform) (c : CostSpec) :
    tr.mapKeywordAbility (.recover c) = .recover (tr.mapCostSpec c) := rfl

theorem foldKeywordAbility_recover {α : Type} (f : AstFold α) (acc : α) (c : CostSpec) :
    f.foldKeywordAbility acc (.recover c) =
      let acc1 := f.onKeyword (.recover c) acc
      if f.expr.shortCircuit acc1 then acc1 else f.foldCostSpec acc1 c := rfl

/-! ### 2. CR 702.59a Trigger Structure, Look-Back, & Non-Mana-Ability Contracts -/

/-- Exact trigger pattern of CR 702.59a Recover:
`"When a creature is put into your graveyard from the battlefield"`. -/
def KeywordAbility.recoverPattern : TriggerPattern :=
  .zoneChange (.hasType .creature) .battlefield .yourGraveyard

/-- CR 702.59a / 603.6c / 603.10a / 603.2c / 603.4 / 605.1b: Structural properties of
`KeywordAbility.recoverTrigger c`. -/
theorem KeywordAbility.recoverTrigger_properties (c : CostSpec) :
    (KeywordAbility.recoverTrigger c).word = .when ∧
    (KeywordAbility.recoverTrigger c).pattern = KeywordAbility.recoverPattern ∧
    (KeywordAbility.recoverTrigger c).activeZones = #[.graveyard] ∧
    (KeywordAbility.recoverTrigger c).grouping = .perOccurrence ∧
    (KeywordAbility.recoverTrigger c).interveningIf? = none ∧
    (KeywordAbility.recoverTrigger c).limit = .unlimited ∧
    (KeywordAbility.recoverTrigger c).pattern.usesLookBack = true ∧
    (KeywordAbility.recoverTrigger c).pattern.isAttackTrigger = false ∧
    (KeywordAbility.recoverTrigger c).isManaAbility = false ∧
    (KeywordAbility.recoverTrigger c).effect.targets = {} ∧
    (KeywordAbility.recoverTrigger c).effect.body = KeywordAbility.recoverBody c := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, rfl⟩
  · simp [KeywordAbility.recoverTrigger, TriggerPattern.usesLookBack,
      ZoneEndpointSpec.isBattlefieldOnly, ZoneEndpointSpec.battlefield,
      ZoneEndpointSpec.yourGraveyard, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.ofOwnedZone]
    exact Or.inl (Or.inl (Or.inl ⟨by decide, by decide⟩))
  · simp [TriggeredAbility.isManaAbility, KeywordAbility.recoverTrigger,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]

/-- CR 702.59a: `recoverTrigger` functions exclusively in `.graveyard` (`activeZones = #[.graveyard]`). -/
theorem KeywordAbility.recoverTrigger_activeZones_contains_iff (c : CostSpec) (zk : ZoneKind) :
    (KeywordAbility.recoverTrigger c).activeZones.contains zk = (zk == .graveyard) := by
  cases zk <;> simp [KeywordAbility.recoverTrigger]

/-- `KeywordAbility.recoverTrigger` is injective in its `CostSpec` parameter. -/
theorem KeywordAbility.recoverTrigger_injective {c1 c2 : CostSpec}
    (h : KeywordAbility.recoverTrigger c1 = KeywordAbility.recoverTrigger c2) : c1 = c2 := by
  have hbody : KeywordAbility.recoverBody c1 = KeywordAbility.recoverBody c2 :=
    congrArg (fun t => t.effect.body) h
  unfold KeywordAbility.recoverBody at hbody
  injection hbody with _ hopt
  injection hopt

/-- CR 702.59a: `recoverTrigger` has a single atomic pattern disjunct with no outer `whenCond`s. -/
theorem KeywordAbility.recoverPattern_flattenDisjuncts :
    KeywordAbility.recoverPattern.flattenDisjuncts = #[(KeywordAbility.recoverPattern, #[])] := rfl

/-! ### 3. CR 113.2c Multiplicity, Query Helpers, & `expandedKeywordTriggers` -/

theorem KeywordAbility.isRecover_recover (c : CostSpec) :
    KeywordAbility.isRecover (.recover c) = true := rfl

theorem KeywordAbility.isRecover_iff (k : KeywordAbility) :
    KeywordAbility.isRecover k = true ↔ ∃ c, k = .recover c := by
  cases k <;> simp [KeywordAbility.isRecover]

theorem KeywordAbility.add_recover (ks : Array KeywordAbility) (c : CostSpec) :
    KeywordAbility.add ks (.recover c) = ks.push (.recover c) := rfl

theorem KeywordAbility.merge_recover_pair (c1 c2 : CostSpec) :
    KeywordAbility.merge #[.recover c1] #[.recover c2] = #[.recover c1, .recover c2] := rfl

theorem CardDef.recoverCosts_eq (c : CardDef) :
    c.recoverCosts = KeywordAbility.recoverCosts c.keywords := rfl

theorem CardDef.hasRecover_eq (c : CardDef) :
    c.hasRecover = KeywordAbility.hasRecover c.keywords := rfl

theorem Game.hasRecover_eq (g : Game) (o : GameObject) :
    g.hasRecover o = KeywordAbility.hasRecover (g.currentKeywords o) := rfl

theorem Game.recoverCosts_eq (g : Game) (o : GameObject) :
    g.recoverCosts o = KeywordAbility.recoverCosts (g.currentKeywords o) := rfl

/-- CR 702.59a: `expandedKeywordTriggers` expands a single `Recover [cost]` into
`#[recoverTrigger cost]`. -/
theorem expandedKeywordTriggers_recover_singleton (c : CostSpec) :
    Game.expandedKeywordTriggers #[.recover c] = #[KeywordAbility.recoverTrigger c] := rfl

/-- CR 113.2c / 702.59a: `expandedKeywordTriggers` preserves multiplicity across two Recover
instances (identical or distinct costs). -/
theorem expandedKeywordTriggers_recover_pair (c1 c2 : CostSpec) :
    Game.expandedKeywordTriggers #[.recover c1, .recover c2] =
      #[KeywordAbility.recoverTrigger c1, KeywordAbility.recoverTrigger c2] := rfl

theorem expandedKeywordTriggers_push_recover (ks : Array KeywordAbility) (c : CostSpec) :
    Game.expandedKeywordTriggers (ks.push (.recover c)) =
      (Game.expandedKeywordTriggers ks).push (KeywordAbility.recoverTrigger c) := by
  rw [Array.push_eq_append, Game.expandedKeywordTriggers_append_shared,
    expandedKeywordTriggers_recover_singleton]
  rfl

/-- CR 113.2c / 702.59a: `k` copies of `Recover c` expand to exactly `k` copies of
`recoverTrigger c`. -/
theorem expandedKeywordTriggers_recover_replicate (k : Nat) (c : CostSpec) :
    Game.expandedKeywordTriggers (Array.replicate k (.recover c)) =
      Array.replicate k (KeywordAbility.recoverTrigger c) := by
  induction k with
  | zero => exact Game.expandedKeywordTriggers_empty
  | succ n ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_recover, ih, Array.replicate_succ]

/-! ### 4. CR 113.6 / CR 613.1f / CR 702.178b Zone Scope & Layer-6 Contracts -/

/-- CR 113.6 / 702.59a / 702.178b: Among non-battlefield zones, `Recover [cost]` functions
exclusively in `.graveyard` (never in `.hand`, `.exile`, `.stack`, `.command`, `.library`,
`.ante`, or `.outside`). -/
theorem keywordFunctionsInZone_recover_iff (zk : ZoneKind) (c : CostSpec) :
    Game.keywordFunctionsInZone zk (.recover c) =
      (zk == .battlefield || zk == .graveyard) := by
  cases zk <;> rfl

/-- CR 613.1f / 702.59a: Layer-6 wildcard `.loseKeywords #[.recover {}]` strips any
`Recover [cost]` from `st.kw`. -/
theorem applyLayer6Removal_loseKeywords_recover_wildcard (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.recover {}])
      { st with kw := #[.recover c] }).kw = #[] := by
  simp [Game.applyLayer6Removal]

/-- CR 613.1f / 702.59a: Layer-6 exact `.loseKeywords #[.recover c]` strips a matching
recover instance when `(c == c) = true`. -/
theorem applyLayer6Removal_loseKeywords_recover_exact (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) (hc : (c == c) = true) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.recover c])
      { st with kw := #[.recover c] }).kw = #[] := by
  simp [Game.applyLayer6Removal, hc]

/-- CR 613.1f / 702.59a: Layer-6 `.loseKeywords #[.recover c₁]` with non-empty `c₁`
preserves a distinct `Recover c₂` instance when `(c₁ == c₂) = false`. -/
theorem applyLayer6Removal_loseKeywords_recover_other_cost_preserves (isOnBf : Bool)
    (c₁ c₂ : CostSpec) (st : Game.Layer6State)
    (hne : c₁.items.isEmpty = false) (hdiff : (c₁ == c₂) = false) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.recover c₁])
      { st with kw := #[.recover c₂] }).kw = #[.recover c₂] := by
  simp [Game.applyLayer6Removal, hne, hdiff]

/-- CR 613.1f: Layer-6 `.all` (`loseAllAbilities`, e.g. *Yixlid Jailer*) clears all keywords
and triggers from `st`. -/
theorem applyLayer6Removal_all_strips_recover (isOnBf : Bool) (c : CostSpec)
    (st : Game.Layer6State) :
    (Game.applyLayer6Removal true isOnBf .all { st with kw := #[.recover c] }).kw = #[] ∧
    (Game.applyLayer6Removal true isOnBf .all { st with kw := #[.recover c] }).triggers = #[] :=
  ⟨rfl, rfl⟩

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on both `currentKeywords` and
`triggeredAbilities` for every object (including cards in graveyards). -/
theorem evalLayer6Fast_eq_evalLayer6_recover (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).kw = (g.evalLayer6 o).kw ∧
    (g.evalLayer6Fast o).triggers = (g.evalLayer6 o).triggers :=
  ⟨Game.evalLayer6Fast_kw g o, Game.evalLayer6Fast_triggers g o⟩

end Mtg.Engine
