import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Deck
import Mtg.Engine.Game.Casting

/-!
# CR 702.119 Emerge Contracts (`Mtg.Engine.Proofs.RulesEmerge`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 702.119a–c** (Emerge and
Emerge from `[quality]`), **CR 118.9a** (alternative-cost exclusivity), **CR 612.2 / 613.1c**
(Layer-3 text-change functoriality across both cost and `[quality]` filter), **CR 613.1f**
(Layer-6 wildcard, quality-scoped, and exact keyword removal), **CR 113.6 / 702.178b**
(castable-zone scope), **CR 102.3 / 109.5 / 810.5** (controller isolation from opponents and
Two-Headed Giant teammates), and **CR 903.4** (Commander color identity):

- **AST, `AstTransform`, Layer-3 `HasTextChange`, Zone Scope, Layer-6 Removal, & Color Identity**:
  - `emerge_applyTextChanges`, `emerge_applyTextChanges_empty`
  - `mapKeywordAbility_emerge`, `mapStaticPlayRule_grantEmerge`
  - `emergePaid_objRef`, `emergePaid_mapObjRef`
  - `emergeOption_sacrificePred_none`, `emergeOption_sacrificePred_some`
  - `emerge_not_cumulative`, `merge_emerge_dedup`, `merge_emerge_distinct_quality_preserved`
  - `keywordFunctionsInZone_emerge_iff`
  - `applyLayer6Removal_loseKeywords_emerge_wildcard`,
    `applyLayer6Removal_loseKeywords_emerge_quality_wildcard`,
    `applyLayer6Removal_loseKeywords_emerge_exact`,
    `applyLayer6Removal_loseKeywords_emerge_other_cost_preserves`,
    `applyLayer6Removal_loseKeywords_emerge_other_quality_preserves`
  - `keywordColors_emerge`
- **CR 702.119a–b Option Deduplication & Event Tracking (`spellEmergeOptions`, `castForEmerge`)**:
  - `castForEmerge_empty`
  - `spellEmergeOptions_empty`, `spellEmergeOptions_dedup_pair`,
    `spellEmergeOptions_distinct_qualities`
- **CR 702.119a–c Sacrifice Eligibility Contracts (`eligibleEmergeSacrifices`)**:
  - `eligibleEmergeSacrifices_empty_battlefield`
  - `eligibleEmergeSacrifices_mem_ne_self`
  - `eligibleEmergeSacrifices_mem_canSacrifice`
  - `eligibleEmergeSacrifices_mem_controlled`
  - `eligibleEmergeSacrifices_none_mem_isCreature`
  - `eligibleEmergeSacrifices_some_mem_pred`
- **CR 702.119a–b / CR 118.9a Proposal & Alternative-Cost Exclusivity Contracts**:
  - `proposalCanChooseEmerge_of_chosenAltCast`
  - `proposalCanChooseEmerge_of_forcedWithoutManaCost`
  - `proposalCanChooseEmerge_of_announced`
  - `proposalCanChooseEmerge_of_flashback`
  - `proposalCanChooseEmerge_of_harmonize`
  - `proposalCanChooseEmerge_of_sneak`
  - `proposalCanChooseEmerge_of_empty_battlefield`
-/

namespace Mtg.Engine

/-! ### AST, `AstTransform`, Layer-3 `HasTextChange`, Zone Scope, Layer-6 Removal, & Color Identity -/

theorem emerge_applyTextChanges (tcs : Array TextChange) (c : CostSpec)
    (q? : Option ObjectPred) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.emerge c q?) =
      KeywordAbility.emerge (HasTextChange.applyTextChanges tcs c)
        (q?.map (HasTextChange.applyTextChanges tcs)) := by
  change (if tcs.isEmpty then KeywordAbility.emerge c q?
          else KeywordAbility.emerge (HasTextChange.applyTextChanges tcs c)
            (q?.map (HasTextChange.applyTextChanges tcs))) = _
  split
  · rename_i hemp
    cases q? with
    | none => simp [HasTextChange.applyTextChanges, hemp]
    | some p =>
      have hp : HasTextChange.applyTextChanges tcs p = p := by
        change (if tcs.isEmpty then p else _) = p
        simp [hemp]
      simp [HasTextChange.applyTextChanges, hemp]
  · rfl

theorem emerge_applyTextChanges_empty (c : CostSpec) (q? : Option ObjectPred) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.emerge c q?) =
      KeywordAbility.emerge c q? := rfl

theorem mapKeywordAbility_emerge (tr : AstTransform) (c : CostSpec)
    (q? : Option ObjectPred) :
    tr.mapKeywordAbility (.emerge c q?) =
      .emerge (tr.mapCostSpec c) (q?.map tr.expr.mapObjectPred) := rfl

theorem mapStaticPlayRule_grantEmerge (tr : AstTransform) (w : PlayerFilter)
    (p : ObjectPred) (q? : Option ObjectPred) (cs? : Option CostSpec) :
    tr.mapStaticPlayRule (.grantEmerge w p q? cs?) =
      .grantEmerge (tr.expr.mapPlayerFilter w) (tr.expr.mapObjectPred p)
        (q?.map tr.expr.mapObjectPred) (cs?.map tr.mapCostSpec) := rfl

theorem emergePaid_objRef (obj : ObjectRef) :
    (CastContextPred.emergePaid obj).objRef = obj := rfl

theorem emergePaid_mapObjRef (f : ObjectRef → ObjectRef) (obj : ObjectRef) :
    (CastContextPred.emergePaid obj).mapObjRef f = .emergePaid (f obj) := rfl

theorem emergeOption_sacrificePred_none (c : CostSpec) :
    ({ cost := c, fromQuality? := none } : EmergeOption).sacrificePred =
      .hasType .creature := rfl

theorem emergeOption_sacrificePred_some (c : CostSpec) (pred : ObjectPred) :
    ({ cost := c, fromQuality? := some pred } : EmergeOption).sacrificePred =
      pred := rfl

theorem emerge_not_cumulative (c : CostSpec) (q? : Option ObjectPred) :
    (KeywordAbility.emerge c q?).isCumulative = false := rfl

theorem merge_emerge_dedup (c : CostSpec) (q? : Option ObjectPred)
    (hbeq : (KeywordAbility.emerge c q? == KeywordAbility.emerge c q?) = true) :
    KeywordAbility.merge #[.emerge c q?] #[.emerge c q?] = #[.emerge c q?] := by
  have hmem : (#[KeywordAbility.emerge c q?]).contains (.emerge c q?) = true := by
    simp [Array.contains, hbeq]
  simp [KeywordAbility.merge, KeywordAbility.add, KeywordAbility.isCumulative, hmem]

/-- CR 702.119a–b: `Emerge [cost]` and `Emerge from [quality] [cost]` with the same `CostSpec`
remain distinct keyword entries under `KeywordAbility.merge`. -/
theorem merge_emerge_distinct_quality_preserved (c : CostSpec) (pred : ObjectPred) :
    KeywordAbility.merge #[.emerge c none] #[.emerge c (some pred)] =
      #[.emerge c none, .emerge c (some pred)] := by
  have hne : (KeywordAbility.emerge c (some pred) == KeywordAbility.emerge c none) = false := by
    change (c == c && (some pred == none)) = false
    simp
  have hmem : (#[KeywordAbility.emerge c none]).contains (.emerge c (some pred)) = false := by
    simp [Array.contains, hne]
  simp [KeywordAbility.merge, KeywordAbility.add, KeywordAbility.isCumulative, hmem]

/-- CR 113.6 / 702.119a–b / 702.178b: `Emerge [cost]` and `Emerge from [quality] [cost]`
function in battlefield and all castable zones (`.hand`, `.graveyard`, `.exile`, `.command`,
`.library`, `.stack`), and never in `.ante` or `.outside`. -/
theorem keywordFunctionsInZone_emerge_iff (zk : ZoneKind) (c : CostSpec)
    (q? : Option ObjectPred) :
    Game.keywordFunctionsInZone zk (.emerge c q?) =
      (zk == .battlefield || Game.isCastableZoneKind zk) := by
  cases zk <;> rfl

/-- CR 613.1f / 702.119a–b: Layer-6 wildcard `.loseKeywords #[.emerge {} none]` strips both
`Emerge [cost]` and `Emerge from [quality] [cost]` from `st.kw`. -/
theorem applyLayer6Removal_loseKeywords_emerge_wildcard (isOnBf : Bool) (c : CostSpec)
    (q? : Option ObjectPred) (st : Game.Layer6State) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.emerge {} none])
      { st with kw := #[.emerge c q?] }).kw = #[] := by
  simp [Game.applyLayer6Removal]

/-- CR 613.1f / 702.119b: Layer-6 quality-scoped `.loseKeywords #[.emerge {} (some q)]`
strips `Emerge from [q] [cost]` when `(q == q) = true`. -/
theorem applyLayer6Removal_loseKeywords_emerge_quality_wildcard (isOnBf : Bool)
    (c : CostSpec) (q : ObjectPred) (st : Game.Layer6State)
    (hq : (q == q) = true) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.emerge {} (some q)])
      { st with kw := #[.emerge c (some q)] }).kw = #[] := by
  have hopt : ((some q : Option ObjectPred) == some q) = true := by
    change (q == q) = true
    exact hq
  simp [Game.applyLayer6Removal, hopt]

/-- CR 613.1f / 702.119a–b: Layer-6 exact `.loseKeywords #[.emerge c q?]` strips a matching
emerge instance when `(q? == q?) = true` and `(c == c) = true`. -/
theorem applyLayer6Removal_loseKeywords_emerge_exact (isOnBf : Bool) (c : CostSpec)
    (q? : Option ObjectPred) (st : Game.Layer6State)
    (hq : (q? == q?) = true) (hc : (c == c) = true) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.emerge c q?])
      { st with kw := #[.emerge c q?] }).kw = #[] := by
  simp [Game.applyLayer6Removal, hq, hc]

/-- CR 613.1f / 702.119a–b: Layer-6 `.loseKeywords #[.emerge c₁ q?]` with non-empty `c₁`
preserves a distinct `Emerge c₂ q?` instance when `(c₁ == c₂) = false`. -/
theorem applyLayer6Removal_loseKeywords_emerge_other_cost_preserves (isOnBf : Bool)
    (c₁ c₂ : CostSpec) (q? : Option ObjectPred) (st : Game.Layer6State)
    (hne : c₁.items.isEmpty = false) (hdiff : (c₁ == c₂) = false) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.emerge c₁ q?])
      { st with kw := #[.emerge c₂ q?] }).kw = #[.emerge c₂ q?] := by
  simp [Game.applyLayer6Removal, hne, hdiff]

/-- CR 613.1f / 702.119b: Layer-6 `.loseKeywords #[.emerge c₁ (some q₁)]` preserves an
emerge instance with a different quality `q₂?` when `(some q₁ == q₂?) = false`. -/
theorem applyLayer6Removal_loseKeywords_emerge_other_quality_preserves (isOnBf : Bool)
    (c₁ c₂ : CostSpec) (q₁ : ObjectPred) (q₂? : Option ObjectPred) (st : Game.Layer6State)
    (hqdiff : ((some q₁ : Option ObjectPred) == q₂?) = false) :
    (Game.applyLayer6Removal true isOnBf (.loseKeywords #[.emerge c₁ (some q₁)])
      { st with kw := #[.emerge c₂ q₂?] }).kw = #[.emerge c₂ q₂?] := by
  simp [Game.applyLayer6Removal, hqdiff]

/-- CR 903.4: Mana symbols inside `Emerge [cost]` and `Emerge from [quality] [cost]`
contribute to Commander color identity via `keywordColors`. -/
theorem keywordColors_emerge (c : CostSpec) (q? : Option ObjectPred) :
    keywordColors (.emerge c q?) = costSpecColors c := rfl

/-! ### CR 702.119a–b Option Deduplication & Cast History Contracts -/

theorem castForEmerge_empty (spell : ObjectId) :
    GameEvent.castForEmerge #[] spell = false := by
  simp [GameEvent.castForEmerge]

theorem spellEmergeOptions_empty (c : CardDef) (h : c.keywords = #[]) :
    Game.spellEmergeOptions c = #[] := by
  simp [Game.spellEmergeOptions, h]

theorem spellEmergeOptions_dedup_pair (c : CardDef) (cs : CostSpec) (q? : Option ObjectPred)
    (h : c.keywords = #[.emerge cs q?, .emerge cs q?])
    (hbeq : (({ cost := cs, fromQuality? := q? } : EmergeOption) ==
      { cost := cs, fromQuality? := q? }) = true) :
    Game.spellEmergeOptions c = #[{ cost := cs, fromQuality? := q? }] := by
  have hmem : (#[({ cost := cs, fromQuality? := q? } : EmergeOption)]).contains
      { cost := cs, fromQuality? := q? } = true := by
    simp [Array.contains, hbeq]
  simp [Game.spellEmergeOptions, h, hmem]

/-- CR 702.119a–b: `Emerge [cost]` and `Emerge from [quality] [cost]` with identical `CostSpec`
stay distinct options in `spellEmergeOptions`. -/
theorem spellEmergeOptions_distinct_qualities (c : CardDef) (cs : CostSpec) (pred : ObjectPred)
    (h : c.keywords = #[.emerge cs none, .emerge cs (some pred)]) :
    Game.spellEmergeOptions c =
      #[{ cost := cs, fromQuality? := none }, { cost := cs, fromQuality? := some pred }] := by
  have hne : (({ cost := cs, fromQuality? := some pred } : EmergeOption) ==
      { cost := cs, fromQuality? := none }) = false := by
    change (cs == cs && (some pred == none)) = false
    simp
  have hmem : (#[({ cost := cs, fromQuality? := none } : EmergeOption)]).contains
      { cost := cs, fromQuality? := some pred } = false := by
    simp [Array.contains, hne]
  simp [Game.spellEmergeOptions, h, hmem]

/-! ### CR 702.119a–c Sacrifice Eligibility & Proposal Contracts -/

namespace Game

theorem eligibleEmergeSacrifices_empty_battlefield (g : Game) (caster : PlayerId)
    (spellId : ObjectId) (q? : Option ObjectPred)
    (hbf : g.battlefield = #[]) :
    g.eligibleEmergeSacrifices caster spellId q? = #[] := by
  cases q? with
  | none =>
    rw [eligibleEmergeSacrifices, creaturesControlledBy, permanentsOf, hbf]
    rfl
  | some pred =>
    rw [eligibleEmergeSacrifices, permanentsOf, hbf]
    rfl

private theorem objectId_bne_eq_true_iff (a b : ObjectId) :
    (a != b) = true ↔ a ≠ b := by
  cases a with | mk x =>
  cases b with | mk y =>
  change (!(x == y)) = true ↔ ObjectId.mk x ≠ ObjectId.mk y
  simp

private theorem mem_array_filter {α : Type} {xs : Array α} {p : α → Bool} {x : α}
    (hx : x ∈ xs.filter p) : x ∈ xs ∧ p x = true := by
  have hl : x ∈ (xs.filter p).toList := Array.mem_toList_iff.mpr hx
  rw [Array.toList_filter, List.mem_filter] at hl
  exact ⟨Array.mem_toList_iff.mp hl.1, hl.2⟩

/-- CR 702.119a–c: No permanent returned by `eligibleEmergeSacrifices` is the spell itself. -/
theorem eligibleEmergeSacrifices_mem_ne_self (g : Game) (caster : PlayerId)
    (spellId : ObjectId) (q? : Option ObjectPred) (perm : GameObject)
    (hmem : perm ∈ g.eligibleEmergeSacrifices caster spellId q?) :
    perm.id ≠ spellId := by
  cases q? with
  | none =>
    simp only [eligibleEmergeSacrifices] at hmem
    have hpred := (mem_array_filter hmem).2
    simp only [Bool.and_eq_true] at hpred
    exact (objectId_bne_eq_true_iff perm.id spellId).mp hpred.1
  | some pred =>
    simp only [eligibleEmergeSacrifices] at hmem
    have hpred := (mem_array_filter hmem).2
    simp only [Bool.and_eq_true] at hpred
    exact (objectId_bne_eq_true_iff perm.id spellId).mp hpred.1.1

/-- CR 702.119a–c / CR 101.2: Every permanent returned by `eligibleEmergeSacrifices`
can legally be sacrificed by `caster`. -/
theorem eligibleEmergeSacrifices_mem_canSacrifice (g : Game) (caster : PlayerId)
    (spellId : ObjectId) (q? : Option ObjectPred) (perm : GameObject)
    (hmem : perm ∈ g.eligibleEmergeSacrifices caster spellId q?) :
    g.cantSacrificeObject caster perm = false := by
  cases q? with
  | none =>
    simp only [eligibleEmergeSacrifices] at hmem
    have hpred := (mem_array_filter hmem).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
    exact hpred.2
  | some pred =>
    simp only [eligibleEmergeSacrifices] at hmem
    have hpred := (mem_array_filter hmem).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
    exact hpred.1.2

/-- CR 702.119a–b / CR 102.3 / CR 109.5 / CR 810.5: Every permanent returned by
`eligibleEmergeSacrifices` is a phased-in battlefield permanent controlled by `caster`
(never an opponent's or Two-Headed Giant teammate's permanent). -/
theorem eligibleEmergeSacrifices_mem_controlled (g : Game) (caster : PlayerId)
    (spellId : ObjectId) (q? : Option ObjectPred) (perm : GameObject)
    (hmem : perm ∈ g.eligibleEmergeSacrifices caster spellId q?) :
    perm ∈ g.battlefield ∧ g.controlledBy perm caster = true := by
  cases q? with
  | none =>
    simp only [eligibleEmergeSacrifices, creaturesControlledBy, permanentsOf] at hmem
    have h1 := (mem_array_filter hmem).1
    have h2 := (mem_array_filter h1).1
    exact mem_array_filter h2
  | some pred =>
    simp only [eligibleEmergeSacrifices, permanentsOf] at hmem
    have h1 := (mem_array_filter hmem).1
    exact mem_array_filter h1

/-- CR 702.119a: For bare `Emerge [cost]` (`fromQuality? = none`), every eligible
sacrifice permanent is a creature (`g.isCreature perm = true`). -/
theorem eligibleEmergeSacrifices_none_mem_isCreature (g : Game) (caster : PlayerId)
    (spellId : ObjectId) (perm : GameObject)
    (hmem : perm ∈ g.eligibleEmergeSacrifices caster spellId none) :
    g.isCreature perm = true := by
  simp only [eligibleEmergeSacrifices, creaturesControlledBy] at hmem
  have h1 := (mem_array_filter hmem).1
  exact (mem_array_filter h1).2

/-- CR 702.119b: For `Emerge from [quality] [cost]` (`fromQuality? = some pred`),
every eligible sacrifice permanent satisfies `pred` under Layer 4–7 evaluation. -/
theorem eligibleEmergeSacrifices_some_mem_pred (g : Game) (caster : PlayerId)
    (spellId : ObjectId) (pred : ObjectPred) (perm : GameObject)
    (hmem : perm ∈ g.eligibleEmergeSacrifices caster spellId (some pred)) :
    EvalExpr.evalObjectPred g { controller := caster, sourceId := some spellId }
      (.live perm) pred = true := by
  simp only [eligibleEmergeSacrifices] at hmem
  have hpred := (mem_array_filter hmem).2
  simp only [Bool.and_eq_true] at hpred
  exact hpred.2

theorem proposalCanChooseEmerge_of_chosenAltCast (g : Game) (prop : ProposedSpell)
    (alt : AlternativeCastChoice) (h : prop.chosenAltCast = some alt) :
    g.proposalCanChooseEmerge prop = false := by
  simp [proposalCanChooseEmerge, h]

theorem proposalCanChooseEmerge_of_forcedWithoutManaCost (g : Game) (prop : ProposedSpell)
    (h : g.isForcedWithoutManaCostProposal prop = true) :
    g.proposalCanChooseEmerge prop = false := by
  simp [proposalCanChooseEmerge, h]

theorem proposalCanChooseEmerge_of_announced (g : Game) (prop : ProposedSpell)
    (h : prop.emergeAnnounced = true) :
    g.proposalCanChooseEmerge prop = false := by
  simp [proposalCanChooseEmerge, h]

theorem proposalCanChooseEmerge_of_flashback (g : Game) (prop : ProposedSpell)
    (h : GameEvent.castWithFlashback g.events prop.spellId = true) :
    g.proposalCanChooseEmerge prop = false := by
  simp [proposalCanChooseEmerge, h]

theorem proposalCanChooseEmerge_of_harmonize (g : Game) (prop : ProposedSpell)
    (h : GameEvent.castWithHarmonize g.events prop.spellId = true) :
    g.proposalCanChooseEmerge prop = false := by
  simp [proposalCanChooseEmerge, h]

theorem proposalCanChooseEmerge_of_sneak (g : Game) (prop : ProposedSpell)
    (atk : ObjectId) (h : prop.sneakAttacker = some atk) :
    g.proposalCanChooseEmerge prop = false := by
  simp [proposalCanChooseEmerge, h]

/-- CR 702.119a–b: When no permanents exist on the battlefield, no emerge option is payable
and `proposalCanChooseEmerge` is `false`. -/
theorem proposalCanChooseEmerge_of_empty_battlefield (g : Game) (prop : ProposedSpell)
    (hbf : g.battlefield = #[]) :
    g.proposalCanChooseEmerge prop = false := by
  unfold proposalCanChooseEmerge
  cases hfind : g.findObject? prop.spellId with
  | none => simp
  | some spell =>
    have hempty : g.proposalEmergeOptions prop spell (g.baseCard spell) = #[] := by
      unfold proposalEmergeOptions
      let p : EmergeOption → Bool := fun opt =>
        !(g.eligibleEmergeSacrifices prop.caster prop.spellId opt.fromQuality?).isEmpty &&
          ((g.proposalAltCleanPerm? prop
              { g.baseCard spell with
                manaCost := g.entwineExtraMana prop opt.cost (chosenX? := spell.chosenX) }).isSome &&
            g.canPayStaticAltCostNonMana prop.caster prop.spellId opt.cost)
      have hfilt : ∀ opt : EmergeOption, p opt = false := by
        intro opt
        dsimp only [p]
        rw [eligibleEmergeSacrifices_empty_battlefield g prop.caster prop.spellId opt.fromQuality? hbf]
        rfl
      apply Array.eq_empty_of_size_eq_zero
      rw [← Array.length_toList, Array.toList_filter]
      have hnil : (spellEmergeOptions { g.baseCard spell with keywords := g.proposedSpellKeywords prop spell }).toList.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro opt _
        simp [hfilt opt]
      rw [hnil]
      rfl
    simp [hempty]

end Game

end Mtg.Engine
