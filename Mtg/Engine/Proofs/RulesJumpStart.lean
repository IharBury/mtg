import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Casting
import Mtg.Engine.Proofs.RulesJumpStartLayer6

/-!
# CR 702.133 Jump-Start Rule Proofs (`Mtg.Engine.Proofs.RulesJumpStart`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 702.133 (Jump-start)**
(sole subrule **CR 702.133a**):

- Re-exports `Mtg.Engine.Proofs.RulesJumpStartLayer6` (AST, canonical name `"jump-start"`,
  parsing, tag matching, `CastContextPred.jumpStartPaid`, `KeywordAbility.expand`, Layer-3
  text-change invariance, non-cumulative deduplication, CR 122.1b counter absence,
  CR 702.133a / 702.178b graveyard+stack zone scope, Layer-6 evaluation, LKI, and snapshot
  agreement).
- **`AstTransform` & `ReplacementId` identity**:
  - `mapKeywordAbility_jumpStart`, `replacementId_jumpStartExile_self`, and distinctness from
    `.flashbackExile`, `.harmonizeExile`, `.aftermathExile`, and `.beamMeUpExile`.
- **CR 702.133a / 707.10 Cast-History & Leave-Stack Exile Eligibility (`GameEvent.castWithJumpStart`,
  `Game.castViaJumpStart`)**:
  - `GameEvent.castWithJumpStart_copy_false`, `castWithJumpStart_empty_events`,
    `castWithJumpStart_of_announced`
  - `Game.castViaJumpStart_iff`, `castViaJumpStart_copy_false`, `castViaJumpStart_empty_events`
- **CR 702.133a / 108.2b / 109.5 / 810.5 Graveyard Eligibility & Instant/Sorcery Resulting-Spell
  Gate (`Game.hasJumpStartInGraveyardForFace`, `Game.canCastWithJumpStart`)**:
  - `hasJumpStartInGraveyardForFace_false_of_not_graveyard`, `false_of_not_owner`,
    `false_of_not_discardable`, `false_of_not_instantOrSorcery`, and `of_hasJumpStart`
  - `canCastWithJumpStart_false_of_empty_hand`, `false_of_not_instantOrSorcery`,
    `false_of_not_owner_graveyard`, and `iff_of_no_mandatory_discard`
- **CR 601.2h / 702.133a Proposal State & Simultaneous Discard-Cost Payability
  (`ProposedSpell.applyChange`, `Game.proposalDiscardPayable`)**:
  - `proposedSpell_applyChange_needsJumpStartDiscard` and
    `proposedSpell_applyChange_needsDiscardCard_preserves_jumpStart`
  - `proposalDiscardPayable_false_false`, `proposalDiscardPayable_jumpStart_only_iff`,
    `proposalDiscardPayable_both_iff`, and `proposalDiscardPayable_both_false_of_lt_two`
- **CR 601.2b `Game.legalGraveyardCastOptions` Separation**:
  - `legalGraveyardCastOptions_empty_of_not_owner_graveyard`,
    `legalGraveyardCastOptions_jumpStart_mem_iff`,
    `legalGraveyardCastOptions_jumpStart_not_mem_of_empty_hand`, and
    `legalGraveyardCastOptions_jumpStart_not_mem_of_non_instantOrSorcery`.
-/

namespace Mtg.Engine

private theorem objectId_beq_refl_js (id : ObjectId) : (id == id) = true := by
  cases id with
  | mk n => exact Nat.beq_refl n

private theorem playerId_beq_iff_js (a b : PlayerId) : (a == b) = true ↔ a = b := by
  cases a with | mk x =>
  cases b with | mk y =>
    change (x == y) = true ↔ PlayerId.mk x = PlayerId.mk y
    simp

private theorem playerId_bne_iff_js (a b : PlayerId) : (a != b) = true ↔ a ≠ b := by
  unfold bne
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr (playerId_beq_iff_js a b)

private theorem zone_beq_iff_js (a b : Zone) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
    | (rename_i x y
       change (x == y) = true ↔ _
       rw [playerId_beq_iff_js]
       exact ⟨fun h => by subst h; rfl, fun h => by injection h⟩)

private theorem zone_bne_iff_js (a b : Zone) : (a != b) = true ↔ a ≠ b := by
  unfold bne
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr (zone_beq_iff_js a b)

private theorem zone_bne_self_js (z : Zone) : (z != z) = false := by
  unfold bne
  rw [Bool.not_eq_false', (zone_beq_iff_js z z).mpr rfl]

private theorem playerId_bne_self_js (p : PlayerId) : (p != p) = false := by
  unfold bne
  rw [Bool.not_eq_false', (playerId_beq_iff_js p p).mpr rfl]

/-! ### 1. `AstTransform` & `ReplacementId` Identity -/

/-- CR 702.133a: `AstTransform.mapKeywordAbility` leaves `Keyword.jumpStart` unchanged. -/
theorem mapKeywordAbility_jumpStart (tr : AstTransform) :
    tr.mapKeywordAbility Keyword.jumpStart = Keyword.jumpStart := rfl

/-- CR 702.133a / 616.1e: Reflexive `ReplacementId` equality for `.jumpStartExile`. -/
theorem replacementId_jumpStartExile_self (id : ObjectId) :
    (({ kind := .jumpStartExile, object := some id } : ReplacementId) ==
      { kind := .jumpStartExile, object := some id }) = true := by
  cases id with
  | mk n =>
    change (true && (n == n) && true) = true
    simp

/-- CR 702.133a / 616.1e: `.jumpStartExile` is distinct from the other stack-leave exile
replacement kinds (`.flashbackExile`, `.harmonizeExile`, `.aftermathExile`, `.beamMeUpExile`). -/
theorem replacementEffectKind_jumpStartExile_distinct :
    ReplacementEffectKind.jumpStartExile ≠ .flashbackExile ∧
    ReplacementEffectKind.jumpStartExile ≠ .harmonizeExile ∧
    ReplacementEffectKind.jumpStartExile ≠ .aftermathExile ∧
    ReplacementEffectKind.jumpStartExile ≠ .beamMeUpExile := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-! ### 2. CR 702.133a / 707.10 — Cast-History & Leave-Stack Exile Eligibility -/

namespace GameEvent

/-- CR 702.133a / 707.10: A copy of a spell (`isCopy = true`) was never cast using jump-start. -/
theorem castWithJumpStart_copy_false (events : Array GameEvent) (spell : ObjectId) :
    castWithJumpStart events spell true = false := by
  simp [castWithJumpStart]

/-- CR 702.133a: With an empty event log, no spell was cast using jump-start. -/
theorem castWithJumpStart_empty_events (spell : ObjectId) (isCopy : Bool) :
    castWithJumpStart #[] spell isCopy = false := by
  cases isCopy <;> simp [castWithJumpStart, isUncastStackCopy]

/-- CR 702.133a: An `.announced` event carrying `AdditionalCostChoice.jumpStart` for a non-copy
non-uncast-copy spell makes `castWithJumpStart` return `true`. -/
theorem castWithJumpStart_of_announced (events : Array GameEvent) (spell : ObjectId)
    (modes : Array Nat) (x : Option Nat) (costs : Array AdditionalCostChoice)
    (huncast : isUncastStackCopy events spell = false)
    (hmem : ∃ e ∈ events.toList,
      e.change = .rules (.cast (.announced spell modes x costs)) ∧
        costs.contains .jumpStart = true) :
    castWithJumpStart events spell false = true := by
  unfold castWithJumpStart
  simp only [Bool.false_or, huncast, Bool.false_eq_true, ↓reduceIte]
  rw [Array.any_eq_true]
  rcases hmem with ⟨e, he, hchg, hhas⟩
  have ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp he
  refine ⟨i, by simpa using hi, ?_⟩
  have hget : events[i]'(by simpa using hi) = e := by simpa using heq
  rw [hget, hchg]
  simp [hhas, objectId_beq_refl_js]

end GameEvent

namespace Game

/-- CR 702.133a / 707.10: Exact biconditional for `Game.castViaJumpStart`: `o` is a non-copy
spell cast using its jump-start ability. -/
theorem castViaJumpStart_iff (g : Game) (o : GameObject) :
    g.castViaJumpStart o = true ↔
      o.isCopy = false ∧ GameEvent.castWithJumpStart g.events o.id false = true := by
  unfold castViaJumpStart
  cases hcp : o.isCopy <;> simp

/-- CR 702.133a / 707.10: Stack copies never trigger the jump-start leave-stack exile
replacement. -/
theorem castViaJumpStart_copy_false (g : Game) (o : GameObject) (hcopy : o.isCopy = true) :
    g.castViaJumpStart o = false := by
  simp [castViaJumpStart, hcopy]

/-- CR 702.133a: With an empty event log (e.g. a spell cast from hand without jump-start),
`castViaJumpStart` is `false`. -/
theorem castViaJumpStart_empty_events (g : Game) (o : GameObject) (he : g.events = #[]) :
    g.castViaJumpStart o = false := by
  unfold castViaJumpStart
  rw [he, GameEvent.castWithJumpStart_empty_events]
  simp

/-! ### 3. CR 702.133a / 108.2b / 109.5 / 810.5 — Graveyard & Instant/Sorcery Gate -/

/-- CR 702.133a: Jump-start cannot be used to cast a card that is not in `p`'s graveyard. -/
theorem hasJumpStartInGraveyardForFace_false_of_not_graveyard (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (hz : o.zone ≠ .graveyard p) :
    g.hasJumpStartInGraveyardForFace p o face = false := by
  unfold hasJumpStartInGraveyardForFace
  have hne : (o.zone != .graveyard p) = true := (zone_bne_iff_js o.zone (.graveyard p)).mpr hz
  simp [hne]

/-- CR 702.133a / 109.5 / 810.5: A player cannot jump-start a card they do not own
(e.g. in an opponent's or Two-Headed Giant teammate's graveyard). -/
theorem hasJumpStartInGraveyardForFace_false_of_not_owner (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (ho : o.owner ≠ p) :
    g.hasJumpStartInGraveyardForFace p o face = false := by
  unfold hasJumpStartInGraveyardForFace
  have hne : (o.owner != p) = true := (playerId_bne_iff_js o.owner p).mpr ho
  simp [hne]

/-- CR 702.133a / 108.2b / 111.6: Tokens and non-card objects cannot be jump-started. -/
theorem hasJumpStartInGraveyardForFace_false_of_not_discardable (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (hnd : isDiscardableCard o = false) :
    g.hasJumpStartInGraveyardForFace p o face = false := by
  unfold hasJumpStartInGraveyardForFace
  simp [hnd]

/-- CR 702.133a: `"if the resulting spell is an instant or sorcery spell"` — any non-instant,
non-sorcery resulting face (creature, artifact, enchantment, planeswalker, battle, or land)
is rejected even if the card has `Keyword.jumpStart`. -/
theorem hasJumpStartInGraveyardForFace_false_of_not_instantOrSorcery (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (hni : face.isInstantOrSorcery = false) :
    g.hasJumpStartInGraveyardForFace p o face = false := by
  unfold hasJumpStartInGraveyardForFace
  simp [hni]

/-- CR 702.133a: Any instant or sorcery face of a card in `p`'s graveyard whose live graveyard
object has `Keyword.jumpStart` in Layer 6 satisfies `hasJumpStartInGraveyardForFace`. -/
theorem hasJumpStartInGraveyardForFace_of_hasJumpStart (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef)
    (hz : o.zone = .graveyard p) (ho : o.owner = p) (hd : isDiscardableCard o = true)
    (hi : face.isInstantOrSorcery = true)
    (hjs : g.hasJumpStart ((g.findObject? o.id).getD o) = true) :
    g.hasJumpStartInGraveyardForFace p o face = true := by
  unfold hasJumpStartInGraveyardForFace
  simp [hz, ho, hd, hi, hjs, zone_bne_self_js, playerId_bne_self_js]

/-- CR 702.133a / 601.2b,h: Jump-start requires discarding a card as an additional cost, so
an empty hand (no discardable hand cards) makes `canCastWithJumpStart` return `false`. -/
theorem canCastWithJumpStart_false_of_empty_hand (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (hempty : (g.discardableHandIds p).isEmpty = true) :
    g.canCastWithJumpStart p o face = false := by
  unfold canCastWithJumpStart
  cases h : g.spellMandatoryDiscardPred? o face with
  | none => simp [hempty]
  | some pred? =>
    have hsz : (g.discardableHandIds p).size = 0 := by
      simpa [Array.isEmpty_iff] using hempty
    simp [hsz]

/-- CR 702.133a: Non-instant/non-sorcery resulting faces can never be cast via jump-start. -/
theorem canCastWithJumpStart_false_of_not_instantOrSorcery (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (hni : face.isInstantOrSorcery = false) :
    g.canCastWithJumpStart p o face = false := by
  unfold canCastWithJumpStart
  rw [hasJumpStartInGraveyardForFace_false_of_not_instantOrSorcery g p o face hni]
  rfl

/-- CR 702.133a / 109.5 / 810.5: Cards not in `p`'s own graveyard cannot be cast via jump-start. -/
theorem canCastWithJumpStart_false_of_not_owner_graveyard (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (hz : o.zone ≠ .graveyard p) :
    g.canCastWithJumpStart p o face = false := by
  unfold canCastWithJumpStart
  rw [hasJumpStartInGraveyardForFace_false_of_not_graveyard g p o face hz]
  rfl

/-- CR 702.133a / 601.2b,h: When `face` has no mandatory single-card discard additional cost of
its own, `canCastWithJumpStart` holds iff `hasJumpStartInGraveyardForFace` holds and `p` has
at least one discardable card in hand. -/
theorem canCastWithJumpStart_iff_of_no_mandatory_discard (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (hmd : g.spellMandatoryDiscardPred? o face = none) :
    g.canCastWithJumpStart p o face = true ↔
      g.hasJumpStartInGraveyardForFace p o face = true ∧
        (g.discardableHandIds p).isEmpty = false := by
  unfold canCastWithJumpStart
  simp [hmd]

/-! ### 4. CR 601.2h / 702.133a — Proposal State & Simultaneous Discard-Cost Payability -/

/-- CR 601.2h / 702.133a: Applying `ProposalChange.needsJumpStartDiscard v` updates
`needsJumpStartDiscard` while preserving `needsDiscardCard`. -/
theorem proposedSpell_applyChange_needsJumpStartDiscard (prop : ProposedSpell) (v : Bool) :
    (prop.applyChange (.needsJumpStartDiscard v)).needsJumpStartDiscard = v ∧
    (prop.applyChange (.needsJumpStartDiscard v)).needsDiscardCard = prop.needsDiscardCard :=
  ⟨rfl, rfl⟩

/-- CR 601.2h / 702.133a: Updating `needsDiscardCard` (e.g. choosing the non-discard branch of
an alternative additional cost) preserves `needsJumpStartDiscard`. -/
theorem proposedSpell_applyChange_needsDiscardCard_preserves_jumpStart
    (prop : ProposedSpell) (v : Bool) :
    (prop.applyChange (.needsDiscardCard v)).needsJumpStartDiscard = prop.needsJumpStartDiscard :=
  rfl

/-- CR 601.2h: When neither `needsDiscardCard` nor `needsJumpStartDiscard` is set,
`proposalDiscardPayable` is unconditionally `true`. -/
theorem proposalDiscardPayable_false_false (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (removedIds : Array ObjectId)
    (h1 : prop.needsDiscardCard = false) (h2 : prop.needsJumpStartDiscard = false) :
    g.proposalDiscardPayable p prop removedIds = true := by
  simp [proposalDiscardPayable, h1, h2]

/-- CR 601.2h / 702.133a: When only `needsJumpStartDiscard` is set, `proposalDiscardPayable`
holds iff at least one unremoved discardable hand card (other than `prop.spellId`) exists. -/
theorem proposalDiscardPayable_jumpStart_only_iff (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (removedIds : Array ObjectId)
    (h1 : prop.needsDiscardCard = false) (h2 : prop.needsJumpStartDiscard = true) :
    g.proposalDiscardPayable p prop removedIds = true ↔
      ((g.discardableHandIds p).filter fun id =>
        id != prop.spellId && !removedIds.contains id).isEmpty = false := by
  simp [proposalDiscardPayable, h1, h2]

/-- CR 601.2h / 702.133a: When both a spell's own mandatory discard cost (`needsDiscardCard`)
and Jump-start's additional discard cost (`needsJumpStartDiscard`) apply, paying both requires
at least two distinct unremoved discardable hand cards and at least one matching
`prop.discardCardPred?`. -/
theorem proposalDiscardPayable_both_iff (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (removedIds : Array ObjectId)
    (h1 : prop.needsDiscardCard = true) (h2 : prop.needsJumpStartDiscard = true) :
    g.proposalDiscardPayable p prop removedIds = true ↔
      ((g.discardableHandIds p).filter fun id =>
          id != prop.spellId && !removedIds.contains id).size ≥ 2 ∧
        (g.discardableHandIdsMatching p prop.discardCardPred? (some prop.spellId)).any
          (!removedIds.contains ·) = true := by
  simp [proposalDiscardPayable, h1, h2]

/-- CR 601.2h / 702.133a: A player with fewer than two available discardable cards in hand
cannot simultaneously pay both a spell's mandatory discard additional cost and Jump-start's
discard additional cost. -/
theorem proposalDiscardPayable_both_false_of_lt_two (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (removedIds : Array ObjectId)
    (h1 : prop.needsDiscardCard = true) (h2 : prop.needsJumpStartDiscard = true)
    (hlt : ((g.discardableHandIds p).filter fun id =>
      id != prop.spellId && !removedIds.contains id).size < 2) :
    g.proposalDiscardPayable p prop removedIds = false := by
  have hge : ¬ (((g.discardableHandIds p).filter fun id =>
      id != prop.spellId && !removedIds.contains id).size ≥ 2) := Nat.not_le.mpr hlt
  simp [proposalDiscardPayable, h1, h2, hge]

/-! ### 5. CR 601.2b / 702.133a — `legalGraveyardCastOptions` Separation -/

/-- CR 702.133a: `legalGraveyardCastOptions` never offers `.jumpStart` when `o` is not in its
owner's graveyard. -/
theorem legalGraveyardCastOptions_empty_of_not_owner_graveyard (g : Game) (p : PlayerId)
    (o : GameObject) (rawFace : CardDef) (hadFb hadHarm : Bool)
    (hz : o.zone ≠ .graveyard o.owner) :
    g.legalGraveyardCastOptions p o rawFace hadFb hadHarm = #[] := by
  unfold legalGraveyardCastOptions
  have hne : (o.zone != .graveyard o.owner) = true := (zone_bne_iff_js o.zone (.graveyard o.owner)).mpr hz
  simp [hne]

private theorem gyCastOption_beq_jumpStart_iff (y : GyCastOption) :
    (.jumpStart == y) = true ↔ y = .jumpStart := by
  cases y <;> first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem array_contains_jumpStart_iff (arr : Array GyCastOption) :
    arr.contains .jumpStart = true ↔ GyCastOption.jumpStart ∈ arr.toList := by
  unfold Array.contains
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hbeq⟩
    have hjs : arr[i] = .jumpStart := (gyCastOption_beq_jumpStart_iff arr[i]).mp hbeq
    rw [← hjs]
    exact Array.getElem_mem_toList hi
  · intro hmem
    have ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨i, by simpa using hi, ?_⟩
    have hget : arr[i]'(by simpa using hi) = .jumpStart := by simpa using heq
    rw [hget]
    exact (gyCastOption_beq_jumpStart_iff .jumpStart).mpr rfl

private theorem array_push_jumpStart_contains (arr : Array GyCastOption) :
    (arr.push .jumpStart).contains .jumpStart = true := by
  rw [array_contains_jumpStart_iff, Array.toList_push]
  exact List.mem_append_right _ (List.Mem.head _)

private theorem array_push_no_jumpStart (arr : Array GyCastOption) (x : GyCastOption)
    (hx : x ≠ .jumpStart) (harr : arr.contains .jumpStart = false) :
    (arr.push x).contains .jumpStart = false := by
  cases h : (arr.push x).contains .jumpStart
  · rfl
  · exfalso
    have hmem : GyCastOption.jumpStart ∈ (arr.push x).toList :=
      (array_contains_jumpStart_iff _).mp h
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · have ht := (array_contains_jumpStart_iff arr).mpr h1
      rw [harr] at ht
      exact Bool.noConfusion ht
    · exact hx h2.symm

private theorem array_forIn_preserves_id {α β : Type} (xs : Array α) (init : β)
    (P : β → Prop) (hinit : P init)
    (body : α → β → Id (ForInStep β))
    (hstep : ∀ a acc, P acc →
      match (body a acc).run with
      | .done acc' => P acc'
      | .yield acc' => P acc') :
    P ((forIn (m := Id) xs init body).run) := by
  rw [← Array.forIn_toList]
  have go : ∀ (l : List α) (acc : β), P acc →
      P ((forIn (m := Id) l acc body).run) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a tl ih =>
      intro acc h
      rw [List.forIn_cons]
      have ha := hstep a acc h
      change P (match (body a acc).run with
        | .done b => b
        | .yield b => (forIn (m := Id) tl b body).run)
      cases hres : (body a acc).run with
      | done b => simpa [hres] using ha
      | yield b => exact ih b (by simpa [hres] using ha)
  exact go xs.toList init hinit

private theorem array_forIn_cond_push_no_jumpStart {α : Type} (xs : Array α)
    (init : Array GyCastOption) (cond : α → Bool) (f : α → GyCastOption)
    (hf : ∀ a, f a ≠ .jumpStart) (hinit : init.contains .jumpStart = false) :
    (forIn (m := Id) xs init fun a acc =>
      if cond a = true then ForInStep.yield (acc.push (f a))
      else ForInStep.yield acc).contains .jumpStart = false :=
  array_forIn_preserves_id xs init (fun acc => acc.contains .jumpStart = false) hinit _ fun a acc hacc => by
    by_cases hc : cond a = true
    · simp only [hc, ↓reduceIte]
      exact array_push_no_jumpStart acc (f a) (hf a) hacc
    · simp only [hc]
      exact hacc

/-- CR 702.133a: Every non-`.jumpStart` branch of `legalGraveyardCastOptions` pushes only
non-`.jumpStart` constructors, so `.jumpStart` is included iff `o` is in its owner's graveyard
and `g.canCastWithJumpStart p o rawFace = true`. -/
theorem legalGraveyardCastOptions_jumpStart_mem_iff (g : Game) (p : PlayerId)
    (o : GameObject) (rawFace : CardDef) (hadFb hadHarm : Bool) :
    (g.legalGraveyardCastOptions p o rawFace hadFb hadHarm).contains .jumpStart = true ↔
      o.zone = .graveyard o.owner ∧ g.canCastWithJumpStart p o rawFace = true := by
  unfold legalGraveyardCastOptions
  by_cases hz : o.zone = .graveyard o.owner
  · simp only [hz, zone_bne_self_js, Bool.false_eq_true, ↓reduceIte, true_and]
    dsimp only [Id.run, bind, pure]
    have h0 : (#[] : Array GyCastOption).contains .jumpStart = false := by
      simp [Array.contains]
    have h0ns : ((#[] : Array GyCastOption).push .normalStatic).contains .jumpStart = false :=
      array_push_no_jumpStart #[] .normalStatic (by intro h; cases h) h0
    have hite_iff : ∀ (c : Bool) (a b : Array GyCastOption) (P : Prop),
        (a.contains .jumpStart = true ↔ P) → (b.contains .jumpStart = true ↔ P) →
        ((if c = true then a else b).contains .jumpStart = true ↔ P) := by
      intro c a b P ha hb
      cases c <;> assumption
    have hite_js : ∀ (c : Bool) (acc : Array GyCastOption),
        acc.contains .jumpStart = false →
        ((if c = true then acc.push .jumpStart else acc).contains .jumpStart = true ↔ c = true) := by
      intro c acc hacc
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, hacc]
      · simp only [↓reduceIte, array_push_jumpStart_contains]
    cases hown : (o.owner == p)
    · have hjsFalse : g.canCastWithJumpStart p o rawFace = false := by
        unfold canCastWithJumpStart hasJumpStartInGraveyardForFace
        have hne : (o.owner != p) = true := by simp [bne, hown]
        simp [hne]
      rw [hjsFalse]
      apply hite_iff
      · split
        · rename_i eid ck? sub? _
          have h0ns1 : (((#[] : Array GyCastOption).push .normalStatic).push (.oneShotStatic eid ck? sub?)).contains .jumpStart = false :=
            array_push_no_jumpStart _ (.oneShotStatic eid ck? sub?) (by intro h; cases h) h0ns
          simp only [Bool.false_eq_true, ↓reduceIte, h0ns1]
        · simp only [Bool.false_eq_true, ↓reduceIte, h0ns]
      · split
        · rename_i eid ck? sub? _
          have h01 : ((#[] : Array GyCastOption).push (.oneShotStatic eid ck? sub?)).contains .jumpStart = false :=
            array_push_no_jumpStart _ (.oneShotStatic eid ck? sub?) (by intro h; cases h) h0
          simp only [Bool.false_eq_true, ↓reduceIte, h01]
        · simp only [Bool.false_eq_true, ↓reduceIte, h0]
    · simp only [↓reduceIte]
      apply hite_iff
      · split
        · rename_i eid ck? sub? _
          have h0ns1 : (((#[] : Array GyCastOption).push .normalStatic).push (.oneShotStatic eid ck? sub?)).contains .jumpStart = false :=
            array_push_no_jumpStart _ (.oneShotStatic eid ck? sub?) (by intro h; cases h) h0ns
          apply hite_iff
          · apply hite_js
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.disturb (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.bestow (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.blitz (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.warp (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardAlt (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardExtra (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.mayhem (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.escape (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.harmonize (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.flashback (fun _ h => by cases h)
            exact h0ns1
          · apply hite_js
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.bestow (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.blitz (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.warp (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardAlt (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardExtra (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.mayhem (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.escape (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.harmonize (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.flashback (fun _ h => by cases h)
            exact h0ns1
        · apply hite_iff
          · apply hite_js
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.disturb (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.bestow (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.blitz (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.warp (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardAlt (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardExtra (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.mayhem (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.escape (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.harmonize (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.flashback (fun _ h => by cases h)
            exact h0ns
          · apply hite_js
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.bestow (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.blitz (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.warp (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardAlt (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardExtra (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.mayhem (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.escape (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.harmonize (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.flashback (fun _ h => by cases h)
            exact h0ns
      · split
        · rename_i eid ck? sub? _
          have h01 : ((#[] : Array GyCastOption).push (.oneShotStatic eid ck? sub?)).contains .jumpStart = false :=
            array_push_no_jumpStart _ (.oneShotStatic eid ck? sub?) (by intro h; cases h) h0
          apply hite_iff
          · apply hite_js
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.disturb (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.bestow (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.blitz (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.warp (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardAlt (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardExtra (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.mayhem (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.escape (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.harmonize (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.flashback (fun _ h => by cases h)
            exact h01
          · apply hite_js
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.bestow (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.blitz (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.warp (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardAlt (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardExtra (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.mayhem (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.escape (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.harmonize (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.flashback (fun _ h => by cases h)
            exact h01
        · apply hite_iff
          · apply hite_js
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.disturb (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.bestow (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.blitz (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.warp (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardAlt (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardExtra (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.mayhem (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.escape (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.harmonize (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.flashback (fun _ h => by cases h)
            exact h0
          · apply hite_js
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.bestow (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.blitz (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.warp (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardAlt (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.selfGraveyardExtra (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.mayhem (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.escape (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.harmonize (fun _ h => by cases h)
            apply array_forIn_cond_push_no_jumpStart _ _ _ GyCastOption.flashback (fun _ h => by cases h)
            exact h0
  · have hne : (o.zone != .graveyard o.owner) = true := (zone_bne_iff_js o.zone (.graveyard o.owner)).mpr hz
    simp only [hz, hne, ↓reduceIte, false_and, iff_false]
    simp [Array.contains]

/-- CR 702.133a / 601.2b,h: `legalGraveyardCastOptions` never offers `.jumpStart` when `p`
has no discardable cards in hand. -/
theorem legalGraveyardCastOptions_jumpStart_not_mem_of_empty_hand (g : Game) (p : PlayerId)
    (o : GameObject) (rawFace : CardDef) (hadFb hadHarm : Bool)
    (hempty : (g.discardableHandIds p).isEmpty = true) :
    (g.legalGraveyardCastOptions p o rawFace hadFb hadHarm).contains .jumpStart = false := by
  have hiff := legalGraveyardCastOptions_jumpStart_mem_iff g p o rawFace hadFb hadHarm
  have hfalse : g.canCastWithJumpStart p o rawFace = false :=
    canCastWithJumpStart_false_of_empty_hand g p o rawFace hempty
  cases h : (g.legalGraveyardCastOptions p o rawFace hadFb hadHarm).contains .jumpStart
  · rfl
  · exfalso
    have ⟨_, hcan⟩ := hiff.mp h
    rw [hfalse] at hcan
    exact Bool.noConfusion hcan

/-- CR 702.133a: `legalGraveyardCastOptions` never offers `.jumpStart` when the resulting
spell face is not an instant or sorcery. -/
theorem legalGraveyardCastOptions_jumpStart_not_mem_of_non_instantOrSorcery (g : Game)
    (p : PlayerId) (o : GameObject) (rawFace : CardDef) (hadFb hadHarm : Bool)
    (hni : rawFace.isInstantOrSorcery = false) :
    (g.legalGraveyardCastOptions p o rawFace hadFb hadHarm).contains .jumpStart = false := by
  have hiff := legalGraveyardCastOptions_jumpStart_mem_iff g p o rawFace hadFb hadHarm
  have hfalse : g.canCastWithJumpStart p o rawFace = false :=
    canCastWithJumpStart_false_of_not_instantOrSorcery g p o rawFace hni
  cases h : (g.legalGraveyardCastOptions p o rawFace hadFb hadHarm).contains .jumpStart
  · rfl
  · exfalso
    have ⟨_, hcan⟩ := hiff.mp h
    rw [hfalse] at hcan
    exact Bool.noConfusion hcan

end Game

end Mtg.Engine
