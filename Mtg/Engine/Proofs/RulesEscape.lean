import Mtg.Engine.Deck
import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.EtbReplacements
import Mtg.Engine.Game.Layers.EvalExprCore
import Mtg.Engine.Game.Layers.ReplacementLoop
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Game.Timing
import Mtg.Engine.Game.TriggerMatch.Patterns
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.ReducersReplay

/-!
# CR 702.138 Escape Formal Proofs (`Mtg.Engine.Proofs.RulesEscape`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 702.138** (**Escape**,
subrules **702.138a–d** in the 6 November 2026 Comprehensive Rules):

> **702.138a** Escape represents a static ability that functions while the card with escape is
> in a player's graveyard. "Escape [cost]" means "You may cast this card from your graveyard
> by paying [cost] rather than paying its mana cost." Casting a spell using its escape ability
> follows the rules for paying alternative costs in rules 601.2b and 601.2f–h.
> **702.138b** A spell or permanent "escaped" if that spell or the spell that became that
> permanent as it resolved was cast from a graveyard with an escape ability.
> **702.138c** An ability that reads "[This permanent] escapes with [one or more of a kind of
> counter]" means "If this permanent escaped, it enters with [those counters]" That ability may
> have a triggered ability linked to it that triggers "When it enters this way." (See rule
> 603.11.) Such a triggered ability triggers when that permanent enters the battlefield after
> its replacement effect was applied, even if that replacement effect had no effect.
> **702.138d** An ability that reads "[This permanent] escapes with [ability]" means "If this
> permanent escaped, it has [ability]."

Covers:
1. **AST, `KeywordAbility.escape`, `AstFold`, `AstTransform`, Layer-3 `HasTextChange`,
   CR 122.1b & CR 903.4**:
   - `KeywordAbility.escape_matchesTag_param`, `KeywordAbility.escape_not_matchesTag_simple`,
     `KeywordAbility.expand_escape_empty`, `CounterKind.grantedKeyword?_ne_escape`
   - `KeywordAbility.escape_applyTextChanges_empty`,
     `StaticReplacementSpec.entersWithChosenCounter_applyTextChanges_empty`,
     `TriggerPattern.entersViaEscapeReplacement_applyTextChanges`
   - `TriggerPattern.entersViaEscapeReplacement_usesLookBack`,
     `TriggerPattern.entersViaEscapeReplacement_defaultWord`,
     `TriggerPattern.entersViaEscapeReplacement_flattenDisjuncts`,
     `TriggerPattern.entersViaEscapeReplacement_label`
   - `AstFold.foldTriggerPattern_entersViaEscapeReplacement`,
     `AstTransform.mapTriggerPattern_entersViaEscapeReplacement`,
     `AstTransform.mapStaticReplacementSpec_entersWithChosenCounter`
   - `keywordColors_escape_eq_costColors`
2. **CR 702.138a — Graveyard Static Ability Scope & Payability (`playableEscapeCosts`,
   `escapeCostPayable`)**:
   - `Game.playableEscapeCosts_empty_of_ne_graveyard`,
     `Game.playableEscapeCosts_empty_of_ne_owner`,
     `Game.playableEscapeCosts_empty_of_land`,
     `Game.playableEscapeCosts_empty_of_not_discardable`
   - `Game.escapeCostPayable_false_of_cantPayLife`,
     `Game.escapeCostPayable_no_additional_eq`
3. **CR 702.138b / CR 702.138d / CR 707.10 / CR 400.7 — Definition of "Escaped"
   (`GameEvent.castForEscape`, `EvalExpr.evalCastPredWith`, `Game.materializeMovedObject`,
   `Game.snapshot`)**:
   - `GameEvent.castForEscape_false_of_isCopy`,
     `GameEvent.castForEscape_false_of_isUncastStackCopy`,
     `GameEvent.castForEscape_empty_false`
   - `GameEvent.castForEscape_proposed_graveyard_escape`,
     `GameEvent.castForEscape_proposed_graveyard_announced_escape`,
     `GameEvent.castForEscape_false_of_proposed_hand_even_if_announced`,
     `GameEvent.castForEscape_false_of_graveyard_without_escape`,
     `GameEvent.castForEscape_permanent_from_escaped_spell`,
     `GameEvent.castForEscape_false_of_stack_copy_of_escaped_spell`,
     `GameEvent.castForEscape_false_of_resolved_token_copy_of_escaped_spell`,
     `GameEvent.castForEscape_false_of_reanimated_from_graveyard`
   - `EvalExpr.evalCastPredWith_escapePaid_this_of_sourceObj_escaped`,
     `EvalExpr.evalCastPredWith_escapePaid_this_false_of_sourceObj_isCopy`,
     `EvalExpr.evalCastPredWith_escapePaid_this_false_of_sourceObj_unescaped`,
     `EvalExpr.evalCastPredWith_escapePaid_this_of_proposed_graveyard_escape`
   - `Game.materializeMovedObject_battlefield_escaped`,
     `Game.materializeMovedObject_battlefield_escapeReplacementApplied`,
     `Game.materializeMovedObject_nonBattlefield_clears_escaped`,
     `Game.materializeMovedObject_nonBattlefield_clears_escapeReplacementApplied`
   - `Game.snapshot_escaped_eq`, `Game.snapshot_escapeReplacementApplied_eq`
4. **CR 702.138c / CR 603.11 / CR 616.1e — Escape Counter Replacements, Chosen Counters,
   and Linked `"When it enters this way."` Trigger Matching**:
   - `ReplacementKind.tier_entersWithChosenCounter`,
     `Game.classifyReplKind_entersWithChosenCounter`,
     `Game.replacementPairCommutes_entersWithChosenCounter_false`,
     `Game.replacementPairCommutes_entersWithChosenCounter_entersTappedSelf`
   - `Game.applyEtbCandidateTapAndCounters_escapesWithCounters_pos`,
     `Game.applyEtbCandidateTapAndCounters_escapesWithCounters_zero`,
     `Game.applyEtbCandidateTapAndCounters_nonEscape_preserves_flag`,
     `Game.applyEtbCandidateTapAndCounters_entersWithChosenCounter_escape`,
     `Game.applyEtbCandidateTapAndCounters_entersWithChosenCounter_nonEscape`
   - `Game.patternCouldMatchMask_entersViaEscapeReplacement_iff`,
     `Game.matchAtomicPattern_entersViaEscapeReplacement_eq`,
     `Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_eq_foldl`,
     `Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_singleton_hit`,
     `Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_singleton_false_flag_empty`,
     `Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_singleton_other_obj_empty`,
     `Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_singleton_phasedOut_empty`,
     `Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_singleton_created_empty`
5. **Concrete Non-Vacuity Witness**:
   - `GameEvent.concrete_cr702_138b_escape_vs_copy_witness`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdEsc : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a with | mk r1 =>
    cases b with | mk r2 =>
    have h' : (r1 == r2) = true := h
    exact congrArg ObjectId.mk (eq_of_beq h')
  rfl {a} := by cases a with | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqPlayerIdEsc : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a with | mk i1 =>
    cases b with | mk i2 =>
    have h' : (i1 == i2) = true := h
    exact congrArg PlayerId.mk (eq_of_beq h')
  rfl {a} := by cases a with | mk i => exact beq_self_eq_true i

private local instance instLawfulBEqZoneEsc : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | exact absurd h Bool.false_ne_true
      | (rename_i p1 p2; exact congrArg _ (eq_of_beq (show (p1 == p2) = true from h)))
  rfl {a} := by
    cases a <;> first
      | rfl
      | (rename_i p; exact beq_self_eq_true p)

private theorem forIn_list_foldl_id_esc {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

/-! ### 1. AST, `KeywordAbility.escape`, `AstFold`, `AstTransform`, Layer-3 `HasTextChange`, CR 122.1b & CR 903.4 -/

/-- CR 702.138a: `KeywordAbility.escape` matches `.param .escape`. -/
theorem KeywordAbility.escape_matchesTag_param (cs : CostSpec) :
    (KeywordAbility.escape cs).matchesTag (.param .escape) = true := rfl

/-- CR 702.138a: `KeywordAbility.escape` never matches any `SimpleKeyword` tag. -/
theorem KeywordAbility.escape_not_matchesTag_simple (cs : CostSpec) (sk : SimpleKeyword) :
    (KeywordAbility.escape cs).matchesTag (.simple sk) = false := by
  cases sk <;> rfl

/-- CR 702.138a: `KeywordAbility.expand (.escape cs)` expands with no triggered, activated,
or spell abilities. -/
theorem KeywordAbility.expand_escape_empty (cs : CostSpec) :
    (KeywordAbility.expand (.escape cs)).triggeredAbilities = #[] ∧
    (KeywordAbility.expand (.escape cs)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.escape cs)).spellInstructions = #[] := by
  exact ⟨rfl, rfl, rfl⟩

/-- CR 122.1b: No `CounterKind` grants `KeywordAbility.escape`. -/
theorem CounterKind.grantedKeyword?_ne_escape (k : CounterKind) (cs : CostSpec) :
    k.grantedKeyword? ≠ some (.escape cs) := by
  cases k <;> simp [CounterKind.grantedKeyword?]

/-- CR 612.2: Empty `TextChange` leaves `KeywordAbility.escape` unchanged. -/
theorem KeywordAbility.escape_applyTextChanges_empty (cs : CostSpec) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.escape cs) = .escape cs := rfl

/-- CR 612.2: Empty `TextChange` leaves `StaticReplacementSpec.entersWithChosenCounter` unchanged. -/
theorem StaticReplacementSpec.entersWithChosenCounter_applyTextChanges_empty
    (opts : Array (CounterKind × ValueExpr)) :
    HasTextChange.applyTextChanges #[] (StaticReplacementSpec.entersWithChosenCounter opts) =
      .entersWithChosenCounter opts := rfl

/-- CR 612.2: Empty `TextChange` leaves `TriggerPattern.entersViaEscapeReplacement` unchanged. -/
theorem TriggerPattern.entersViaEscapeReplacement_applyTextChanges :
    HasTextChange.applyTextChanges #[] TriggerPattern.entersViaEscapeReplacement =
      .entersViaEscapeReplacement := rfl

/-- CR 702.138c / CR 603.6a: `TriggerPattern.entersViaEscapeReplacement` is not a look-back trigger. -/
theorem TriggerPattern.entersViaEscapeReplacement_usesLookBack :
    TriggerPattern.entersViaEscapeReplacement.usesLookBack = false := rfl

/-- CR 702.138c / CR 603.1: `TriggerPattern.entersViaEscapeReplacement` uses `"When"`. -/
theorem TriggerPattern.entersViaEscapeReplacement_defaultWord :
    TriggerPattern.entersViaEscapeReplacement.defaultWord = .when := rfl

/-- CR 702.138c: `TriggerPattern.entersViaEscapeReplacement` flattens to the single unconditional atom. -/
theorem TriggerPattern.entersViaEscapeReplacement_flattenDisjuncts :
    TriggerPattern.entersViaEscapeReplacement.flattenDisjuncts =
      #[(.entersViaEscapeReplacement, #[])] := rfl

/-- CR 702.138c: `TriggerPattern.entersViaEscapeReplacement.label` is `"escape-enters trigger"`. -/
theorem TriggerPattern.entersViaEscapeReplacement_label :
    TriggerPattern.entersViaEscapeReplacement.label = "escape-enters trigger" := rfl

/-- `AstFold.foldTriggerPattern` leaves the accumulator unchanged on `.entersViaEscapeReplacement`. -/
theorem AstFold.foldTriggerPattern_entersViaEscapeReplacement {α : Type}
    (f : AstFold α) (acc : α) :
    f.foldTriggerPattern acc .entersViaEscapeReplacement = acc := rfl

/-- `AstTransform.mapTriggerPattern` fixes `.entersViaEscapeReplacement`. -/
theorem AstTransform.mapTriggerPattern_entersViaEscapeReplacement (tr : AstTransform) :
    tr.mapTriggerPattern .entersViaEscapeReplacement = .entersViaEscapeReplacement := by
  unfold AstTransform.mapTriggerPattern AstTransform.mapTriggerPatternLeaf
  rfl

/-- `AstTransform.mapStaticReplacementSpec` maps each count expression in `.entersWithChosenCounter`. -/
theorem AstTransform.mapStaticReplacementSpec_entersWithChosenCounter (tr : AstTransform)
    (opts : Array (CounterKind × ValueExpr)) :
    tr.mapStaticReplacementSpec (.entersWithChosenCounter opts) =
      .entersWithChosenCounter (opts.map fun p => (p.1, tr.expr.mapValueExpr p.2)) := by
  unfold AstTransform.mapStaticReplacementSpec AstTransform.mapStaticReplacementSpecLeaf
  rfl

/-- CR 903.4 / CR 702.138a: Commander color identity of `KeywordAbility.escape cs` equals
the mana-symbol colors appearing in `cs`. -/
theorem keywordColors_escape_eq_costColors (cs : CostSpec) :
    keywordColors (.escape cs) = costSpecColors cs := rfl

/-! ### 2. CR 702.138a — Graveyard Static Ability Scope & Cost Payability -/

/-- CR 702.138a: Escape functions only while the card is in its owner's graveyard.
In any other zone (hand, battlefield, stack, exile, library, command, outside),
`playableEscapeCosts` returns `#[]`. -/
theorem Game.playableEscapeCosts_empty_of_ne_graveyard (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (hz : o.zone ≠ .graveyard p) :
    g.playableEscapeCosts p o face = #[] := by
  unfold Game.playableEscapeCosts
  have hne : (o.zone != .graveyard p) = true := by
    simp [bne_iff_ne, hz]
  simp [hne]

/-- CR 702.138a / CR 109.5: Only a card's owner may cast it from their graveyard via Escape. -/
theorem Game.playableEscapeCosts_empty_of_ne_owner (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (ho : o.owner ≠ p) :
    g.playableEscapeCosts p o face = #[] := by
  unfold Game.playableEscapeCosts
  have hne : (o.owner != p) = true := by
    simp [bne_iff_ne, ho]
  simp [hne]

/-- CR 702.138a / CR 305.9: A land face cannot be cast via Escape. -/
theorem Game.playableEscapeCosts_empty_of_land (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (hl : face.isLand = true) :
    g.playableEscapeCosts p o face = #[] := by
  unfold Game.playableEscapeCosts
  simp only [Id.run, hl, Bool.or_true, ↓reduceIte]
  rfl

/-- CR 702.138a / CR 108.2: Non-card objects (tokens / copies) cannot be cast via Escape. -/
theorem Game.playableEscapeCosts_empty_of_not_discardable (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (hnd : isDiscardableCard o = false) :
    g.playableEscapeCosts p o face = #[] := by
  unfold Game.playableEscapeCosts
  simp [hnd]

/-- CR 702.138a / CR 119.4: An escape cost with an unpayable life payment is not payable. -/
theorem Game.escapeCostPayable_false_of_cantPayLife (g : Game) (p : PlayerId)
    (checkId : ObjectId) (rawFace : CardDef) (cs : CostSpec)
    (hl : g.canPayLife p cs.payLife = false) :
    g.escapeCostPayable p checkId rawFace cs = false := by
  unfold Game.escapeCostPayable
  simp [hl]

/-- CR 702.138a / CR 601.2h: When `rawFace` has no sacrifice or discard additional cost,
`escapeCostPayable` checks `canPayLife` and full `canPayStaticAltCostNonMana`
(with `exileGySource := true` excluding the escaping card itself). -/
theorem Game.escapeCostPayable_no_additional_eq (g : Game) (p : PlayerId)
    (checkId : ObjectId) (rawFace : CardDef) (cs : CostSpec)
    (hno : rawFace.additionalCosts = #[]) :
    g.escapeCostPayable p checkId rawFace cs =
      (g.canPayLife p cs.payLife &&
        g.canPayStaticAltCostNonMana p checkId cs (exileGySource := true)) := by
  unfold Game.escapeCostPayable
  simp [hno]

/-! ### 3. CR 702.138b / CR 702.138d / CR 707.10 / CR 400.7 — Definition of "Escaped" -/

/-- CR 702.138b / CR 707.10: Any copy (`isCopy = true`) did not escape. -/
theorem GameEvent.castForEscape_false_of_isCopy (events : Array GameEvent) (spell : ObjectId) :
    GameEvent.castForEscape events spell (isCopy := true) = false := by
  unfold GameEvent.castForEscape
  simp

/-- CR 702.138b / CR 707.10: Any uncast copy on the stack (or token permanent that resolved
from an uncast stack copy per CR 707.10f) did not escape. -/
theorem GameEvent.castForEscape_false_of_isUncastStackCopy (events : Array GameEvent)
    (spell : ObjectId) (isCopy : Bool)
    (hu : GameEvent.isUncastStackCopy events spell = true) :
    GameEvent.castForEscape events spell isCopy = false := by
  unfold GameEvent.castForEscape
  simp [hu]

/-- CR 702.138b: With no recorded game events, no object escaped. -/
theorem GameEvent.castForEscape_empty_false (spell : ObjectId) (isCopy : Bool) :
    GameEvent.castForEscape #[] spell isCopy = false := by
  unfold GameEvent.castForEscape
  cases isCopy <;> simp [GameEvent.isUncastStackCopy, GameEvent.stackSpellIdOf]

/-- CR 702.138b: A spell directly proposed from a graveyard with `.alternative "escape"` escaped. -/
theorem GameEvent.castForEscape_proposed_graveyard_escape (turn : Nat) (sid : ObjectId)
    (caster owner : PlayerId) :
    GameEvent.castForEscape
      #[GameEvent.proposed turn sid caster (.graveyard owner) (.alternative "escape")] sid = true := by
  simp [GameEvent.castForEscape, GameEvent.isUncastStackCopy, GameEvent.stackSpellIdOf,
    GameEvent.proposed, GameEvent.change]

/-- CR 702.138b: A spell proposed from a graveyard (`.normal`) and announced with
`AdditionalCostChoice.escape` (multi-option graveyard cast choice) escaped. -/
theorem GameEvent.castForEscape_proposed_graveyard_announced_escape (turn : Nat) (sid : ObjectId)
    (caster owner : PlayerId) :
    GameEvent.castForEscape
      #[GameEvent.proposed turn sid caster (.graveyard owner) .normal,
        GameEvent.announced turn sid (costs := #[.escape])] sid = true := by
  have hEscEq : (AdditionalCostChoice.escape == AdditionalCostChoice.escape) = true := rfl
  simp [GameEvent.castForEscape, GameEvent.isUncastStackCopy, GameEvent.stackSpellIdOf,
    GameEvent.proposed, GameEvent.announced, GameEvent.change, hEscEq]

/-- CR 702.138b: A spell proposed from a player's hand did NOT escape even if `.escape` were
recorded in an announcement event — escaping requires casting from a graveyard. -/
theorem GameEvent.castForEscape_false_of_proposed_hand_even_if_announced (turn : Nat)
    (sid : ObjectId) (caster owner : PlayerId) :
    GameEvent.castForEscape
      #[GameEvent.proposed turn sid caster (.hand owner) .normal,
        GameEvent.announced turn sid (costs := #[.escape])] sid = false := by
  simp [GameEvent.castForEscape, GameEvent.isUncastStackCopy, GameEvent.stackSpellIdOf,
    GameEvent.proposed, GameEvent.announced, GameEvent.change]

/-- CR 702.138b: A spell cast from a graveyard without an escape ability (e.g. normal graveyard
permission or Flashback) did NOT escape. -/
theorem GameEvent.castForEscape_false_of_graveyard_without_escape (turn : Nat) (sid : ObjectId)
    (caster owner : PlayerId) (way : CastWay) (hway : way ≠ .alternative "escape") :
    GameEvent.castForEscape
      #[GameEvent.proposed turn sid caster (.graveyard owner) way] sid = false := by
  unfold GameEvent.castForEscape
  have h1 : GameEvent.isUncastStackCopy
      #[GameEvent.proposed turn sid caster (.graveyard owner) way] sid = false := by
    simp [GameEvent.isUncastStackCopy, GameEvent.stackSpellIdOf, GameEvent.proposed, GameEvent.change]
  have h2 : GameEvent.stackSpellIdOf
      #[GameEvent.proposed turn sid caster (.graveyard owner) way] sid = sid := by
    simp [GameEvent.stackSpellIdOf, GameEvent.proposed, GameEvent.change]
  rw [h1, h2]
  cases way with
  | normal => simp [GameEvent.proposed, GameEvent.change]
  | alternative nm =>
    have hnm : nm ≠ "escape" := fun h => hway (by rw [h])
    simp [GameEvent.proposed, GameEvent.change, hnm]

/-- CR 702.138b / CR 400.7d: A permanent that entered the battlefield by resolving from an
escaped stack spell (`stack → battlefield` move with non-counter verb) escaped. -/
theorem GameEvent.castForEscape_permanent_from_escaped_spell (turn : Nat)
    (sid permId : ObjectId) (caster owner : PlayerId)
    (before after : EventObject) (cause : EventCause)
    (hb : before.id = some sid) (ha : after.id = some permId) :
    GameEvent.castForEscape
      #[GameEvent.proposed turn sid caster (.graveyard owner) (.alternative "escape"),
        GameEvent.moved turn before .stack .battlefield (after := some after)
          (verb := some .put) (cause := cause)] permId = true := by
  have hvc : (ZoneVerb.put != ZoneVerb.counter) = true := rfl
  simp [GameEvent.castForEscape, GameEvent.isUncastStackCopy, GameEvent.stackSpellIdOf,
    GameEvent.proposed, GameEvent.moved, GameEvent.change, hb, ha, hvc]

/-- CR 702.138b / CR 707.10: An uncast copy on the stack of an escaped spell did NOT escape. -/
theorem GameEvent.castForEscape_false_of_stack_copy_of_escaped_spell (turn : Nat)
    (origId copyId : ObjectId) (caster owner : PlayerId)
    (copyEo : EventObject) (cause : EventCause)
    (hc : copyEo.id = some copyId) (hne : copyId ≠ origId) :
    GameEvent.castForEscape
      #[GameEvent.proposed turn origId caster (.graveyard owner) (.alternative "escape"),
        GameEvent.stackObjectCopied turn origId copyEo caster cause] copyId = false := by
  have hneB : (origId == copyId) = false := beq_false_of_ne (Ne.symm hne)
  have huncast : GameEvent.isUncastStackCopy
      #[GameEvent.proposed turn origId caster (.graveyard owner) (.alternative "escape"),
        GameEvent.stackObjectCopied turn origId copyEo caster cause] copyId = true := by
    simp [GameEvent.isUncastStackCopy, GameEvent.stackSpellIdOf,
      GameEvent.proposed, GameEvent.stackObjectCopied, GameEvent.change, hc, hneB]
  exact GameEvent.castForEscape_false_of_isUncastStackCopy _ copyId false huncast

/-- CR 702.138b / CR 707.10f: A token permanent that entered the battlefield as a resolving
copy of an escaped permanent spell on the stack did NOT escape. -/
theorem GameEvent.castForEscape_false_of_resolved_token_copy_of_escaped_spell (turn : Nat)
    (origId copyId tokId : ObjectId) (caster owner : PlayerId)
    (copyEo before after : EventObject) (cause1 cause2 : EventCause)
    (hc : copyEo.id = some copyId) (hb : before.id = some copyId) (ha : after.id = some tokId)
    (hne1 : copyId ≠ origId) (hne2 : tokId ≠ origId) :
    GameEvent.castForEscape
      #[GameEvent.proposed turn origId caster (.graveyard owner) (.alternative "escape"),
        GameEvent.stackObjectCopied turn origId copyEo caster cause1,
        GameEvent.moved turn before .stack .battlefield (after := some after)
          (verb := some .put) (cause := cause2)] tokId = false := by
  have hvc : (ZoneVerb.put != ZoneVerb.counter) = true := rfl
  have hne1B : (origId == copyId) = false := beq_false_of_ne (Ne.symm hne1)
  have hne2B : (origId == tokId) = false := beq_false_of_ne (Ne.symm hne2)
  have huncast : GameEvent.isUncastStackCopy
      #[GameEvent.proposed turn origId caster (.graveyard owner) (.alternative "escape"),
        GameEvent.stackObjectCopied turn origId copyEo caster cause1,
        GameEvent.moved turn before .stack .battlefield (after := some after)
          (verb := some .put) (cause := cause2)] tokId = true := by
    simp [GameEvent.isUncastStackCopy, GameEvent.stackSpellIdOf,
      GameEvent.proposed, GameEvent.stackObjectCopied, GameEvent.moved, GameEvent.change,
      hc, hb, ha, hne1B, hne2B, hvc]
  exact GameEvent.castForEscape_false_of_isUncastStackCopy _ tokId false huncast

/-- CR 702.138b: A permanent put directly onto the battlefield from a graveyard (e.g. via
reanimation rather than casting with an escape ability) did NOT escape. -/
theorem GameEvent.castForEscape_false_of_reanimated_from_graveyard (turn : Nat)
    (permId : ObjectId) (owner : PlayerId) (before after : EventObject) (cause : EventCause) :
    GameEvent.castForEscape
      #[GameEvent.moved turn before (.graveyard owner) .battlefield
          (after := some after) (verb := some .put) (cause := cause)] permId = false := by
  simp [GameEvent.castForEscape, GameEvent.isUncastStackCopy, GameEvent.stackSpellIdOf,
    GameEvent.moved, GameEvent.change]

/-- CR 702.138b / CR 702.138d: When evaluating `CastContextPred.escapePaid .this` for a live
non-copy source object with `src.status.escaped = true`, `EvalExpr.evalCastPredWith` returns
`true` (powering Layer-6 CR 702.138d abilities and CR 614.12 lookahead). -/
theorem EvalExpr.evalCastPredWith_escapePaid_this_of_sourceObj_escaped
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (src : GameObject)
    (hsrc : ops.sourceObj? = some src)
    (hnc : src.isCopy = false)
    (hesc : src.status.escaped = true) :
    EvalExpr.evalCastPredWith ops g env (.escapePaid .this) = true := by
  unfold EvalExpr.evalCastPredWith
  simp [hsrc, hnc, hesc]

/-- CR 702.138b / CR 707.10: When evaluating `CastContextPred.escapePaid .this` for a copy
(`src.isCopy = true`), `EvalExpr.evalCastPredWith` returns `false`. -/
theorem EvalExpr.evalCastPredWith_escapePaid_this_false_of_sourceObj_isCopy
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (src : GameObject)
    (hsrc : ops.sourceObj? = some src)
    (hc : src.isCopy = true) :
    EvalExpr.evalCastPredWith ops g env (.escapePaid .this) = false := by
  unfold EvalExpr.evalCastPredWith
  simp [hsrc, hc]

/-- CR 702.138b / CR 702.138d: When evaluating `CastContextPred.escapePaid .this` for a live
source object with `src.status.escaped = false`, no escape history in `events`, and no active
`proposedSpell`, `EvalExpr.evalCastPredWith` returns `false`. -/
theorem EvalExpr.evalCastPredWith_escapePaid_this_false_of_sourceObj_unescaped
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (src : GameObject)
    (hsrc : ops.sourceObj? = some src)
    (hesc : src.status.escaped = false)
    (hev : GameEvent.castForEscape (EvalExpr.boardState g env).events src.id false = false)
    (hprop : (EvalExpr.boardState g env).proposedSpell = none) :
    EvalExpr.evalCastPredWith ops g env (.escapePaid .this) = false := by
  unfold EvalExpr.evalCastPredWith
  simp [hsrc, hesc, hev, hprop]

/-- CR 702.138b: During spell proposal from a graveyard with `chosenAltCast = some .escape`,
`EvalExpr.evalCastPredWith` evaluates `.escapePaid .this` to `true` for the non-copy spell. -/
theorem EvalExpr.evalCastPredWith_escapePaid_this_of_proposed_graveyard_escape
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (src : GameObject)
    (prop : ProposedSpell)
    (hsrc : ops.sourceObj? = some src)
    (hnc : src.isCopy = false)
    (hprop : (EvalExpr.boardState g env).proposedSpell = some prop)
    (hid : prop.spellId = src.id)
    (halt : prop.chosenAltCast = some .escape)
    (hgy : prop.original.zone.kind = .graveyard) :
    EvalExpr.evalCastPredWith ops g env (.escapePaid .this) = true := by
  unfold EvalExpr.evalCastPredWith
  have haltEq : (some AlternativeCastChoice.escape == some AlternativeCastChoice.escape) = true := rfl
  have hgyEq : (ZoneKind.graveyard == ZoneKind.graveyard) = true := rfl
  simp [hsrc, hnc, hprop, hid, halt, hgy, haltEq, hgyEq]

private theorem status_withCounterBag_escaped (s : Status) (bag : CounterBag) :
    (s.withCounterBag bag).escaped = s.escaped := rfl

private theorem status_withCounterBag_escapeReplacementApplied (s : Status) (bag : CounterBag) :
    (s.withCounterBag bag).escapeReplacementApplied = s.escapeReplacementApplied := rfl

private theorem ite_withCounterBag_escaped (c : Bool) (s : Status) (bag : CounterBag) :
    (if c then s else s.withCounterBag bag).escaped = s.escaped := by
  cases c <;> rfl

private theorem ite_withCounterBag_escapeReplacementApplied (c : Bool) (s : Status) (bag : CounterBag) :
    (if c then s else s.withCounterBag bag).escapeReplacementApplied = s.escapeReplacementApplied := by
  cases c <;> rfl

/-- CR 702.138b / Replay determinism: `Game.materializeMovedObject` into `.battlefield` preserves
`after.escaped`. -/
theorem Game.materializeMovedObject_battlefield_escaped (before after : EventObject)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject) :
    (Game.materializeMovedObject before after .battlefield entersWith evIdx? newId ts printed existing?).status.escaped =
      after.escaped := by
  unfold Game.materializeMovedObject
  dsimp only [Zone.toOwnerZone]
  rw [ite_withCounterBag_escaped]
  rfl

/-- CR 702.138c / Replay determinism: `Game.materializeMovedObject` into `.battlefield` preserves
`after.escapeReplacementApplied`. -/
theorem Game.materializeMovedObject_battlefield_escapeReplacementApplied (before after : EventObject)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject) :
    (Game.materializeMovedObject before after .battlefield entersWith evIdx? newId ts printed existing?).status.escapeReplacementApplied =
      after.escapeReplacementApplied := by
  unfold Game.materializeMovedObject
  dsimp only [Zone.toOwnerZone]
  rw [ite_withCounterBag_escapeReplacementApplied]
  rfl

private theorem Zone.toOwnerZone_ne_battlefield (z : Zone) (owner : PlayerId)
    (hz : z ≠ .battlefield) : z.toOwnerZone owner ≠ .battlefield := by
  cases z <;> simp [Zone.toOwnerZone] at hz ⊢

/-- CR 400.7 / CR 702.138b: Moving an object to any non-battlefield zone clears `Status.escaped`. -/
theorem Game.materializeMovedObject_nonBattlefield_clears_escaped (before after : EventObject)
    (toZone : Zone) (hz : toZone ≠ .battlefield)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject) :
    (Game.materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.escaped =
      false := by
  unfold Game.materializeMovedObject
  dsimp only
  rw [ite_withCounterBag_escaped]
  have hne : toZone.toOwnerZone after.owner ≠ .battlefield :=
    Zone.toOwnerZone_ne_battlefield toZone after.owner hz
  have hbf : (toZone.toOwnerZone after.owner == .battlefield) = false := beq_false_of_ne hne
  simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split <;> rfl

/-- CR 400.7 / CR 702.138c: Moving an object to any non-battlefield zone clears
`Status.escapeReplacementApplied`. -/
theorem Game.materializeMovedObject_nonBattlefield_clears_escapeReplacementApplied
    (before after : EventObject) (toZone : Zone) (hz : toZone ≠ .battlefield)
    (entersWith : CounterBag) (evIdx? : Option Nat) (newId : ObjectId) (ts : Nat)
    (printed : CardDef) (existing? : Option GameObject) :
    (Game.materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.escapeReplacementApplied =
      false := by
  unfold Game.materializeMovedObject
  dsimp only
  rw [ite_withCounterBag_escapeReplacementApplied]
  have hne : toZone.toOwnerZone after.owner ≠ .battlefield :=
    Zone.toOwnerZone_ne_battlefield toZone after.owner hz
  have hbf : (toZone.toOwnerZone after.owner == .battlefield) = false := beq_false_of_ne hne
  simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split <;> rfl

/-- `Game.snapshot` faithfully copies `o.status.escaped` into `EventObject.escaped`. -/
theorem Game.snapshot_escaped_eq (g : Game) (o : GameObject) :
    (g.snapshot o).escaped = o.status.escaped := rfl

/-- `Game.snapshot` faithfully copies `o.status.escapeReplacementApplied` into
`EventObject.escapeReplacementApplied`. -/
theorem Game.snapshot_escapeReplacementApplied_eq (g : Game) (o : GameObject) :
    (g.snapshot o).escapeReplacementApplied = o.status.escapeReplacementApplied := rfl

/-! ### 4. CR 702.138c / CR 603.11 / CR 616.1e — Escape Counter Replacements & Linked Triggers -/

/-- CR 616.1e / CR 702.138c: `ReplacementKind.entersWithChosenCounter` belongs to tier `.other`. -/
theorem ReplacementKind.tier_entersWithChosenCounter (oid : ObjectId) (instIdx : Nat)
    (k : CounterKind) (n : Nat) (isEsc : Bool) :
    (ReplacementKind.entersWithChosenCounter oid instIdx k n isEsc).tier = .other := rfl

/-- CR 616.1e / CR 702.138c: `classifyReplKind` maps `.entersWithChosenCounter` to `.choose616e`. -/
theorem Game.classifyReplKind_entersWithChosenCounter (oid : ObjectId) (instIdx : Nat)
    (k : CounterKind) (n : Nat) (isEsc : Bool) :
    Game.classifyReplKind (.entersWithChosenCounter oid instIdx k n isEsc) = .choose616e := rfl

/-- CR 616.1e / CR 702.138c (*Tizerus Charger*): Two `entersWithChosenCounter` options never
commute under `replacementPairCommutes`, guaranteeing the controller is prompted to choose
between counter kinds (e.g. `+1/+1` vs. `flying`). -/
theorem Game.replacementPairCommutes_entersWithChosenCounter_false
    (a b : ReplacementSpec) (oid1 oid2 : ObjectId) (i1 i2 : Nat)
    (k1 k2 : CounterKind) (n1 n2 : Nat) (e1 e2 : Bool)
    (ha : a.kind = .entersWithChosenCounter oid1 i1 k1 n1 e1)
    (hb : b.kind = .entersWithChosenCounter oid2 i2 k2 n2 e2) :
    Game.replacementPairCommutes (.replacement a) (.replacement b) = false := by
  simp [Game.replacementPairCommutes, Game.classifyReplKind, Game.replClassCommutes, ha, hb]

/-- CR 616.1e: `entersWithChosenCounter` commutes with `entersTappedSelf`. -/
theorem Game.replacementPairCommutes_entersWithChosenCounter_entersTappedSelf
    (a b : ReplacementSpec) (oid1 oid2 : ObjectId) (instIdx : Nat)
    (k : CounterKind) (n : Nat) (isEsc : Bool)
    (ha : a.kind = .entersWithChosenCounter oid1 instIdx k n isEsc)
    (hb : b.kind = .entersTappedSelf oid2) :
    Game.replacementPairCommutes (.replacement a) (.replacement b) = true := by
  simp [Game.replacementPairCommutes, Game.classifyReplKind, Game.replClassCommutes, ha, hb]

/-- CR 702.138c: Applying an `.escapesWithCounters` replacement with `n > 0` sets
`cur.status.escapeReplacementApplied = true` and adds `n` counters of `k` to `rawCounters`. -/
theorem Game.applyEtbCandidateTapAndCounters_escapesWithCounters_pos
    (st : EtbLoopState) (spec : ReplacementSpec) (board : Game)
    (oid : ObjectId) (idx : Nat) (k : CounterKind) (n : Nat) (hn : 0 < n)
    (hid : spec.id.kind = .escapesWithCounters idx)
    (hk : spec.kind = .entersWithCountersSelf oid k n) :
    let (st', extra, stop) := Game.applyEtbCandidateTapAndCounters st spec board
    st'.cur.status.escapeReplacementApplied = true ∧
    st'.rawCounters = st.rawCounters.add k n ∧
    extra = #[] ∧ stop = false := by
  unfold Game.applyEtbCandidateTapAndCounters
  simp [hk, hid, hn]

/-- CR 702.138c: Applying an `.escapesWithCounters` replacement STILL sets
`cur.status.escapeReplacementApplied = true` even when `n = 0` ("even if that replacement
effect had no effect"), leaving `rawCounters` unchanged. -/
theorem Game.applyEtbCandidateTapAndCounters_escapesWithCounters_zero
    (st : EtbLoopState) (spec : ReplacementSpec) (board : Game)
    (oid : ObjectId) (idx : Nat) (k : CounterKind)
    (hid : spec.id.kind = .escapesWithCounters idx)
    (hk : spec.kind = .entersWithCountersSelf oid k 0) :
    let (st', extra, stop) := Game.applyEtbCandidateTapAndCounters st spec board
    st'.cur.status.escapeReplacementApplied = true ∧
    st'.rawCounters = st.rawCounters ∧
    extra = #[] ∧ stop = false := by
  unfold Game.applyEtbCandidateTapAndCounters
  simp [hk, hid]

/-- CR 702.138c: Applying a non-escape `.entersWithPlusOneCounters` replacement leaves
`cur.status.escapeReplacementApplied` unchanged. -/
theorem Game.applyEtbCandidateTapAndCounters_nonEscape_preserves_flag
    (st : EtbLoopState) (spec : ReplacementSpec) (board : Game)
    (oid : ObjectId) (k : CounterKind) (n : Nat)
    (hid : spec.id.kind = .entersWithPlusOneCounters)
    (hk : spec.kind = .entersWithCountersSelf oid k n) :
    (Game.applyEtbCandidateTapAndCounters st spec board).1.cur.status.escapeReplacementApplied =
      st.cur.status.escapeReplacementApplied := by
  unfold Game.applyEtbCandidateTapAndCounters
  by_cases hn : n > 0 <;> simp [hk, hid, hn]

/-- CR 702.138c (*Tizerus Charger*): Applying `.entersWithChosenCounter` with `isEscape = true`
sets `cur.status.escapeReplacementApplied = true` and adds `n` counters of the chosen kind
when `n > 0`. -/
theorem Game.applyEtbCandidateTapAndCounters_entersWithChosenCounter_escape
    (st : EtbLoopState) (spec : ReplacementSpec) (board : Game)
    (oid : ObjectId) (instIdx : Nat) (k : CounterKind) (n : Nat) (hn : 0 < n)
    (hk : spec.kind = .entersWithChosenCounter oid instIdx k n true) :
    let (st', extra, stop) := Game.applyEtbCandidateTapAndCounters st spec board
    st'.cur.status.escapeReplacementApplied = true ∧
    st'.rawCounters = st.rawCounters.add k n ∧
    extra = #[] ∧ stop = false := by
  unfold Game.applyEtbCandidateTapAndCounters
  simp [hk, hn]

/-- Non-escape `.entersWithChosenCounter` (`isEscape = false`) does not set
`escapeReplacementApplied`. -/
theorem Game.applyEtbCandidateTapAndCounters_entersWithChosenCounter_nonEscape
    (st : EtbLoopState) (spec : ReplacementSpec) (board : Game)
    (oid : ObjectId) (instIdx : Nat) (k : CounterKind) (n : Nat)
    (hk : spec.kind = .entersWithChosenCounter oid instIdx k n false) :
    (Game.applyEtbCandidateTapAndCounters st spec board).1.cur.status.escapeReplacementApplied =
      st.cur.status.escapeReplacementApplied := by
  unfold Game.applyEtbCandidateTapAndCounters
  by_cases hn : n > 0 <;> simp [hk, hn]

/-- CR 702.138c: `patternCouldMatchMask` tests `m.hasZoneEnter` for `.entersViaEscapeReplacement`. -/
theorem Game.patternCouldMatchMask_entersViaEscapeReplacement_iff (m : Game.BatchEventMask) :
    Game.patternCouldMatchMask m .entersViaEscapeReplacement = m.hasZoneEnter := rfl

/-- CR 702.138c: `matchAtomicPattern` for `.entersViaEscapeReplacement` with `.perOccurrence`
grouping delegates directly to `matchZoneAndResourcePattern`. -/
theorem Game.matchAtomicPattern_entersViaEscapeReplacement_eq
    (pre : GameSnapshot) (post : Game) (batch : Array GameEvent) (board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (ab : TriggeredAbility)
    (hgrp : ab.grouping = .perOccurrence)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    Game.matchAtomicPattern pre post batch board src srcCtrl ab
        .entersViaEscapeReplacement controlLostList matchCtx? =
      Game.matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        .entersViaEscapeReplacement ab.limit matchCtx? := by
  unfold Game.matchAtomicPattern
  dsimp only
  rw [hgrp]
  unfold Game.applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- Exact per-event matching specification for `TriggerPattern.entersViaEscapeReplacement`
at batch index `eIdx` (CR 702.138c / CR 603.11). Notice the match depends on
`after.escapeReplacementApplied` and NOT on `entersWith`, so it fires even if a counter
replacement or prevention effect (such as *Solemnity* or *Vorinclex*) reduced the counters to `0`. -/
def entersViaEscapeReplacementHitAt (post : Game) (src : GameObject)
    (eIdx : Nat) (e : GameEvent) : Option Game.TriggerMatchPayload :=
  match e.change with
  | .rules (.zone (.moved _ after evFrom .battlefield _ _ _ _ _)) =>
    if evFrom != .battlefield && !after.phasedOut &&
        !post.eventSuppressedByKarn e (some src) &&
        after.id == some src.id && after.escapeReplacementApplied then
      let subjObj := Game.findTriggerEventObj post after
      let subjCtrl :=
        (after.controller.orElse (fun _ => post.controllerOf subjObj)).getD after.owner
      some {
        eventIdx := eIdx, cause := some subjObj,
        causeController := some subjCtrl,
        groupPlayer? := some subjCtrl, groupSourceId? := some subjObj.id }
    else none
  | _ => none

/-- CR 702.138c / CR 603.11: Exact arbitrary-batch fold characterization of
`Game.matchZoneAndResourcePattern` for `TriggerPattern.entersViaEscapeReplacement`. -/
theorem Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_eq_foldl
    (pre : GameSnapshot) (post : Game) (batch : Array GameEvent) (board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    Game.matchZoneAndResourcePattern pre post batch board src srcCtrl grouping
        .entersViaEscapeReplacement limit matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]?.bind (entersViaEscapeReplacementHitAt post src i) with
        | some h => hits.push h
        | none => hits) #[] := by
  unfold Game.matchZoneAndResourcePattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_esc (List.range' 0 batch.size 1)
    (#[] : Array Game.TriggerMatchPayload)
    (fun hits i =>
      match batch[i]?.bind (entersViaEscapeReplacementHitAt post src i) with
      | some h => hits.push h
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      dsimp only [entersViaEscapeReplacementHitAt]
      cases hch : e.change with
      | engine _ => rfl
      | rules re =>
        cases re with
        | zone ze =>
          cases ze with
          | moved before after evFrom evTo _ _ _ _ _ =>
            cases evTo <;> first
              | rfl
              | (dsimp only; by_cases hcond : (evFrom != Zone.battlefield && !after.phasedOut &&
                    !post.eventSuppressedByKarn e (some src) &&
                    after.id == some src.id && after.escapeReplacementApplied) = true <;>
                  simp [hcond])
          | _ => rfl
        | _ => rfl

/-- CR 702.138c / CR 603.11: When a permanent enters the battlefield from a non-battlefield zone
with `after.escapeReplacementApplied = true` (even with `entersWith = #[]`, e.g. under *Solemnity*),
`TriggerPattern.entersViaEscapeReplacement` fires with `cause := some (findTriggerEventObj post after)`. -/
theorem Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_singleton_hit
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (turn : Nat) (before after : EventObject) (evFrom : Zone) (verb : ZoneVerb)
    (entersWith : CounterBag) (cause : EventCause)
    (hfrom : evFrom ≠ .battlefield)
    (hph : after.phasedOut = false)
    (hid : after.id = some src.id)
    (hesc : after.escapeReplacementApplied = true)
    (hsup : post.eventSuppressedByKarn
      (GameEvent.moved turn before evFrom .battlefield (after := some after)
        (verb := some verb) (entersWith := entersWith) (cause := cause))
      (some src) = false) :
    let e := GameEvent.moved turn before evFrom .battlefield (after := some after)
      (verb := some verb) (entersWith := entersWith) (cause := cause)
    let afterBf := { after with zone := .battlefield }
    let subjObj := Game.findTriggerEventObj post afterBf
    let subjCtrl :=
      (afterBf.controller.orElse (fun _ => post.controllerOf subjObj)).getD afterBf.owner
    Game.matchZoneAndResourcePattern pre post #[e] board src srcCtrl grouping
        .entersViaEscapeReplacement limit matchCtx? =
      #[{ eventIdx := 0, cause := some subjObj, causeController := some subjCtrl,
          groupPlayer? := some subjCtrl, groupSourceId? := some subjObj.id }] := by
  intro e afterBf subjObj subjCtrl
  rw [Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_eq_foldl]
  have hfromB : (evFrom != .battlefield) = true := bne_iff_ne.mpr hfrom
  have hget : (#[e])[0]? = some e := rfl
  have hhit : entersViaEscapeReplacementHitAt post src 0 e =
      some { eventIdx := 0, cause := some subjObj, causeController := some subjCtrl,
             groupPlayer? := some subjCtrl, groupSourceId? := some subjObj.id } := by
    unfold entersViaEscapeReplacementHitAt
    have hch : ∃ evActor, e.change = .rules (.zone (.moved { before with zone := evFrom } afterBf
        evFrom .battlefield verb evActor entersWith none false)) := ⟨_, rfl⟩
    rcases hch with ⟨evActor, hch⟩
    rw [hch]
    have hsup' : post.eventSuppressedByKarn e (some src) = false := hsup
    simp [afterBf, hfromB, hph, hid, hesc, hsup', subjObj, subjCtrl]
  simp only [Array.size_singleton, List.range'_succ, List.range'_zero, List.foldl_cons,
    List.foldl_nil]
  rw [hget, Option.bind_some, hhit]
  rfl

/-- CR 702.138c: When `after.escapeReplacementApplied = false` (e.g. cast from hand, reanimated,
stack copy, or abilities stripped under *Dress Down*), `entersViaEscapeReplacement` does NOT fire. -/
theorem Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_singleton_false_flag_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (turn : Nat) (before after : EventObject) (evFrom : Zone) (verb : ZoneVerb)
    (cause : EventCause) (hesc : after.escapeReplacementApplied = false) :
    Game.matchZoneAndResourcePattern pre post
        #[GameEvent.moved turn before evFrom .battlefield (after := some after)
            (verb := some verb) (cause := cause)]
        board src srcCtrl grouping .entersViaEscapeReplacement limit matchCtx? = #[] := by
  rw [Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_eq_foldl]
  simp [entersViaEscapeReplacementHitAt, GameEvent.moved, GameEvent.change, hesc]

/-- CR 702.138c: Another permanent entering with `escapeReplacementApplied = true` never fires
`src`'s own `entersViaEscapeReplacement` trigger. -/
theorem Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_singleton_other_obj_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (turn : Nat) (before after : EventObject) (evFrom : Zone) (verb : ZoneVerb)
    (cause : EventCause) (hne : after.id ≠ some src.id) :
    Game.matchZoneAndResourcePattern pre post
        #[GameEvent.moved turn before evFrom .battlefield (after := some after)
            (verb := some verb) (cause := cause)]
        board src srcCtrl grouping .entersViaEscapeReplacement limit matchCtx? = #[] := by
  rw [Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_eq_foldl]
  have hneB : (after.id == some src.id) = false := beq_false_of_ne hne
  simp [entersViaEscapeReplacementHitAt, GameEvent.moved, GameEvent.change, hneB]

/-- CR 702.26b / CR 702.138c: Entering phased out suppresses `entersViaEscapeReplacement`. -/
theorem Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_singleton_phasedOut_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (turn : Nat) (before after : EventObject) (evFrom : Zone) (verb : ZoneVerb)
    (cause : EventCause) (hph : after.phasedOut = true) :
    Game.matchZoneAndResourcePattern pre post
        #[GameEvent.moved turn before evFrom .battlefield (after := some after)
            (verb := some verb) (cause := cause)]
        board src srcCtrl grouping .entersViaEscapeReplacement limit matchCtx? = #[] := by
  rw [Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_eq_foldl]
  simp [entersViaEscapeReplacementHitAt, GameEvent.moved, GameEvent.change, hph]

/-- CR 702.138b–c: Directly created tokens never trigger `entersViaEscapeReplacement`. -/
theorem Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_singleton_created_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx)
    (turn : Nat) (ctrl : PlayerId) (tok : EventObject) (cause : EventCause) :
    Game.matchZoneAndResourcePattern pre post
        #[GameEvent.created turn ctrl tok cause]
        board src srcCtrl grouping .entersViaEscapeReplacement limit matchCtx? = #[] := by
  rw [Game.matchZoneAndResourcePattern_entersViaEscapeReplacement_eq_foldl]
  simp [entersViaEscapeReplacementHitAt, GameEvent.created, GameEvent.change]

/-! ### 5. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for CR 702.138b / CR 707.10: an escaped stack spell and the
permanent it resolves into satisfy `castForEscape = true`, while a stack copy of that escaped
spell and the token permanent it resolves into satisfy `castForEscape = false`. -/
theorem GameEvent.concrete_cr702_138b_escape_vs_copy_witness :
    let origId : ObjectId := ⟨10⟩
    let permId : ObjectId := ⟨11⟩
    let copyId : ObjectId := ⟨12⟩
    let tokId : ObjectId := ⟨13⟩
    let evs : Array GameEvent := #[
      GameEvent.proposed 1 origId ⟨0⟩ (.graveyard ⟨0⟩) (.alternative "escape"),
      GameEvent.stackObjectCopied 1 origId { id := some copyId, isCopy := true } ⟨0⟩
        (.gameRule .spellCast),
      GameEvent.moved 1 { id := some copyId, isCopy := true } .stack .battlefield
        (after := some { id := some tokId, token := true })
        (verb := some .put) (cause := .gameRule .permanentSpellResolved),
      GameEvent.moved 1 { id := some origId } .stack .battlefield
        (after := some { id := some permId })
        (verb := some .put) (cause := .gameRule .permanentSpellResolved)
    ]
    GameEvent.castForEscape evs origId = true ∧
    GameEvent.castForEscape evs permId = true ∧
    GameEvent.castForEscape evs copyId = false ∧
    GameEvent.castForEscape evs tokId = false := by
  have hvc : (ZoneVerb.put != ZoneVerb.counter) = true := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [GameEvent.castForEscape, GameEvent.isUncastStackCopy, GameEvent.stackSpellIdOf,
      GameEvent.proposed, GameEvent.stackObjectCopied, GameEvent.moved, GameEvent.change, hvc]

end Mtg.Engine
