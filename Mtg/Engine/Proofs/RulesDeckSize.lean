import Mtg.Engine.Game.Start
import Mtg.Engine.Game.EvalExpr
import Mtg.Engine.Proofs.Deck
import Mtg.Engine.Proofs.RulesStartAlloc
import Mtg.Engine.Proofs.DemoAgent

/-!
# CR 100.5 Minimum Deck Size & No Maximum Deck Size Formal Proofs (`Mtg.Engine.Proofs.RulesDeckSize`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 100.5**
from the 6 November 2026 Comprehensive Rules (`MagicCompRules 20261106.txt`):

> **100. General**
> **100.5.** If a deck must contain at least a certain number of cards, that
> number is referred to as a minimum deck size. There is no maximum deck size
> for non-Commander decks.

The suite builds on `Mtg.Engine.Proofs.Deck`, `Mtg.Engine.Proofs.RulesStartAlloc`,
and `Mtg.Engine.Proofs.DemoAgent`, and is organized into six sections:

1. **Minimum Deck Size Definition & Threshold Enforcement (`Deck.lean`,
   CR 100.5 / 100.2a–b)**:
   - `Format.minDeckSize_constructed` (`60`), `Format.minDeckSize_limited` (`40`),
     `Format.minDeckSize_pos`, `Format.minDeckSize_ge_forty`,
     `Format.minDeckSize_constructed_gt_limited`,
     `Format.englishName_constructed`, `Format.englishName_limited`,
     `DeckError.tooSmall_message`, `DeckValid.size_ge_minDeckSize`,
     `DeckValid.size_pos`, `DeckValid_of_lt_minDeckSize_false`,
     `validateDeck_lt_minDeckSize_error`, `isLegalDeck_lt_minDeckSize_false`,
     `validateDeck_ok_minDeckSize`, `isLegalDeck_ok_minDeckSize`,
     `validateDeck_constructed_lt_60_error`,
     `validateDeck_limited_lt_40_error`,
     `validateDeck_empty_error`, `validateDeck_pred_minDeckSize_error`,
     `DeckValid_limited_iff`, `validateDeck_limited_ok_iff`,
     `isLegalDeck_limited_iff`.

2. **No Maximum Deck Size for Non-Commander Decks (`Deck.lean`,
   CR 100.5 / 100.2a–b)**:
   - Limited unboundedness: `DeckValid_limited_append`,
     `validateDeck_limited_append`, `validateDeck_limited_replicate`,
     `exists_valid_limited_deck_of_size`, `no_max_deck_size_limited`.
   - Constructed unboundedness (both via basic lands / unlimited overrides and
     purely via distinct non-basic cards without any deck-limit override):
     `cardDeckCopyLimit?_of_basicLand`, `cardDeckCopyLimit?_of_unlimited`,
     `DeckValid_constructed_append_unlimited`,
     `validateDeck_constructed_append_unlimited`,
     `validateDeck_constructed_replicate_unlimited`,
     `DeckValid_constructed_of_nodup_names`,
     `validateDeck_constructed_of_nodup_names`,
     `exists_valid_constructed_distinct_nonbasic_deck_of_size`,
     `no_max_deck_size_constructed`.
   - Unified non-Commander theorems across all `fmt : Format`:
     `DeckValid_nonCommander_append_basicLand`,
     `forall_ge_minDeckSize_exists_valid_deck`,
     `no_max_deck_size_nonCommander`,
     `no_max_deck_size_validateDeck_nonCommander`.

3. **Commander Deck Size Maximum Contrast & CR 101.1 `RulebreakerSpec.noMaxDeckSize`
   Override (`Deck.lean`, `Card/AbilityTypes.lean`, CR 100.5 / 903.5a / 101.1)**:
   - `CommanderDeckError.wrongDeckSize_exact_message`,
     `CommanderDeckError.wrongDeckSize_min_message`,
     `CommanderDeckValid_standard_exact_100`,
     `validateCommanderDeck_standard_exact_100`,
     `validateCommanderDeck_standard_max_100`,
     `standard_commander_has_max_100`,
     `validateCommanderDeck_standard_gt_100_error`,
     `validateCommanderDeck_standard_lt_100_error`,
     `CommanderDeckValid_noMaxDeckSize_min_100`,
     `validateCommanderDeck_noMaxDeckSize_min_100`,
     `validateCommanderDeck_noMaxDeckSize_lt_100_error`,
     `validateCommanderDeck_noMaxDeckSize_unbounded`,
     `no_max_deck_size_commander_with_rulebreaker`,
     `RulebreakerSpec.applyTextChanges_noMaxDeckSize`.

4. **Runtime Game Startup, Unbounded Library Materialization, Shuffling &
   `startingDeckSize` Metric (`Start.lean`, `ProposalResume.lean`, `Rng.lean`,
   `Layers/EvalExprViews.lean`, CR 100.5 / 100.2a–b)**:
   - Minimum-size enforcement on all startup paths (both `norandom = true` and
     `norandom = false`):
     `Start.materializeSeat_lt_minDeckSize_error`,
     `Start.materializeAllSeats_seat_tooSmall_error`,
     `Start.startWithRng_ok_all_decks_ge_minDeckSize`,
     `Start.start_ok_all_decks_ge_minDeckSize`,
     `Start.startWithRng_seat_tooSmall_error`,
     `Start.start_seat_tooSmall_error`.
   - Unbounded materialization and deterministic `--norandom` startup (both
     `startingPlayer = none` and `startingPlayer = some i` via total
     `Game.continueOpeningShufflesWith`):
     `Start.materializeSeat_ok_deck_and_library`,
     `Start.materializeSeat_valid_noCompanion_ok`,
     `Start.materializeAllSeats_ok_exact_sizes`,
     `Start.materializeAllSeats_valid_noCompanion_ok`,
     `Start.startWithRng_norandom_ok_exact_deck_sizes`,
     `Start.start_norandom_ok_exact_deck_sizes`,
     `Start.startWithRng_norandom_unbounded_ok`,
     `Start.start_norandom_unbounded_ok`,
     `Start.startWithRng_norandom_exists_arbitrary_size`.
   - Unbounded library shuffling & runtime `PlayerMetric.startingDeckSize`:
     `Rng.shuffle_unbounded_size_and_perm`,
     `EvalExpr.evalPlayerMetricSingleWith_startingDeckSize`,
     `Start.startWithRng_norandom_ok_eval_startingDeckSize`.

5. **Demo Format Selection & Unbounded Deck-List Parsing (`Mtg/Demo/DeckList.lean`,
   `Mtg/Demo/Cli.lean`, CR 100.5 / 100.2a–b)**:
   - `Mtg.Engine.Proofs.RulesDeckSize.demoFormat_false_limited`,
     `demoFormat_true_constructed`, `demoFormat_minDeckSize`,
     `demoConfig_format`, `mergeFlagValues_constructed`, `copies_size`,
     `parseDeckListWithSideboardIn_empty_error`,
     `parseDeckListWithSideboardIn_zero_count_error`,
     `parseDeckListWithSideboardIn_single_line_unbounded`,
     `parseDeckListIn_single_line_unbounded`,
     `parseDeckListIn_replicate_lines_unbounded`.

6. **Concrete End-to-End Non-Vacuity Witnesses (CR 100.5 / 100.2a–b / 903.5a / 101.1)**:
   - `concrete_cr100_5_constructed_59_rejected`,
     `concrete_cr100_5_constructed_60_and_250_accepted`,
     `concrete_cr100_5_constructed_65_distinct_nonbasic_accepted`,
     `concrete_cr100_5_limited_39_rejected_40_and_150_accepted`,
     `concrete_cr100_5_commander_contrast_witness`,
     `concrete_cr100_5_demo_decklist_to_start_witness`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqPlayerIdDS : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

private local instance instLawfulBEqObjectIdDS : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

private theorem array_filter_eq_self_of_forall_ds {α : Type} (a : Array α) (p : α → Bool)
    (h : ∀ x ∈ a, p x = true) : a.filter p = a := by
  have hl : a.toList.filter p = a.toList :=
    List.filter_eq_self.mpr (fun x hx => h x (Array.mem_def.mpr hx))
  apply Array.ext'
  rw [Array.toList_filter, hl]

private theorem array_isEmpty_false_of_pos {α : Type} {a : Array α} (h : 0 < a.size) :
    a.isEmpty = false := by
  cases he : a.isEmpty
  · rfl
  · rw [Array.isEmpty_iff] at he
    subst he
    simp at h

private theorem colorSetSubset_empty_ds (s : ColorSet) :
    colorSetSubset ColorSet.empty s = true := by
  unfold colorSetSubset Color.all ColorSet.empty ColorSet.contains
  rfl

private theorem trimAscii_copy_eq_self_of_ends_non_ws_ds (s : String)
    (hhead : ∀ c, s.toList.head? = some c → c.isWhitespace = false)
    (hlast : ∀ c, s.toList.getLast? = some c → c.isWhitespace = false) :
    s.trimAscii.copy = s := by
  have hstart : s.startsWith Char.isWhitespace = false := by
    rw [String.startsWith_bool_eq_head?]
    cases hl : s.toList.head? with
    | none => rfl
    | some c => simp [hhead c hl]
  have hend : s.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    cases hl : s.toList.getLast? with
    | none => rfl
    | some c => simp [hlast c hl]
  change (s.toSlice.trimAsciiStart.trimAsciiEnd).copy = s
  unfold String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.dropWhile_toSlice, String.dropWhile_eq_toSlice hstart,
    String.Slice.dropEndWhile_eq_self hend, String.copy_toSlice]

/-! ## Section 1: Minimum Deck Size Definition & Threshold Enforcement (`Deck.lean`, CR 100.5 / 100.2a–b) -/

namespace Format

theorem minDeckSize_constructed : Format.constructed.minDeckSize = 60 := rfl

theorem minDeckSize_limited : Format.limited.minDeckSize = 40 := rfl

theorem minDeckSize_pos (fmt : Format) : 0 < fmt.minDeckSize := by
  cases fmt <;> decide

theorem minDeckSize_ge_forty (fmt : Format) : 40 ≤ fmt.minDeckSize := by
  cases fmt <;> decide

theorem minDeckSize_constructed_gt_limited :
    Format.limited.minDeckSize < Format.constructed.minDeckSize := by
  decide

theorem englishName_constructed : Format.constructed.englishName = "constructed" := rfl

theorem englishName_limited : Format.limited.englishName = "limited" := rfl

end Format

namespace DeckError

theorem tooSmall_message (got required : Nat) :
    (DeckError.tooSmall got required).message =
      s!"Deck has {got} cards; minimum is {required}" := rfl

end DeckError

theorem DeckValid.size_ge_minDeckSize {fmt : Format} {cards : Array CardDef}
    (h : DeckValid fmt cards) : fmt.minDeckSize ≤ cards.size :=
  h.1

theorem DeckValid.size_pos {fmt : Format} {cards : Array CardDef}
    (h : DeckValid fmt cards) : 0 < cards.size :=
  Nat.lt_of_lt_of_le fmt.minDeckSize_pos h.1

theorem DeckValid_of_lt_minDeckSize_false (fmt : Format) (cards : Array CardDef)
    (hlt : cards.size < fmt.minDeckSize) : ¬ DeckValid fmt cards := by
  intro h
  have := h.1
  omega

/-- CR 100.5: Any deck with fewer cards than its format's `minDeckSize` is
rejected with `.error (.tooSmall cards.size fmt.minDeckSize)`. -/
theorem validateDeck_lt_minDeckSize_error (fmt : Format) (cards : Array CardDef)
    (hlt : cards.size < fmt.minDeckSize) :
    validateDeck fmt cards = .error (.tooSmall cards.size fmt.minDeckSize) := by
  unfold validateDeck
  simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem isLegalDeck_lt_minDeckSize_false (fmt : Format) (cards : Array CardDef)
    (hlt : cards.size < fmt.minDeckSize) :
    isLegalDeck fmt cards = false := by
  unfold isLegalDeck
  rw [validateDeck_lt_minDeckSize_error fmt cards hlt]

theorem validateDeck_ok_minDeckSize {fmt : Format} {cards : Array CardDef}
    (h : validateDeck fmt cards = .ok ()) : fmt.minDeckSize ≤ cards.size :=
  ((validateDeck_ok_iff fmt cards).mp h).1

theorem isLegalDeck_ok_minDeckSize {fmt : Format} {cards : Array CardDef}
    (h : isLegalDeck fmt cards = true) : fmt.minDeckSize ≤ cards.size :=
  ((isLegalDeck_eq_true_iff fmt cards).mp h).1

theorem validateDeck_constructed_lt_60_error (cards : Array CardDef) (hlt : cards.size < 60) :
    validateDeck .constructed cards = .error (.tooSmall cards.size 60) :=
  validateDeck_lt_minDeckSize_error .constructed cards hlt

theorem validateDeck_limited_lt_40_error (cards : Array CardDef) (hlt : cards.size < 40) :
    validateDeck .limited cards = .error (.tooSmall cards.size 40) :=
  validateDeck_lt_minDeckSize_error .limited cards hlt

theorem validateDeck_empty_error (fmt : Format) :
    validateDeck fmt #[] = .error (.tooSmall 0 fmt.minDeckSize) :=
  validateDeck_lt_minDeckSize_error fmt #[] fmt.minDeckSize_pos

/-- Exact lower-bound sharpness: a deck one card short of `fmt.minDeckSize`
(`59` in Constructed, `39` in Limited) is always rejected as `.tooSmall`. -/
theorem validateDeck_pred_minDeckSize_error (fmt : Format) (cards : Array CardDef)
    (hsz : cards.size = fmt.minDeckSize - 1) :
    validateDeck fmt cards = .error (.tooSmall (fmt.minDeckSize - 1) fmt.minDeckSize) := by
  have hpos := fmt.minDeckSize_pos
  have hlt : cards.size < fmt.minDeckSize := by omega
  simpa [hsz] using validateDeck_lt_minDeckSize_error fmt cards hlt

/-- CR 100.5 / 100.2b: Limited deck validity is purely the minimum deck size
lower bound `40 ≤ cards.size`, with no maximum deck size and no copy cap. -/
theorem DeckValid_limited_iff (cards : Array CardDef) :
    DeckValid .limited cards ↔ 40 ≤ cards.size := by
  unfold DeckValid Format.minDeckSize
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, fun heq => by cases heq⟩

theorem validateDeck_limited_ok_iff (cards : Array CardDef) :
    validateDeck .limited cards = .ok () ↔ 40 ≤ cards.size :=
  (validateDeck_ok_iff .limited cards).trans (DeckValid_limited_iff cards)

theorem isLegalDeck_limited_iff (cards : Array CardDef) :
    isLegalDeck .limited cards = true ↔ 40 ≤ cards.size :=
  (isLegalDeck_eq_true_iff .limited cards).trans (DeckValid_limited_iff cards)

/-! ## Section 2: No Maximum Deck Size for Non-Commander Decks (`Deck.lean`, CR 100.5 / 100.2a–b) -/

/-- CR 100.5: Appending any number of cards to a valid Limited deck yields a
valid Limited deck. -/
theorem DeckValid_limited_append {cards : Array CardDef} (extra : Array CardDef)
    (h : DeckValid .limited cards) :
    DeckValid .limited (cards ++ extra) := by
  rw [DeckValid_limited_iff] at h ⊢
  rw [Array.size_append]
  omega

theorem validateDeck_limited_append {cards : Array CardDef} (extra : Array CardDef)
    (h : validateDeck .limited cards = .ok ()) :
    validateDeck .limited (cards ++ extra) = .ok () :=
  (validateDeck_ok_iff .limited _).mpr
    (DeckValid_limited_append extra ((validateDeck_ok_iff .limited _).mp h))

theorem validateDeck_limited_replicate (n : Nat) (c : CardDef) (hle : 40 ≤ n) :
    validateDeck .limited (Array.replicate n c) = .ok () := by
  rw [validateDeck_limited_ok_iff, Array.size_replicate]
  exact hle

theorem exists_valid_limited_deck_of_size (n : Nat) (hle : 40 ≤ n) :
    ∃ cards : Array CardDef,
      cards.size = n ∧ validateDeck .limited cards = .ok () ∧ isLegalDeck .limited cards = true := by
  let c : CardDef := { name := "Limited Card", types := #[.creature] }
  refine ⟨Array.replicate n c, Array.size_replicate, validateDeck_limited_replicate n c hle, ?_⟩
  exact (isLegalDeck_limited_iff _).mpr (by simpa [Array.size_replicate] using hle)

/-- CR 100.5: There is no maximum deck size for Limited decks. -/
theorem no_max_deck_size_limited :
    ¬ ∃ M : Nat, ∀ cards : Array CardDef, DeckValid .limited cards → cards.size ≤ M := by
  rintro ⟨M, hM⟩
  have hge : 40 ≤ max 40 (M + 1) := Nat.le_max_left 40 (M + 1)
  rcases exists_valid_limited_deck_of_size (max 40 (M + 1)) hge with ⟨cards, hsz, hok, _⟩
  have hle := hM cards ((validateDeck_ok_iff .limited cards).mp hok)
  omega

theorem cardDeckCopyLimit?_of_basicLand {c : CardDef} (h : isBasicLandCard c = true) :
    cardDeckCopyLimit? c = none := by
  unfold cardDeckCopyLimit?
  simp [h]

theorem cardDeckCopyLimit?_of_unlimited {c : CardDef} (h : c.deckLimitOverride = some .unlimited) :
    cardDeckCopyLimit? c = none := by
  unfold cardDeckCopyLimit?
  cases hb : isBasicLandCard c <;> simp [h]

private theorem array_find?_append {α : Type} (a b : Array α) (p : α → Bool) :
    (a ++ b).find? p =
      match a.find? p with
      | some x => some x
      | none => b.find? p := by
  rw [← Array.find?_toList, ← Array.find?_toList, ← Array.find?_toList,
      Array.toList_append, List.find?_append]
  cases a.toList.find? p <;> rfl

/-- CR 100.5 / 100.2a: Appending arbitrarily many unlimited-copy cards (such as
basic lands or `deckLimitOverride = some .unlimited` cards whose names do not
collide with copy-limited cards in `cards`) preserves `DeckValid .constructed`
without any upper bound on deck size. -/
theorem DeckValid_constructed_append_unlimited {cards extra : Array CardDef}
    (hvalid : DeckValid .constructed cards)
    (hextra : ∀ e ∈ extra, cardDeckCopyLimit? e = none)
    (hcompat : ∀ e ∈ extra, ∀ c ∈ cards, c.name = e.name → cardDeckCopyLimit? c = none) :
    DeckValid .constructed (cards ++ extra) := by
  refine ⟨by rw [Array.size_append]; have := hvalid.1; omega, fun _ name c maxAllowed hfind hlim => ?_⟩
  rw [array_find?_append] at hfind
  cases hfindA : cards.find? (fun card => card.name == name) with
  | none =>
    rw [hfindA] at hfind
    have hcMem : c ∈ extra := Array.mem_of_find?_eq_some hfind
    have hcNone : cardDeckCopyLimit? c = none := hextra c hcMem
    rw [hcNone] at hlim
    cases hlim
  | some c0 =>
    rw [hfindA] at hfind
    have hcEq : c0 = c := Option.some.inj hfind
    subst hcEq
    have hc0Mem : c0 ∈ cards := Array.mem_of_find?_eq_some hfindA
    have hc0Name : c0.name = name := beq_iff_eq.mp
      (Array.find?_some (p := fun (card : CardDef) => card.name == name) hfindA)
    have hnoExtra : extra.toList.countP (fun card => card.name == name) = 0 := by
      rw [List.countP_eq_zero]
      intro e he hbeq
      have heMem : e ∈ extra := Array.mem_def.mpr he
      have heName : c0.name = e.name := hc0Name.trans (beq_iff_eq.mp hbeq).symm
      have hc0None : cardDeckCopyLimit? c0 = none := hcompat e heMem c0 hc0Mem heName
      rw [hc0None] at hlim
      cases hlim
    rw [Array.toList_append, List.countP_append, hnoExtra, Nat.add_zero]
    exact hvalid.2 rfl name c0 maxAllowed hfindA hlim

theorem validateDeck_constructed_append_unlimited {cards extra : Array CardDef}
    (hvalid : validateDeck .constructed cards = .ok ())
    (hextra : ∀ e ∈ extra, cardDeckCopyLimit? e = none)
    (hcompat : ∀ e ∈ extra, ∀ c ∈ cards, c.name = e.name → cardDeckCopyLimit? c = none) :
    validateDeck .constructed (cards ++ extra) = .ok () :=
  (validateDeck_ok_iff .constructed _).mpr
    (DeckValid_constructed_append_unlimited ((validateDeck_ok_iff .constructed _).mp hvalid)
      hextra hcompat)

/-- CR 100.5 / 100.2a: For any basic land or unlimited-copy card `c` and any
`n ≥ 60`, `Array.replicate n c` is a valid Constructed deck of exact size `n`. -/
theorem validateDeck_constructed_replicate_unlimited (n : Nat) (c : CardDef)
    (hlim : cardDeckCopyLimit? c = none) (hle : 60 ≤ n) :
    validateDeck .constructed (Array.replicate n c) = .ok () := by
  rw [validateDeck_ok_iff]
  refine ⟨by simpa [Format.minDeckSize, Array.size_replicate] using hle, fun _ name c0 maxAllowed hfind hmax => ?_⟩
  have hc0Mem : c0 ∈ Array.replicate n c := Array.mem_of_find?_eq_some hfind
  have hc0Eq : c0 = c := (Array.mem_replicate.mp hc0Mem).2
  subst hc0Eq
  rw [hlim] at hmax
  cases hmax

/-- CR 100.5 / 100.2a: Any Constructed deck of at least 60 cards with pairwise
distinct English names (and copy limit `≥ 1` or unlimited) is valid regardless
of how large `cards.size` is. -/
theorem DeckValid_constructed_of_nodup_names (cards : Array CardDef)
    (hle : 60 ≤ cards.size)
    (hnodup : (cards.toList.map CardDef.name).Nodup)
    (hposLimit : ∀ c ∈ cards, match cardDeckCopyLimit? c with | some k => 1 ≤ k | none => True) :
    DeckValid .constructed cards := by
  refine ⟨by simpa [Format.minDeckSize] using hle, fun _ name c maxAllowed hfind hlim => ?_⟩
  have hcMem : c ∈ cards := Array.mem_of_find?_eq_some hfind
  have h1 : 1 ≤ maxAllowed := by
    have hp := hposLimit c hcMem
    simpa [hlim] using hp
  have hcntLe1 : cards.toList.countP (fun card => card.name == name) ≤ 1 := by
    have haux : ∀ (ls : List CardDef), (ls.map CardDef.name).Nodup →
        ls.countP (fun card => card.name == name) ≤ 1 := by
      intro ls hnd
      induction ls with
      | nil => simp
      | cons x rest ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        rw [List.countP_cons]
        by_cases hx : x.name = name
        · subst hx
          have hzero : rest.countP (fun card => card.name == x.name) = 0 := by
            rw [List.countP_eq_zero]
            intro y hy hbeq
            exact hnd.1 (List.mem_map.mpr ⟨y, hy, beq_iff_eq.mp hbeq⟩)
          simp [hzero]
        · have hbeq : (x.name == name) = false := beq_false_of_ne hx
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih hnd.2
    exact haux cards.toList hnodup
  exact Nat.le_trans hcntLe1 h1

theorem validateDeck_constructed_of_nodup_names (cards : Array CardDef)
    (hle : 60 ≤ cards.size)
    (hnodup : (cards.toList.map CardDef.name).Nodup)
    (hposLimit : ∀ c ∈ cards, match cardDeckCopyLimit? c with | some k => 1 ≤ k | none => True) :
    validateDeck .constructed cards = .ok () :=
  (validateDeck_ok_iff .constructed cards).mpr
    (DeckValid_constructed_of_nodup_names cards hle hnodup hposLimit)

private def distinctNonbasicCard (i : Nat) : CardDef :=
  { name := String.ofList ('C' :: List.replicate i 'a')
    manaCost := ManaCost.ofGeneric 2
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2) }

private theorem distinctNonbasicCard_name_injective {i j : Nat}
    (h : (distinctNonbasicCard i).name = (distinctNonbasicCard j).name) : i = j := by
  unfold distinctNonbasicCard at h
  dsimp only at h
  have hl : ('C' :: List.replicate i 'a') = ('C' :: List.replicate j 'a') := by
    have := congrArg String.toList h
    simpa [String.toList_ofList] using this
  have hlen := congrArg List.length hl
  simp at hlen
  exact hlen

private theorem list_nodup_map_of_injective {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) {ls : List α} (hnd : ls.Nodup) :
    (ls.map f).Nodup := by
  induction ls with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hnd.1 ((hinj y x hfy) ▸ hy)

/-- CR 100.5: Even without basic lands or `deckLimitOverride`, for every `n ≥ 60`
there exists a legal Constructed deck of exact size `n` made purely of distinct
standard non-basic cards. -/
theorem exists_valid_constructed_distinct_nonbasic_deck_of_size (n : Nat) (hle : 60 ≤ n) :
    ∃ cards : Array CardDef,
      cards.size = n ∧
      (∀ c ∈ cards, isBasicLandCard c = false ∧ c.deckLimitOverride = none) ∧
      validateDeck .constructed cards = .ok () ∧
      isLegalDeck .constructed cards = true := by
  let cards : Array CardDef := (Array.range n).map distinctNonbasicCard
  have hsz : cards.size = n := by simp [cards]
  have hnonbasic : ∀ c ∈ cards, isBasicLandCard c = false ∧ c.deckLimitOverride = none := by
    intro c hc
    rw [Array.mem_def] at hc
    simp only [cards, Array.toList_map, List.mem_map] at hc
    rcases hc with ⟨i, _, rfl⟩
    refine ⟨?_, rfl⟩
    unfold distinctNonbasicCard isBasicLandCard CardDef.isLand CardDef.hasSupertype
    simp
  have hnodup : (cards.toList.map CardDef.name).Nodup := by
    have hmap : cards.toList.map CardDef.name =
        (List.range n).map (fun i => (distinctNonbasicCard i).name) := by
      simp [cards, Array.toList_map, Array.toList_range, List.map_map, Function.comp]
    rw [hmap]
    exact list_nodup_map_of_injective (fun a b h => distinctNonbasicCard_name_injective h)
      List.nodup_range
  have hposLim : ∀ c ∈ cards, match cardDeckCopyLimit? c with | some k => 1 ≤ k | none => True := by
    intro c hc
    rcases hnonbasic c hc with ⟨hb, ho⟩
    unfold cardDeckCopyLimit?
    simp [hb, ho]
  have hok : validateDeck .constructed cards = .ok () :=
    validateDeck_constructed_of_nodup_names cards (by omega) hnodup hposLim
  exact ⟨cards, hsz, hnonbasic, hok, (isLegalDeck_eq_true_iff .constructed cards).mpr
    ((validateDeck_ok_iff .constructed cards).mp hok)⟩

/-- CR 100.5: There is no maximum deck size for Constructed decks. -/
theorem no_max_deck_size_constructed :
    ¬ ∃ M : Nat, ∀ cards : Array CardDef, DeckValid .constructed cards → cards.size ≤ M := by
  rintro ⟨M, hM⟩
  have hge : 60 ≤ max 60 (M + 1) := Nat.le_max_left 60 (M + 1)
  rcases exists_valid_constructed_distinct_nonbasic_deck_of_size (max 60 (M + 1)) hge with
    ⟨cards, hsz, _, hok, _⟩
  have hle := hM cards ((validateDeck_ok_iff .constructed cards).mp hok)
  omega

/-- CR 100.5: Appending arbitrarily many basic lands preserves `DeckValid` for
every non-Commander format (`constructed` and `limited`). -/
theorem DeckValid_nonCommander_append_basicLand (fmt : Format)
    {cards : Array CardDef} (land : CardDef) (k : Nat)
    (hbasic : isBasicLandCard land = true)
    (hcompat : ∀ c ∈ cards, c.name = land.name → isBasicLandCard c = true)
    (hvalid : DeckValid fmt cards) :
    DeckValid fmt (cards ++ Array.replicate k land) := by
  cases fmt with
  | limited =>
    exact DeckValid_limited_append (Array.replicate k land) hvalid
  | constructed =>
    refine DeckValid_constructed_append_unlimited hvalid ?_ ?_
    · intro e he
      have heq := (Array.mem_replicate.mp he).2
      subst heq
      exact cardDeckCopyLimit?_of_basicLand hbasic
    · intro e he c hc hname
      have heq := (Array.mem_replicate.mp he).2
      subst heq
      exact cardDeckCopyLimit?_of_basicLand (hcompat c hc hname)

/-- CR 100.5: For every non-Commander format `fmt` and every cardinality
`n ≥ fmt.minDeckSize`, there exists a legal deck of exact size `n`. -/
theorem forall_ge_minDeckSize_exists_valid_deck (fmt : Format) (n : Nat)
    (hle : fmt.minDeckSize ≤ n) :
    ∃ cards : Array CardDef,
      cards.size = n ∧ validateDeck fmt cards = .ok () ∧ isLegalDeck fmt cards = true := by
  cases fmt with
  | limited =>
    exact exists_valid_limited_deck_of_size n hle
  | constructed =>
    rcases exists_valid_constructed_distinct_nonbasic_deck_of_size n hle with
      ⟨cards, hsz, _, hok, hleg⟩
    exact ⟨cards, hsz, hok, hleg⟩

/-- CR 100.5: There is no maximum deck size for any non-Commander format
(`Format.constructed` or `Format.limited`). -/
theorem no_max_deck_size_nonCommander (fmt : Format) :
    ¬ ∃ M : Nat, ∀ cards : Array CardDef, DeckValid fmt cards → cards.size ≤ M := by
  cases fmt with
  | constructed => exact no_max_deck_size_constructed
  | limited => exact no_max_deck_size_limited

theorem no_max_deck_size_validateDeck_nonCommander (fmt : Format) :
    ¬ ∃ M : Nat, ∀ cards : Array CardDef, validateDeck fmt cards = .ok () → cards.size ≤ M := by
  rintro ⟨M, hM⟩
  exact no_max_deck_size_nonCommander fmt
    ⟨M, fun cards hv => hM cards ((validateDeck_ok_iff fmt cards).mpr hv)⟩

/-! ## Section 3: Commander Deck Size Maximum Contrast & CR 101.1 Override (`Deck.lean`, CR 100.5 / 903.5a / 101.1) -/

namespace CommanderDeckError

theorem wrongDeckSize_exact_message (got req : Nat) :
    (CommanderDeckError.wrongDeckSize got req false).message =
      s!"Commander deck has {got} cards (including commanders); must be exactly {req} (CR 903.5a)" := rfl

theorem wrongDeckSize_min_message (got req : Nat) :
    (CommanderDeckError.wrongDeckSize got req true).message =
      s!"Commander deck has {got} cards (including commanders); minimum is {req}" := rfl

end CommanderDeckError

private theorem hasNoMaxSize_false_of_forall {commanders : Array CardDef}
    (hno : ∀ cmd ∈ commanders, cmd.rulebreaker? ≠ some .noMaxDeckSize)
    (p : RulebreakerSpec → Bool)
    (hp : ∀ rb, rb ≠ .noMaxDeckSize → p rb = false) :
    (commanders.filterMap CardDef.rulebreaker?).any p = false := by
  rw [Array.any_eq_false]
  intro i hi
  have hmem : (commanders.filterMap CardDef.rulebreaker?)[i]'hi ∈
      commanders.filterMap CardDef.rulebreaker? := Array.getElem_mem hi
  rw [Array.mem_def, Array.toList_filterMap, List.mem_filterMap] at hmem
  rcases hmem with ⟨cmd, hcmdList, hrb⟩
  have hne := hno cmd (Array.mem_def.mpr hcmdList)
  have hneSpec : (commanders.filterMap CardDef.rulebreaker?)[i]'hi ≠ .noMaxDeckSize := by
    intro heq
    rw [heq] at hrb
    exact hne hrb
  rw [hp _ hneSpec]
  simp

/-- CR 100.5 / 903.5a contrast: Standard Commander decks (without a CR 101.1
`RulebreakerSpec.noMaxDeckSize` override) must contain **exactly** 100 cards
including commanders. -/
theorem CommanderDeckValid_standard_exact_100 {commanders cards : Array CardDef}
    {extraColor? : Option Color}
    (hno : ∀ cmd ∈ commanders, cmd.rulebreaker? ≠ some .noMaxDeckSize)
    (hvalid : CommanderDeckValid commanders cards extraColor?) :
    commanders.size + cards.size = 100 := by
  have hsz := hvalid.2.2.2.2.1
  rw [hasNoMaxSize_false_of_forall hno _ (fun rb hne => by cases rb <;> simp at hne ⊢)] at hsz
  simpa using hsz

theorem validateCommanderDeck_standard_exact_100 {commanders cards : Array CardDef}
    {extraColor? : Option Color}
    (hno : ∀ cmd ∈ commanders, cmd.rulebreaker? ≠ some .noMaxDeckSize)
    (hok : validateCommanderDeck commanders cards extraColor? = .ok ()) :
    commanders.size + cards.size = 100 :=
  CommanderDeckValid_standard_exact_100 hno
    ((validateCommanderDeck_ok_iff commanders cards extraColor?).mp hok)

theorem validateCommanderDeck_standard_max_100 {commanders cards : Array CardDef}
    {extraColor? : Option Color}
    (hno : ∀ cmd ∈ commanders, cmd.rulebreaker? ≠ some .noMaxDeckSize)
    (hok : validateCommanderDeck commanders cards extraColor? = .ok ()) :
    commanders.size + cards.size ≤ 100 :=
  Nat.le_of_eq (validateCommanderDeck_standard_exact_100 hno hok)

/-- CR 100.5 / 903.5a contrast: Standard Commander decks *do* have a maximum
deck size (`M = 100`), in sharp contrast with `no_max_deck_size_nonCommander`. -/
theorem standard_commander_has_max_100 :
    ∃ M : Nat, ∀ (commanders cards : Array CardDef) (extraColor? : Option Color),
      (∀ cmd ∈ commanders, cmd.rulebreaker? ≠ some .noMaxDeckSize) →
      CommanderDeckValid commanders cards extraColor? →
      commanders.size + cards.size ≤ M :=
  ⟨100, fun _ _ _ hno hvalid => Nat.le_of_eq (CommanderDeckValid_standard_exact_100 hno hvalid)⟩

private theorem checkEligibleCommanders_ok_of_forall :
    ∀ (cs : List CardDef), (∀ c ∈ cs, isEligibleCommander c = true) →
      checkEligibleCommanders cs = .ok ()
  | [], _ => rfl
  | c :: rest, h => by
    unfold checkEligibleCommanders
    have hc : isEligibleCommander c = true := h c List.mem_cons_self
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact checkEligibleCommanders_ok_of_forall rest (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- CR 100.5 / 903.5a contrast: A standard eligible Commander deck with more
than 100 cards is rejected with `.error (.wrongDeckSize totalSize 100 false)`. -/
theorem validateCommanderDeck_standard_gt_100_error
    (commanders cards : Array CardDef) (extraColor? : Option Color := none)
    (hpos : 0 < commanders.size) (hle2 : commanders.size ≤ 2)
    (hpart : ∀ (h2 : commanders.size = 2),
      canPartnerCommanders (commanders[0]'(by omega)) (commanders[1]'(by omega)) = true)
    (helig : ∀ cmd ∈ commanders, isEligibleCommander cmd = true)
    (hno : ∀ cmd ∈ commanders, cmd.rulebreaker? ≠ some .noMaxDeckSize)
    (hgt : 100 < commanders.size + cards.size) :
    validateCommanderDeck commanders cards extraColor? =
      .error (.wrongDeckSize (commanders.size + cards.size) 100 false) := by
  unfold validateCommanderDeck
  have hnotEmpty : commanders.isEmpty = false := array_isEmpty_false_of_pos hpos
  have hnotGt2 : ¬(commanders.size > 2) := by omega
  have helOk : checkEligibleCommanders commanders.toList = .ok () :=
    checkEligibleCommanders_ok_of_forall commanders.toList
      (fun c hc => helig c (Array.mem_def.mpr hc))
  have hne100 : (commanders.size + cards.size != 100) = true := bne_iff_ne.mpr (by omega)
  simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, hnotGt2, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw]
  by_cases h2 : commanders.size = 2
  · have hp := hpart h2
    simp only [dite_eq_left h2, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, helOk]
    rw [hasNoMaxSize_false_of_forall hno _ (fun rb hne => by cases rb <;> simp at hne ⊢)]
    simp only [Bool.false_eq_true, ↓reduceIte, hne100]
  · simp only [dite_eq_right h2, helOk]
    rw [hasNoMaxSize_false_of_forall hno _ (fun rb hne => by cases rb <;> simp at hne ⊢)]
    simp only [Bool.false_eq_true, ↓reduceIte, hne100]

/-- CR 903.5a: A standard eligible Commander deck with fewer than 100 cards is
rejected with `.error (.wrongDeckSize totalSize 100 false)`. -/
theorem validateCommanderDeck_standard_lt_100_error
    (commanders cards : Array CardDef) (extraColor? : Option Color := none)
    (hpos : 0 < commanders.size) (hle2 : commanders.size ≤ 2)
    (hpart : ∀ (h2 : commanders.size = 2),
      canPartnerCommanders (commanders[0]'(by omega)) (commanders[1]'(by omega)) = true)
    (helig : ∀ cmd ∈ commanders, isEligibleCommander cmd = true)
    (hno : ∀ cmd ∈ commanders, cmd.rulebreaker? ≠ some .noMaxDeckSize)
    (hlt : commanders.size + cards.size < 100) :
    validateCommanderDeck commanders cards extraColor? =
      .error (.wrongDeckSize (commanders.size + cards.size) 100 false) := by
  unfold validateCommanderDeck
  have hnotEmpty : commanders.isEmpty = false := array_isEmpty_false_of_pos hpos
  have hnotGt2 : ¬(commanders.size > 2) := by omega
  have helOk : checkEligibleCommanders commanders.toList = .ok () :=
    checkEligibleCommanders_ok_of_forall commanders.toList
      (fun c hc => helig c (Array.mem_def.mpr hc))
  have hne100 : (commanders.size + cards.size != 100) = true := bne_iff_ne.mpr (by omega)
  simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, hnotGt2, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw]
  by_cases h2 : commanders.size = 2
  · have hp := hpart h2
    simp only [dite_eq_left h2, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, helOk]
    rw [hasNoMaxSize_false_of_forall hno _ (fun rb hne => by cases rb <;> simp at hne ⊢)]
    simp only [Bool.false_eq_true, ↓reduceIte, hne100]
  · simp only [dite_eq_right h2, helOk]
    rw [hasNoMaxSize_false_of_forall hno _ (fun rb hne => by cases rb <;> simp at hne ⊢)]
    simp only [Bool.false_eq_true, ↓reduceIte, hne100]

private theorem hasNoMaxSize_true_of_exists {commanders : Array CardDef}
    (hex : ∃ cmd ∈ commanders, cmd.rulebreaker? = some .noMaxDeckSize)
    (p : RulebreakerSpec → Bool) (hp : p .noMaxDeckSize = true) :
    (commanders.filterMap CardDef.rulebreaker?).any p = true := by
  rcases hex with ⟨cmd, hcmd, hrb⟩
  have hmem : RulebreakerSpec.noMaxDeckSize ∈ commanders.filterMap CardDef.rulebreaker? := by
    rw [Array.mem_def, Array.toList_filterMap, List.mem_filterMap]
    exact ⟨cmd, Array.mem_def.mp hcmd, hrb⟩
  rw [Array.any_eq_true]
  obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp hmem
  exact ⟨i, hi, by rw [heq, hp]⟩

/-- CR 100.5 / 101.1: When a commander carries `RulebreakerSpec.noMaxDeckSize`,
Commander validation lifts the 100-card maximum to a 100-card minimum deck size. -/
theorem CommanderDeckValid_noMaxDeckSize_min_100 {commanders cards : Array CardDef}
    {extraColor? : Option Color}
    (hex : ∃ cmd ∈ commanders, cmd.rulebreaker? = some .noMaxDeckSize)
    (hvalid : CommanderDeckValid commanders cards extraColor?) :
    100 ≤ commanders.size + cards.size := by
  have hsz := hvalid.2.2.2.2.1
  rw [hasNoMaxSize_true_of_exists hex _ rfl] at hsz
  simpa using hsz

theorem validateCommanderDeck_noMaxDeckSize_min_100 {commanders cards : Array CardDef}
    {extraColor? : Option Color}
    (hex : ∃ cmd ∈ commanders, cmd.rulebreaker? = some .noMaxDeckSize)
    (hok : validateCommanderDeck commanders cards extraColor? = .ok ()) :
    100 ≤ commanders.size + cards.size :=
  CommanderDeckValid_noMaxDeckSize_min_100 hex
    ((validateCommanderDeck_ok_iff commanders cards extraColor?).mp hok)

theorem validateCommanderDeck_noMaxDeckSize_lt_100_error
    (commanders cards : Array CardDef) (extraColor? : Option Color := none)
    (hpos : 0 < commanders.size) (hle2 : commanders.size ≤ 2)
    (hpart : ∀ (h2 : commanders.size = 2),
      canPartnerCommanders (commanders[0]'(by omega)) (commanders[1]'(by omega)) = true)
    (helig : ∀ cmd ∈ commanders, isEligibleCommander cmd = true)
    (hex : ∃ cmd ∈ commanders, cmd.rulebreaker? = some .noMaxDeckSize)
    (hlt : commanders.size + cards.size < 100) :
    validateCommanderDeck commanders cards extraColor? =
      .error (.wrongDeckSize (commanders.size + cards.size) 100 true) := by
  unfold validateCommanderDeck
  have hnotEmpty : commanders.isEmpty = false := array_isEmpty_false_of_pos hpos
  have hnotGt2 : ¬(commanders.size > 2) := by omega
  have helOk : checkEligibleCommanders commanders.toList = .ok () :=
    checkEligibleCommanders_ok_of_forall commanders.toList
      (fun c hc => helig c (Array.mem_def.mpr hc))
  simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, hnotGt2, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw]
  by_cases h2 : commanders.size = 2
  · have hp := hpart h2
    simp only [dite_eq_left h2, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, helOk]
    rw [hasNoMaxSize_true_of_exists hex _ rfl]
    simp only [↓reduceIte, hlt]
  · simp only [dite_eq_right h2, helOk]
    rw [hasNoMaxSize_true_of_exists hex _ rfl]
    simp only [↓reduceIte, hlt]

/-- CR 100.5 / 101.1: With an eligible commander carrying `RulebreakerSpec.noMaxDeckSize`
and any colorless basic land `land` with a name distinct from `cmd.name`, Commander
decks of arbitrary size `1 + n ≥ 100` pass `validateCommanderDeck`. -/
theorem validateCommanderDeck_noMaxDeckSize_unbounded (cmd land : CardDef) (n : Nat)
    (helig : isEligibleCommander cmd = true)
    (hrb : cmd.rulebreaker? = some .noMaxDeckSize)
    (hcmdLim : match commanderDeckCopyLimit? cmd with | some k => 1 ≤ k | none => True)
    (hbasic : isBasicLandCard land = true)
    (hlandCI : cardFullColorIdentity land = ColorSet.empty)
    (hnameNe : cmd.name ≠ land.name)
    (hn : 99 ≤ n) :
    validateCommanderDeck #[cmd] (Array.replicate n land) = .ok () := by
  rw [validateCommanderDeck_ok_iff]
  unfold CommanderDeckValid
  dsimp only
  have hdirLand : ∀ (b : Bool) (rbs : Array RulebreakerSpec),
      cardDirectlyAllowedInCommanderCI (commanderColorIdentity #[cmd] none) b rbs land = true := by
    intro b rbs
    unfold cardDirectlyAllowedInCommanderCI
    rw [hlandCI, colorSetSubset_empty_ds]
    rfl
  have hextraEmpty : ∀ (b : Bool) (rbs : Array RulebreakerSpec),
      ((Array.replicate n land).toList.filter fun card =>
        !cardDirectlyAllowedInCommanderCI (commanderColorIdentity #[cmd] none) b rbs card) = [] := by
    intro b rbs
    rw [List.filter_eq_nil_iff]
    intro card hmem
    rw [Array.toList_replicate] at hmem
    have hcardEq : card = land := (List.mem_replicate.mp hmem).2
    subst hcardEq
    simp only [hdirLand b rbs, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
  refine ⟨by simp, by simp, fun _ _ h => by simp at h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hcEq : c = cmd := by simpa using hc
    subst hcEq
    exact helig
  · rw [hasNoMaxSize_true_of_exists ⟨cmd, by simp, hrb⟩ _ rfl]
    simp only [↓reduceIte, Array.size_singleton, Array.size_replicate]
    omega
  · intro name c maxAllowed hfind hlim
    have hfindMem : c ∈ (#[cmd] ++ Array.replicate n land) := Array.mem_of_find?_eq_some hfind
    have hfindName : c.name = name := beq_iff_eq.mp
      (Array.find?_some (p := fun (card : CardDef) => card.name == name) hfind)
    have hcases : c = cmd ∨ c = land := by
      rw [Array.mem_append] at hfindMem
      rcases hfindMem with h1 | h2
      · left; simpa using h1
      · right; exact (Array.mem_replicate.mp h2).2
    rcases hcases with rfl | rfl
    · have hmaxPos : 1 ≤ maxAllowed := by simpa [hlim] using hcmdLim
      have hcntLand : (Array.replicate n land).toList.countP (fun card => card.name == name) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hbeq
        rw [Array.toList_replicate] at hx
        have hxEq : x = land := (List.mem_replicate.mp hx).2
        subst hxEq
        have := beq_iff_eq.mp hbeq
        exact hnameNe (hfindName.trans this.symm)
      rw [Array.toList_append, List.countP_append, hcntLand, Nat.add_zero]
      simp [hfindName, hmaxPos]
    · unfold commanderDeckCopyLimit? at hlim
      simp [hbasic] at hlim
  · intro _ h; cases h
  · intro card hmem
    rw [hextraEmpty] at hmem
    cases hmem
  · intro hne
    exact False.elim (hne (hextraEmpty _ _))

/-- CR 100.5 / 101.1: A Commander deck whose commander carries
`RulebreakerSpec.noMaxDeckSize` overrides the 100-card maximum deck size. -/
theorem no_max_deck_size_commander_with_rulebreaker :
    ¬ ∃ M : Nat, ∀ (commanders cards : Array CardDef),
      CommanderDeckValid commanders cards none →
      commanders.size + cards.size ≤ M := by
  rintro ⟨M, hM⟩
  let cmd : CardDef :=
    { name := "Unbounded Architect"
      manaCost := ManaCost.ofGeneric 4
      supertypes := #[.legendary]
      types := #[.artifact, .creature]
      power := some (.fixed 4)
      toughness := some (.fixed 4)
      staticAbilities := #[.ruleModifying none (.play (.rulebreaker .noMaxDeckSize))] }
  let land : CardDef :=
    { name := "Wastes"
      supertypes := #[.basic]
      types := #[.land] }
  let n : Nat := max 99 M
  have hcmdElig : isEligibleCommander cmd = true := by
    unfold isEligibleCommander isCreatureOutsideBattlefield CardDef.hasSupertype
      CardDef.isCreature CardDef.hasType
    simp [cmd]
    decide
  have hcmdRb : cmd.rulebreaker? = some .noMaxDeckSize := by
    unfold CardDef.rulebreaker?
    simp [cmd, RuleModification.flatten]
  have hcmdLim : match commanderDeckCopyLimit? cmd with | some k => 1 ≤ k | none => True := by
    have hcl : commanderDeckCopyLimit? cmd = some 1 := by
      unfold commanderDeckCopyLimit? isBasicLandCard CardDef.isLand CardDef.hasType CardDef.hasSupertype
      simp [cmd]
      decide
    rw [hcl]
    exact Nat.le_refl 1
  have hlandBasic : isBasicLandCard land = true := by
    unfold isBasicLandCard CardDef.isLand CardDef.hasType CardDef.hasSupertype
    simp [land]
    decide
  have hlandCI : cardFullColorIdentity land = ColorSet.empty := rfl
  have hok : validateCommanderDeck #[cmd] (Array.replicate n land) = .ok () :=
    validateCommanderDeck_noMaxDeckSize_unbounded cmd land n
      hcmdElig hcmdRb hcmdLim hlandBasic hlandCI (by decide) (Nat.le_max_left 99 M)
  have hle := hM #[cmd] (Array.replicate n land) ((validateCommanderDeck_ok_iff _ _ _).mp hok)
  simp only [Array.size_singleton, Array.size_replicate] at hle
  have hgeM : M ≤ n := Nat.le_max_right 99 M
  omega

theorem RulebreakerSpec.applyTextChanges_noMaxDeckSize (tc : Array TextChange) :
    HasTextChange.applyTextChanges tc RulebreakerSpec.noMaxDeckSize = .noMaxDeckSize := by
  unfold HasTextChange.applyTextChanges instHasTextChangeRulebreakerSpec
  dsimp only
  split <;> rfl

/-! ## Section 4: Runtime Game Startup, Unbounded Library Materialization, Shuffling & `startingDeckSize` (`Start.lean`, `ProposalResume.lean`, `Rng.lean`, `Layers/EvalExprViews.lean`, CR 100.5 / 100.2a–b) -/

namespace Start

/-- CR 100.5: `Start.materializeSeat` rejects any seat whose deck has fewer
than `g.format.minDeckSize` cards. -/
theorem materializeSeat_lt_minDeckSize_error (g : Game) (seatIdx : Nat) (seat : Seat)
    (teamSize : Nat := 1) (hlt : seat.deck.size < g.format.minDeckSize) :
    (materializeSeat g seatIdx seat teamSize).isOk = false := by
  unfold materializeSeat
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    rw [validateDeck_lt_minDeckSize_error g.format seat.deck hlt]
    simp [throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

theorem materializeAllSeatsLoop_seat_tooSmall_error (cfg : StartConfig) (g : Game) (i : Nat)
    (hex : ∃ j, i ≤ j ∧ ∃ hj : j < cfg.seats.size, (cfg.seats[j]'hj).deck.size < g.format.minDeckSize) :
    (materializeAllSeatsLoop cfg g i).isOk = false := by
  unfold materializeAllSeatsLoop
  rcases hex with ⟨j, hij, hj, hlt⟩
  have hi : i < cfg.seats.size := Nat.lt_of_le_of_lt hij hj
  simp only [hi, ↓reduceDIte]
  cases hm : materializeSeat g i (cfg.seats[i]'hi) (seatTeamSize cfg.seats i) with
  | error e => rfl
  | ok g1 =>
    have hdeckI := materializeSeat_ok_deckValid hm
    have hne : i ≠ j := by
      intro heq
      subst heq
      have := hdeckI.1
      omega
    have hfmt1 : g1.format = g.format := materializeSeat_preserves_format hm
    exact materializeAllSeatsLoop_seat_tooSmall_error cfg g1 (i + 1)
      ⟨j, by omega, hj, by rw [hfmt1]; exact hlt⟩
termination_by cfg.seats.size - i

theorem materializeAllSeats_seat_tooSmall_error (cfg : StartConfig) (g : Game)
    (seat : Seat) (hmem : seat ∈ cfg.seats) (hlt : seat.deck.size < g.format.minDeckSize) :
    (materializeAllSeats cfg g).isOk = false := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hmem
  exact materializeAllSeatsLoop_seat_tooSmall_error cfg g 0 ⟨j, Nat.zero_le j, hj, hlt⟩

/-- CR 100.5: Every game started by `Start.startWithRng` (whether random or
`--norandom`) satisfies `cfg.format.minDeckSize ≤ seat.deck.size` for every seat. -/
theorem startWithRng_ok_all_decks_ge_minDeckSize (cfg : StartConfig) (g : Game) (rng : Rng)
    (h : startWithRng cfg = .ok (g, rng)) :
    ∀ seat ∈ cfg.seats, cfg.format.minDeckSize ≤ seat.deck.size := by
  intro seat hmem
  exact ((startWithRng_ok_decks_valid cfg g rng h).2 seat hmem).1

theorem start_ok_all_decks_ge_minDeckSize (cfg : StartConfig) (g : Game)
    (h : start cfg = .ok g) :
    ∀ seat ∈ cfg.seats, cfg.format.minDeckSize ≤ seat.deck.size := by
  unfold start at h
  cases hs : startWithRng cfg with
  | error e => simp [hs, Functor.map, Except.map] at h
  | ok p => exact startWithRng_ok_all_decks_ge_minDeckSize cfg p.1 p.2 hs

/-- CR 100.5: If any seat's deck has fewer than `cfg.format.minDeckSize` cards,
`Start.startWithRng` rejects the configuration (regardless of `cfg.norandom`). -/
theorem startWithRng_seat_tooSmall_error (cfg : StartConfig)
    (seat : Seat) (hmem : seat ∈ cfg.seats) (hlt : seat.deck.size < cfg.format.minDeckSize) :
    (startWithRng cfg).isOk = false := by
  cases hs : startWithRng cfg with
  | error e => rfl
  | ok p =>
    have hge := startWithRng_ok_all_decks_ge_minDeckSize cfg p.1 p.2 hs seat hmem
    omega

theorem start_seat_tooSmall_error (cfg : StartConfig)
    (seat : Seat) (hmem : seat ∈ cfg.seats) (hlt : seat.deck.size < cfg.format.minDeckSize) :
    (start cfg).isOk = false := by
  unfold start
  cases hs : startWithRng cfg with
  | error e => rfl
  | ok p =>
    have hge := startWithRng_ok_all_decks_ge_minDeckSize cfg p.1 p.2 hs seat hmem
    omega

private theorem setPhasedFields_players_eq_ds (st : Game) (oid : ObjectId)
    (p1 : Option Nat) (p2 : Option PlayerId) :
    (Game.setPhasedFields st oid p1 p2).players = st.players := by
  unfold Game.setPhasedFields; split <;> rfl

private theorem updatePhasedOutTracking_players_eq_ds (g0 g1 : Game) (c : GameChange)
    (ev : Option Nat) :
    (Game.updatePhasedOutTracking g0 g1 c ev).players = g1.players := by
  unfold Game.updatePhasedOutTracking
  split
  · split
    · dsimp only; exact setPhasedFields_players_eq_ds ..
    · rfl
  · split
    · rfl
    · dsimp only; split
      · split
        · exact setPhasedFields_players_eq_ds ..
        · rw [setPhasedFields_players_eq_ds, setPhasedFields_players_eq_ds]
      · rw [setPhasedFields_players_eq_ds, setPhasedFields_players_eq_ds]
  · split
    · rfl
    · dsimp only; rw [setPhasedFields_players_eq_ds, setPhasedFields_players_eq_ds]
  · split
    · dsimp only; split
      · exact setPhasedFields_players_eq_ds ..
      · rw [setPhasedFields_players_eq_ds, setPhasedFields_players_eq_ds]
    · split
      · exact setPhasedFields_players_eq_ds ..
      · rfl
  · rfl

private theorem syncBattlefieldControlChanges_players_eq_ds (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat := none) :
    (Game.syncBattlefieldControlChanges g2 c preBf evIdx?).players = g2.players := by
  unfold Game.syncBattlefieldControlChanges
  extract_lets nonInitMatId?
  rw [← Array.foldl_toList]
  generalize (g2.zoneObjects .battlefield).toList = xs
  have hfold : ∀ (ls : List GameObject) (acc : Game),
      (ls.foldl (Game.syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) acc).players =
        acc.players := by
    intro ls; induction ls with
    | nil => intro acc; rfl
    | cons o' rest ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      unfold Game.syncBattlefieldControlChangesStep
      extract_lets res sick' cc' echo' echoIdx'
      split
      · split <;> rfl
      · rfl
  exact hfold xs g2

private theorem applyChange_players_eq_of_step_ds (g : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    (g.applyChange c evIdx?).players =
      (match c with
       | .rules r => g.applyRulesEvent r evIdx?
       | .engine e => g.applyEngineChange e evIdx?).players := by
  unfold Game.applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hstep : g1'.players = g1.players := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => rfl
    | some p => dsimp only; split <;> rfl
  have hg2 : g2.players = g1'.players := updatePhasedOutTracking_players_eq_ds g g1' c evIdx?
  split
  · rw [hg2, hstep]; rfl
  · rw [syncBattlefieldControlChanges_players_eq_ds g2 c preBf evIdx?, hg2, hstep]; rfl

private theorem setPhasedFields_format_eq_ds (st : Game) (oid : ObjectId)
    (p1 : Option Nat) (p2 : Option PlayerId) :
    (Game.setPhasedFields st oid p1 p2).format = st.format := by
  unfold Game.setPhasedFields; split <;> rfl

private theorem updatePhasedOutTracking_format_eq_ds (g0 g1 : Game) (c : GameChange)
    (ev : Option Nat) :
    (Game.updatePhasedOutTracking g0 g1 c ev).format = g1.format := by
  unfold Game.updatePhasedOutTracking
  split
  · split
    · dsimp only; exact setPhasedFields_format_eq_ds ..
    · rfl
  · split
    · rfl
    · dsimp only; split
      · split
        · exact setPhasedFields_format_eq_ds ..
        · rw [setPhasedFields_format_eq_ds, setPhasedFields_format_eq_ds]
      · rw [setPhasedFields_format_eq_ds, setPhasedFields_format_eq_ds]
  · split
    · rfl
    · dsimp only; rw [setPhasedFields_format_eq_ds, setPhasedFields_format_eq_ds]
  · split
    · dsimp only; split
      · exact setPhasedFields_format_eq_ds ..
      · rw [setPhasedFields_format_eq_ds, setPhasedFields_format_eq_ds]
    · split
      · exact setPhasedFields_format_eq_ds ..
      · rfl
  · rfl

private theorem syncBattlefieldControlChanges_format_eq_ds (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat := none) :
    (Game.syncBattlefieldControlChanges g2 c preBf evIdx?).format = g2.format := by
  unfold Game.syncBattlefieldControlChanges
  extract_lets nonInitMatId?
  rw [← Array.foldl_toList]
  generalize (g2.zoneObjects .battlefield).toList = xs
  have hfold : ∀ (ls : List GameObject) (acc : Game),
      (ls.foldl (Game.syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) acc).format =
        acc.format := by
    intro ls; induction ls with
    | nil => intro acc; rfl
    | cons o' rest ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      unfold Game.syncBattlefieldControlChangesStep
      extract_lets res sick' cc' echo' echoIdx'
      split
      · split <;> rfl
      · rfl
  exact hfold xs g2

private theorem applyChange_format_eq_of_step_ds (g : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    (g.applyChange c evIdx?).format =
      (match c with
       | .rules r => g.applyRulesEvent r evIdx?
       | .engine e => g.applyEngineChange e evIdx?).format := by
  unfold Game.applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hstep : g1'.format = g1.format := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => rfl
    | some p => dsimp only; split <;> rfl
  have hg2 : g2.format = g1'.format := updatePhasedOutTracking_format_eq_ds g g1' c evIdx?
  split
  · rw [hg2, hstep]; rfl
  · rw [syncBattlefieldControlChanges_format_eq_ds g2 c preBf evIdx?, hg2, hstep]; rfl

private theorem setPhasedFields_pending_eq_ds (st : Game) (oid : ObjectId)
    (p1 : Option Nat) (p2 : Option PlayerId) :
    (Game.setPhasedFields st oid p1 p2).pending = st.pending := by
  unfold Game.setPhasedFields; split <;> rfl

private theorem updatePhasedOutTracking_pending_eq_ds (g0 g1 : Game) (c : GameChange)
    (ev : Option Nat) :
    (Game.updatePhasedOutTracking g0 g1 c ev).pending = g1.pending := by
  unfold Game.updatePhasedOutTracking
  split
  · split
    · dsimp only; exact setPhasedFields_pending_eq_ds ..
    · rfl
  · split
    · rfl
    · dsimp only; split
      · split
        · exact setPhasedFields_pending_eq_ds ..
        · rw [setPhasedFields_pending_eq_ds, setPhasedFields_pending_eq_ds]
      · rw [setPhasedFields_pending_eq_ds, setPhasedFields_pending_eq_ds]
  · split
    · rfl
    · dsimp only; rw [setPhasedFields_pending_eq_ds, setPhasedFields_pending_eq_ds]
  · split
    · dsimp only; split
      · exact setPhasedFields_pending_eq_ds ..
      · rw [setPhasedFields_pending_eq_ds, setPhasedFields_pending_eq_ds]
    · split
      · exact setPhasedFields_pending_eq_ds ..
      · rfl
  · rfl

private theorem syncBattlefieldControlChanges_pending_eq_ds (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat := none) :
    (Game.syncBattlefieldControlChanges g2 c preBf evIdx?).pending = g2.pending := by
  unfold Game.syncBattlefieldControlChanges
  extract_lets nonInitMatId?
  rw [← Array.foldl_toList]
  generalize (g2.zoneObjects .battlefield).toList = xs
  have hfold : ∀ (ls : List GameObject) (acc : Game),
      (ls.foldl (Game.syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) acc).pending =
        acc.pending := by
    intro ls; induction ls with
    | nil => intro acc; rfl
    | cons o' rest ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      unfold Game.syncBattlefieldControlChangesStep
      extract_lets res sick' cc' echo' echoIdx'
      split
      · split <;> rfl
      · rfl
  exact hfold xs g2

private theorem applyChange_pending_eq_of_step_ds (g : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    (g.applyChange c evIdx?).pending =
      (match c with
       | .rules r => g.applyRulesEvent r evIdx?
       | .engine e => g.applyEngineChange e evIdx?).pending := by
  unfold Game.applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hstep : g1'.pending = g1.pending := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => rfl
    | some p => dsimp only; split <;> rfl
  have hg2 : g2.pending = g1'.pending := updatePhasedOutTracking_pending_eq_ds g g1' c evIdx?
  split
  · rw [hg2, hstep]; rfl
  · rw [syncBattlefieldControlChanges_pending_eq_ds g2 c preBf evIdx?, hg2, hstep]; rfl

private theorem change_preserves_players_eq_ds {g : Game} {c : EngineChange}
    (hne : ∀ obj lp init, c ≠ .materializeObject obj lp init)
    (hstep : ∀ (st : Game) (ev : Option Nat), (st.applyEngineChange c ev).players = st.players) :
    (g.change c).players = g.players := by
  unfold Game.change
  rw [Game.applyEngineEvent_of_ne_materialize g g.turnNumber c none hne,
      applyChange_players_eq_of_step_ds]
  exact hstep _ _

private theorem change_preserves_format_eq_ds {g : Game} {c : EngineChange}
    (hne : ∀ obj lp init, c ≠ .materializeObject obj lp init)
    (hstep : ∀ (st : Game) (ev : Option Nat), (st.applyEngineChange c ev).format = st.format) :
    (g.change c).format = g.format := by
  unfold Game.change
  rw [Game.applyEngineEvent_of_ne_materialize g g.turnNumber c none hne,
      applyChange_format_eq_of_step_ds]
  exact hstep _ _

private theorem change_startingPlayer_preserves_coreInv_ds {g : Game} (p : PlayerId)
    (hinv : g.CoreInv) :
    (g.change (.startingPlayer p)).CoreInv :=
  Game.change_trivial_coreInv hinv (fun _ _ _ h => nomatch h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem allocObject_command_players_eq_ds (g : Game) (card : CardDef) (pid : PlayerId) :
    (g.allocObject card pid .command (isCommander := true)).1.players = g.players := by
  unfold Game.allocObject Game.change Game.applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_players_eq_of_step_ds]
  unfold Game.applyEngineChange Game.applyObjectOrStackChange Game.applyMaterializeObject
    Game.insertIntoZoneList
  dsimp only
  exact (Game.putObject_unchanged_fields _ _).1

private theorem foldl_allocObject_command_players_eq_ds (cards : Array CardDef) (g : Game)
    (pid : PlayerId) :
    (cards.foldl (fun g c => (g.allocObject c pid .command (isCommander := true)).1) g).players =
      g.players := by
  rw [← Array.foldl_toList]
  induction cards.toList generalizing g with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rw [ih, allocObject_command_players_eq_ds]

private theorem fresh_objectId_not_mem_library_ds {g : Game} (hinv : g.CoreInv)
    {pl : Player} (hpl : pl ∈ g.players) {id : ObjectId} (hid : id ∈ pl.library) :
    (id != ⟨g.nextObjectId⟩) = true := by
  have hhas : g.HasObject id := (hinv.ownedZonesIntegrity pl hpl).1 id hid
  have hmem : ∃ o ∈ g.objects, o.id = id :=
    (Game.hasObject_iff_mem hinv.indexObjectsValid hinv.distinctIds id).mp hhas
  rcases hmem with ⟨o, hoMem, hoId⟩
  have hlt : o.id.raw < g.nextObjectId := hinv.objIdBounds o hoMem
  rw [bne_iff_ne]
  intro heq
  rw [heq] at hoId
  have hraw : o.id.raw = g.nextObjectId := congrArg ObjectId.raw hoId
  omega

private theorem allocObject_library_spec_ds {g : Game} (card : CardDef) (pid : PlayerId)
    (hpid : pid.idx < g.players.size) (hinv : g.CoreInv) :
    let g' := (g.allocObject card pid (.library pid)).1
    g'.CoreInv ∧
    g'.players.size = g.players.size ∧
    ∀ (j : Nat) (hj : j < g.players.size) (hj' : j < g'.players.size),
      (g'.players[j]'hj').lost = (g.players[j]'hj).lost ∧
      (g'.players[j]'hj').leftTheGame = (g.players[j]'hj).leftTheGame ∧
      (g'.players[j]'hj').startingDeckSize = (g.players[j]'hj).startingDeckSize ∧
      (g'.players[j]'hj').library.size =
        if j = pid.idx then (g.players[j]'hj).library.size + 1
        else (g.players[j]'hj).library.size := by
  dsimp only
  have hinv' : (g.allocObject card pid (.library pid)).1.CoreInv :=
    Game.allocObject_preserves_coreInv card pid (.library pid) (hinv := hinv)
  have hsz' : (g.allocObject card pid (.library pid)).1.players.size = g.players.size :=
    Game.allocObject_players_size g card pid (.library pid)
  refine ⟨hinv', hsz', fun j hj hj' => ?_⟩
  have hplEq : (g.allocObject card pid (.library pid)).1.players =
      g.players.set pid.idx
        { g.players[pid.idx]'hpid with
          library := ((g.players[pid.idx]'hpid).library.filter (· != ⟨g.nextObjectId⟩)).push ⟨g.nextObjectId⟩ }
        hpid := by
    unfold Game.allocObject Game.change Game.applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_players_eq_of_step_ds]
    unfold Game.applyEngineChange Game.applyObjectOrStackChange Game.applyMaterializeObject
      Game.insertIntoZoneList Game.modifyPlayer
    dsimp only
    generalize hputEq : Game.putObject _ _ = gPut
    have hputPlayers : gPut.players = g.players := by
      rw [← hputEq]
      exact (Game.putObject_unchanged_fields _ _).1
    have hlt : pid.idx < gPut.players.size := by rw [hputPlayers]; exact hpid
    simp only [hlt, ↓reduceDIte]
    apply Array.ext
    · simp [hputPlayers]
    · intro k hk1 hk2
      by_cases hkp : k = pid.idx
      · subst hkp
        simp only [Array.getElem_set_self]
        have hget : gPut.players[pid.idx]'hlt = g.players[pid.idx]'hpid := by simp [hputPlayers]
        simp [hget]
      · have hk : k < g.players.size := by simpa using hk2
        have hkPut : k < gPut.players.size := by rw [hputPlayers]; exact hk
        rw [Array.getElem_set_ne (h := Ne.symm hkp) (pj := hkPut),
            Array.getElem_set_ne (h := Ne.symm hkp) (pj := hk)]
        simp [hputPlayers]
  have hfilt : (g.players[pid.idx]'hpid).library.filter (· != ⟨g.nextObjectId⟩) =
      (g.players[pid.idx]'hpid).library :=
    array_filter_eq_self_of_forall_ds _ _ (fun id hid =>
      fresh_objectId_not_mem_library_ds hinv (Array.getElem_mem hpid) hid)
  have hget' : ((g.allocObject card pid (.library pid)).1.players[j]'hj') =
      (g.players.set pid.idx
        { g.players[pid.idx]'hpid with
          library := (g.players[pid.idx]'hpid).library.push ⟨g.nextObjectId⟩ }
        hpid)[j]'(by simp [hj]) := by
    simp [hplEq, hfilt]
  rw [hget']
  by_cases hjp : j = pid.idx
  · subst hjp
    simp
  · rw [Array.getElem_set_ne (h := Ne.symm hjp) (pj := hj)]
    simp [hjp]

private theorem foldl_allocObject_library_spec_ds (cards : Array CardDef) (g : Game) (pid : PlayerId)
    (hpid : pid.idx < g.players.size) (hinv : g.CoreInv) :
    let g' := cards.foldl (fun g c => (g.allocObject c pid (.library pid)).1) g
    g'.CoreInv ∧
    g'.players.size = g.players.size ∧
    ∀ (j : Nat) (hj : j < g.players.size) (hj' : j < g'.players.size),
      (g'.players[j]'hj').lost = (g.players[j]'hj).lost ∧
      (g'.players[j]'hj').leftTheGame = (g.players[j]'hj).leftTheGame ∧
      (g'.players[j]'hj').startingDeckSize = (g.players[j]'hj).startingDeckSize ∧
      (g'.players[j]'hj').library.size =
        if j = pid.idx then (g.players[j]'hj).library.size + cards.size
        else (g.players[j]'hj).library.size := by
  dsimp only
  rw [← Array.foldl_toList]
  have hlen : cards.size = cards.toList.length := rfl
  rw [hlen]
  induction cards.toList generalizing g with
  | nil =>
    exact ⟨hinv, rfl, fun j hj hj' => by simp⟩
  | cons c rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have ⟨hinv1, hsz1, hstep1⟩ := allocObject_library_spec_ds c pid hpid hinv
    have hpid1 : pid.idx < (g.allocObject c pid (.library pid)).1.players.size := by
      rw [hsz1]; exact hpid
    have ⟨hinv2, hsz2, hstep2⟩ := ih (g.allocObject c pid (.library pid)).1 hpid1 hinv1
    refine ⟨hinv2, hsz2.trans hsz1, fun j hj hj' => ?_⟩
    have hj1 : j < (g.allocObject c pid (.library pid)).1.players.size := by rw [hsz1]; exact hj
    rcases hstep1 j hj hj1 with ⟨hl1, hlg1, hsd1, hlib1⟩
    rcases hstep2 j hj1 hj' with ⟨hl2, hlg2, hsd2, hlib2⟩
    refine ⟨hl2.trans hl1, hlg2.trans hlg1, hsd2.trans hsd1, ?_⟩
    rw [hlib2, hlib1]
    split <;> omega

/-- CR 100.5: When `Start.materializeSeat` succeeds, it preserves all earlier
players' deck sizes and materializes the full unbounded `seat.deck` into
`players[seatIdx].library` with `startingDeckSize = seat.deck.size + seat.commanders.size`
and `library.size = seat.deck.size` (with zero upper-bound truncation). -/
theorem materializeSeat_ok_deck_and_library {g g' : Game} {seatIdx : Nat}
    {seat : Seat} {teamSize : Nat} (hidx : seatIdx = g.players.size) (hinv : g.CoreInv)
    (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    g'.players.size = g.players.size + 1 ∧
    (∀ (j : Nat) (hj : j < g.players.size) (hj' : j < g'.players.size),
      (g'.players[j]'hj').lost = (g.players[j]'hj).lost ∧
      (g'.players[j]'hj').leftTheGame = (g.players[j]'hj).leftTheGame ∧
      (g'.players[j]'hj').startingDeckSize = (g.players[j]'hj).startingDeckSize ∧
      (g'.players[j]'hj').library.size = (g.players[j]'hj).library.size) ∧
    (∀ (hnew : seatIdx < g'.players.size),
      (g'.players[seatIdx]'hnew).lost = false ∧
      (g'.players[seatIdx]'hnew).leftTheGame = false ∧
      (g'.players[seatIdx]'hnew).startingDeckSize = seat.deck.size + seat.commanders.size ∧
      (g'.players[seatIdx]'hnew).library.size = seat.deck.size) := by
  unfold materializeSeat at h
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hv : validateDeck g.format seat.deck with
    | error e => simp [hv, throw, throwThe, MonadExceptOf.throw] at h
    | ok u =>
      simp only [hv] at h
      have hbody : ∃ pl : Player,
          pl.id = ⟨seatIdx⟩ ∧ pl.lost = false ∧ pl.leftTheGame = false ∧
          pl.startingDeckSize = seat.deck.size + seat.commanders.size ∧
          pl.library = #[] ∧ pl.hand = #[] ∧ pl.graveyard = #[] ∧
          g' = seat.commanders.foldl
            (fun g cmd => (g.allocObject cmd ⟨seatIdx⟩ .command (isCommander := true)).1)
            (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1)
              (g.change (.addPlayer pl))) := by
        cases hcomp : seat.companion with
        | none =>
          simp only [hcomp, pure, Except.pure, Except.ok.injEq] at h
          exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.symm⟩
        | some comp =>
          simp only [hcomp] at h
          cases hvc : validateCompanion comp (seat.deck ++ seat.commanders) with
          | error e => simp [hvc, throw, throwThe, MonadExceptOf.throw] at h
          | ok u2 =>
            simp only [hvc, pure, Except.pure, Except.ok.injEq] at h
            exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.symm⟩
      rcases hbody with ⟨pl, hid, hlost, hleft, hsd, hlib, hhand, hgy, rfl⟩
      let g1 := g.change (.addPlayer pl)
      have hg1_players : g1.players = g.players.push pl := by
        dsimp only [g1]
        unfold Game.change
        rw [Game.applyEngineEvent_of_ne_materialize g g.turnNumber (.addPlayer pl) none
              (fun _ _ _ h => by cases h),
            applyChange_players_eq_of_step_ds]
        rfl
      have hg1_sz : g1.players.size = g.players.size + 1 := by simp [hg1_players]
      have hg1_inv : g1.CoreInv :=
        Game.change_addPlayer_preserves_coreInv pl (by rw [hid]; exact hidx) hlib hhand hgy hinv
      have hpid : (⟨seatIdx⟩ : PlayerId).idx < g1.players.size := by
        dsimp only; rw [hg1_sz, hidx]; omega
      have ⟨_, hsz2, hspec2⟩ := foldl_allocObject_library_spec_ds seat.deck g1 ⟨seatIdx⟩ hpid hg1_inv
      have hcmdPlayers :
          (seat.commanders.foldl
            (fun g cmd => (g.allocObject cmd ⟨seatIdx⟩ .command (isCommander := true)).1)
            (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1)).players =
          (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1).players :=
        foldl_allocObject_command_players_eq_ds seat.commanders _ ⟨seatIdx⟩
      refine ⟨by rw [hcmdPlayers, hsz2, hg1_sz], fun j hj hj' => ?_, fun hnew => ?_⟩
      · have hj2 : j < (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1).players.size := by
          rw [← hcmdPlayers]; exact hj'
        have hj1 : j < g1.players.size := by rw [← hsz2]; exact hj2
        have hgetCmd :
            ((seat.commanders.foldl
              (fun g cmd => (g.allocObject cmd ⟨seatIdx⟩ .command (isCommander := true)).1)
              (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1)).players[j]'hj') =
            ((seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1).players[j]'hj2) := by
          simp [hcmdPlayers]
        rw [hgetCmd]
        rcases hspec2 j hj1 hj2 with ⟨hl2, hlg2, hsd2, hlib2⟩
        have hget1 : g1.players[j]'hj1 = g.players[j]'hj := by
          have h1 : g1.players[j]'hj1 = (g.players.push pl)[j]'(by rw [← hg1_players]; exact hj1) := by
            simp [hg1_players]
          rw [h1, Array.getElem_push_lt hj]
        have hne : j ≠ seatIdx := by omega
        rw [hl2, hlg2, hsd2, hlib2, hget1]
        simp [hne]
      · have hj2 : seatIdx < (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1).players.size := by
          rw [← hcmdPlayers]; exact hnew
        have hj1 : seatIdx < g1.players.size := by rw [← hsz2]; exact hj2
        have hgetCmd :
            ((seat.commanders.foldl
              (fun g cmd => (g.allocObject cmd ⟨seatIdx⟩ .command (isCommander := true)).1)
              (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1)).players[seatIdx]'hnew) =
            ((seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1).players[seatIdx]'hj2) := by
          simp [hcmdPlayers]
        rw [hgetCmd]
        rcases hspec2 seatIdx hj1 hj2 with ⟨hl2, hlg2, hsd2, hlib2⟩
        have hget1 : g1.players[seatIdx]'hj1 = pl := by
          have h1 : g1.players[seatIdx]'hj1 =
              (g.players.push pl)[seatIdx]'(by rw [← hg1_players]; exact hj1) := by
            simp [hg1_players]
          rw [h1]
          have heq : seatIdx = g.players.size := hidx
          simp [heq]
        rw [hl2, hlg2, hsd2, hlib2, hget1]
        simp [hlost, hleft, hsd, hlib]

/-- CR 100.5: Any seat with a `DeckValid` deck (of arbitrarily large size) and no
companion succeeds in `Start.materializeSeat`. -/
theorem materializeSeat_valid_noCompanion_ok (g : Game) (seatIdx : Nat) (seat : Seat)
    (teamSize : Nat := 1)
    (hvalid : DeckValid g.format seat.deck) (hcomp : seat.companion = none) :
    ∃ g' : Game, materializeSeat g seatIdx seat teamSize = .ok g' := by
  unfold materializeSeat
  have hpos : 0 < seat.deck.size := hvalid.size_pos
  have hnotEmpty : seat.deck.isEmpty = false := array_isEmpty_false_of_pos hpos
  have hv : validateDeck g.format seat.deck = .ok () :=
    (validateDeck_ok_iff g.format seat.deck).mpr hvalid
  simp only [hnotEmpty, Bool.false_eq_true, ↓reduceIte, hv, hcomp]
  exact ⟨_, rfl⟩

private theorem materializeAllSeatsLoop_ok_exact_sizes (cfg : StartConfig) (g : Game) (i : Nat)
    (g' : Game) (hsz : g.players.size = i) (hinv : g.CoreInv)
    (hprev : ∀ (j : Nat) (_hj : j < i) (hjp : j < g.players.size) (hjs : j < cfg.seats.size),
      (g.players[j]'hjp).lost = false ∧
      (g.players[j]'hjp).leftTheGame = false ∧
      (g.players[j]'hjp).startingDeckSize =
        (cfg.seats[j]'hjs).deck.size + (cfg.seats[j]'hjs).commanders.size ∧
      (g.players[j]'hjp).library.size = (cfg.seats[j]'hjs).deck.size)
    (h : materializeAllSeatsLoop cfg g i = .ok g') :
    g'.players.size = max i cfg.seats.size ∧
    ∀ (j : Nat) (hjp : j < g'.players.size) (hjs : j < cfg.seats.size),
      (g'.players[j]'hjp).lost = false ∧
      (g'.players[j]'hjp).leftTheGame = false ∧
      (g'.players[j]'hjp).startingDeckSize =
        (cfg.seats[j]'hjs).deck.size + (cfg.seats[j]'hjs).commanders.size ∧
      (g'.players[j]'hjp).library.size = (cfg.seats[j]'hjs).deck.size := by
  unfold materializeAllSeatsLoop at h
  split at h
  · rename_i hi
    cases hm : materializeSeat g i (cfg.seats[i]'hi) (seatTeamSize cfg.seats i) with
    | error e => rw [hm] at h; cases h
    | ok g1 =>
      rw [hm] at h
      have ⟨hsz1, hold1, hnew1⟩ := materializeSeat_ok_deck_and_library hsz.symm hinv hm
      have hinv1 := materializeSeat_preserves_coreInv hsz.symm hinv hm
      have hprev1 : ∀ (j : Nat) (hj : j < i + 1) (hjp : j < g1.players.size) (hjs : j < cfg.seats.size),
          (g1.players[j]'hjp).lost = false ∧
          (g1.players[j]'hjp).leftTheGame = false ∧
          (g1.players[j]'hjp).startingDeckSize =
            (cfg.seats[j]'hjs).deck.size + (cfg.seats[j]'hjs).commanders.size ∧
          (g1.players[j]'hjp).library.size = (cfg.seats[j]'hjs).deck.size := by
        intro j hj hjp hjs
        by_cases hlt : j < i
        · have hjp0 : j < g.players.size := by omega
          rcases hold1 j hjp0 hjp with ⟨hl, hlg, hsd, hlib⟩
          rcases hprev j hlt hjp0 hjs with ⟨hl0, hlg0, hsd0, hlib0⟩
          exact ⟨hl.trans hl0, hlg.trans hlg0, hsd.trans hsd0, hlib.trans hlib0⟩
        · have heq : j = i := by omega
          subst heq
          exact hnew1 hjp
      have ⟨hszFinal, hallFinal⟩ :=
        materializeAllSeatsLoop_ok_exact_sizes cfg g1 (i + 1) g' (by omega) hinv1 hprev1 h
      exact ⟨by omega, hallFinal⟩
  · rename_i hge
    cases h
    refine ⟨by omega, fun j hjp hjs => hprev j (by omega) hjp hjs⟩
termination_by cfg.seats.size - i

theorem materializeAllSeats_ok_exact_sizes (cfg : StartConfig) (g0 gMat : Game)
    (hsz0 : g0.players.size = 0) (hinv0 : g0.CoreInv)
    (h : materializeAllSeats cfg g0 = .ok gMat) :
    gMat.players.size = cfg.seats.size ∧
    ∀ (j : Nat) (hjp : j < gMat.players.size) (hjs : j < cfg.seats.size),
      (gMat.players[j]'hjp).lost = false ∧
      (gMat.players[j]'hjp).leftTheGame = false ∧
      (gMat.players[j]'hjp).startingDeckSize =
        (cfg.seats[j]'hjs).deck.size + (cfg.seats[j]'hjs).commanders.size ∧
      (gMat.players[j]'hjp).library.size = (cfg.seats[j]'hjs).deck.size := by
  have ⟨hsz, hall⟩ :=
    materializeAllSeatsLoop_ok_exact_sizes cfg g0 0 gMat hsz0 hinv0 (fun _ hj => by omega) h
  exact ⟨by simpa using hsz, hall⟩

private theorem materializeAllSeatsLoop_valid_noCompanion_ok (cfg : StartConfig) (g : Game) (i : Nat)
    (hvalid : ∀ j (hj : j < cfg.seats.size), i ≤ j →
      DeckValid g.format (cfg.seats[j]'hj).deck ∧ (cfg.seats[j]'hj).companion = none) :
    ∃ gMat : Game, materializeAllSeatsLoop cfg g i = .ok gMat := by
  unfold materializeAllSeatsLoop
  split
  · rename_i hi
    rcases hvalid i hi (Nat.le_refl i) with ⟨hvI, hcI⟩
    rcases materializeSeat_valid_noCompanion_ok g i (cfg.seats[i]'hi) (seatTeamSize cfg.seats i) hvI hcI with
      ⟨g1, hm1⟩
    have hfmt1 : g1.format = g.format := materializeSeat_preserves_format hm1
    rcases materializeAllSeatsLoop_valid_noCompanion_ok cfg g1 (i + 1)
      (fun j hj hle => by rw [hfmt1]; exact hvalid j hj (by omega)) with ⟨gMat, hrest⟩
    exact ⟨gMat, by rw [hm1]; exact hrest⟩
  · exact ⟨g, rfl⟩
termination_by cfg.seats.size - i

theorem materializeAllSeats_valid_noCompanion_ok (cfg : StartConfig) (g0 : Game)
    (hvalid : ∀ seat ∈ cfg.seats, DeckValid g0.format seat.deck ∧ seat.companion = none) :
    ∃ gMat : Game, materializeAllSeats cfg g0 = .ok gMat :=
  materializeAllSeatsLoop_valid_noCompanion_ok cfg g0 0
    (fun j hj _ => hvalid (cfg.seats[j]'hj) (Array.getElem_mem hj))

private theorem continueOpeningShuffles_first_seat_preserves_players {g : Game}
    {drain : Game.TrampolineDrain}
    (hpos : 0 < g.players.size)
    (h0 : (g.players[0]'hpos).lost = false ∧
          (g.players[0]'hpos).leftTheGame = false ∧
          2 ≤ (g.players[0]'hpos).library.size)
    (hinv : g.CoreInv) :
    let gOut := g.continueOpeningShufflesWith drain 0
    gOut.CoreInv ∧ gOut.players = g.players ∧ gOut.format = g.format := by
  dsimp only
  unfold Game.continueOpeningShufflesWith
  have hfuel : g.players.size - 0 + 1 = g.players.size + 1 := by omega
  rw [hfuel]
  unfold Game.continueOpeningShufflesFuelWith
  have hnotGe : ¬(0 ≥ g.players.size) := by omega
  simp only [hnotGe, ↓reduceIte]
  have hstill : g.stillInGame ⟨0⟩ = true := by
    unfold Game.stillInGame Game.HasPlayer Game.playerOf
    simp [hpos, h0.1, h0.2.1]
  simp only [hstill, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let g1 := g.change (.pregameRandom (.openingShuffles 1))
  have hg1_players : g1.players = g.players :=
    change_preserves_players_eq_ds (c := .pregameRandom (.openingShuffles 1))
      (fun _ _ _ h => by cases h) (fun _ _ => rfl)
  have hg1_fmt : g1.format = g.format :=
    change_preserves_format_eq_ds (c := .pregameRandom (.openingShuffles 1))
      (fun _ _ _ h => by cases h) (fun _ _ => rfl)
  have hg1_inv : g1.CoreInv := Game.change_pregameRandom_preserves_coreInv _ hinv
  have hg1_pos : 0 < g1.players.size := by rw [hg1_players]; exact hpos
  have hg1_0 : g1.players[0]'hg1_pos = g.players[0]'hpos := by simp [hg1_players]
  have hg1_still : g1.stillInGame ⟨0⟩ = true := by
    unfold Game.stillInGame Game.HasPlayer Game.playerOf
    simp [hg1_pos, hg1_0, h0.1, h0.2.1]
  have hg1_find : g1.findPlayer? ⟨0⟩ = some (g.players[0]'hpos) := by
    unfold Game.findPlayer? Game.HasPlayer Game.playerOf
    simp only [hg1_pos, ↓reduceDIte, hg1_0]
  have hshuf : g1.shuffleLibrary ⟨0⟩ =
      (g1.change (.pending (.resolveRandom (.shuffleLibrary ⟨0⟩)))).logMsg
        s!"{(g.players[0]'hpos).name} shuffles their library" := by
    unfold Game.shuffleLibrary
    simp only [hg1_still, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hg1_find]
    have hnotLe : ¬((g.players[0]'hpos).library.size ≤ 1) := by omega
    simp [hnotLe]
  have hpend : (g1.shuffleLibrary ⟨0⟩).pendingRandom? = some (.shuffleLibrary ⟨0⟩) := by
    rw [hshuf]
    unfold Game.pendingRandom? Game.logMsg Game.change
    rw [Game.applyEngineEvent_of_ne_materialize _ _ (.logMsg _) none (fun _ _ _ h => by cases h),
        applyChange_pending_eq_of_step_ds]
    change (match (g1.change (.pending (.resolveRandom (.shuffleLibrary ⟨0⟩)))).pending with
      | .resolveRandom req => some req | _ => none) = some (.shuffleLibrary ⟨0⟩)
    unfold Game.change
    rw [Game.applyEngineEvent_of_ne_materialize _ _ (.pending _) none (fun _ _ _ h => by cases h),
        applyChange_pending_eq_of_step_ds]
    rfl
  change (match (g1.shuffleLibrary ⟨0⟩).pendingRandom? with
          | some _ => g1.shuffleLibrary ⟨0⟩
          | none => _).CoreInv ∧
         (match (g1.shuffleLibrary ⟨0⟩).pendingRandom? with
          | some _ => g1.shuffleLibrary ⟨0⟩
          | none => _).players = g.players ∧
         (match (g1.shuffleLibrary ⟨0⟩).pendingRandom? with
          | some _ => g1.shuffleLibrary ⟨0⟩
          | none => _).format = g.format
  rw [hpend]
  dsimp only
  rw [hshuf]
  refine ⟨Game.logMsg_preserves_coreInv _ (Game.change_pending_preserves_coreInv _ hg1_inv), ?_, ?_⟩
  · unfold Game.logMsg
    rw [change_preserves_players_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
        change_preserves_players_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
        hg1_players]
  · unfold Game.logMsg
    rw [change_preserves_format_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
        change_preserves_format_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
        hg1_fmt]

/-- CR 100.5: For any deterministic `--norandom` start (both `startingPlayer = none`
and `startingPlayer = some i`), `Start.startWithRng` preserves `CoreInv` and
`g.format = cfg.format`, enforces `cfg.format.minDeckSize ≤ seat.deck.size` for
every seat, and materializes every seat's exact unbounded `startingDeckSize` and
`library.size` with zero upper-bound cap. -/
theorem startWithRng_norandom_ok_exact_deck_sizes (cfg : StartConfig) (g : Game) (rng : Rng)
    (hnorand : cfg.norandom = true)
    (h : startWithRng cfg = .ok (g, rng)) :
    g.CoreInv ∧
    g.format = cfg.format ∧
    g.players.size = cfg.seats.size ∧
    ∀ (j : Nat) (hjp : j < g.players.size) (hjs : j < cfg.seats.size),
      cfg.format.minDeckSize ≤ (cfg.seats[j]'hjs).deck.size ∧
      (g.players[j]'hjp).startingDeckSize =
        (cfg.seats[j]'hjs).deck.size + (cfg.seats[j]'hjs).commanders.size ∧
      (g.players[j]'hjp).library.size = (cfg.seats[j]'hjs).deck.size := by
  unfold startWithRng at h
  by_cases hlt : cfg.seats.size < 2
  · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hlt, ↓reduceIte, bind, Except.bind] at h
    let g0 : Game := ({} : Game).changes #[.format cfg.format, .brawl cfg.brawl]
    have hg0_inv : g0.CoreInv :=
      Game.change_brawl_preserves_coreInv cfg.brawl
        (Game.change_format_preserves_coreInv cfg.format Game.empty_coreInv)
    have hg0_sz : g0.players.size = 0 := by
      dsimp only [g0, Game.changes]
      change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).players.size = 0
      rw [change_preserves_players_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
          change_preserves_players_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl)]
      rfl
    have hg0_fmt : g0.format = cfg.format := by
      dsimp only [g0, Game.changes]
      change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).format = cfg.format
      rw [change_preserves_format_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl)]
      unfold Game.change
      rw [Game.applyEngineEvent_of_ne_materialize _ _ (.format _) none (fun _ _ _ h => by cases h),
          applyChange_format_eq_of_step_ds]
      rfl
    cases hm : materializeAllSeats cfg g0 with
    | error e => rw [hm] at h; cases h
    | ok gMat =>
      rw [hm] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      have ⟨hinvMat, hszMat, hfmtMat, hdecksMat⟩ :=
        materializeAllSeats_ok_inv cfg g0 gMat hg0_sz hg0_inv hm
      have ⟨_, hexactMat⟩ := materializeAllSeats_ok_exact_sizes cfg g0 gMat hg0_sz hg0_inv hm
      have hgMat_fmt : gMat.format = cfg.format := hfmtMat.trans hg0_fmt
      have hgEq : g = (startAfterSeats cfg gMat).1 := by
        simpa using (congrArg Prod.fst h).symm
      rw [hgEq]
      cases hsp : cfg.startingPlayer with
      | none =>
        unfold startAfterSeats
        simp only [hsp, hnorand, ↓reduceIte]
        let g1 := gMat.logMsg s!"Rules: {Mtg.Engine.Rules.identification}"
        let g2 := g1.change (.pending (.resolveRandom (.chooseIndex g1.players.size)))
        let g3 := g2.change (.pregameRandom (.setStartingPlayer 0))
        let g4 := g3.logMsg
          "Choose who takes the first turn (CR 103.1); the engine will not roll"
        have hg4_players : g4.players = gMat.players := by
          dsimp only [g4, g3, g2, g1, Game.logMsg]
          rw [change_preserves_players_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_players_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_players_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_players_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl)]
        have hg4_fmt : g4.format = cfg.format := by
          dsimp only [g4, g3, g2, g1, Game.logMsg]
          rw [change_preserves_format_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_format_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_format_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_format_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              hgMat_fmt]
        have hg4_inv : g4.CoreInv :=
          Game.logMsg_preserves_coreInv _
            (Game.change_pregameRandom_preserves_coreInv _
              (Game.change_pending_preserves_coreInv _
                (Game.logMsg_preserves_coreInv _ hinvMat)))
        change g4.CoreInv ∧ g4.format = cfg.format ∧ g4.players.size = cfg.seats.size ∧
          ∀ (j : Nat) (hjp : j < g4.players.size) (hjs : j < cfg.seats.size),
            cfg.format.minDeckSize ≤ (cfg.seats[j]'hjs).deck.size ∧
            (g4.players[j]'hjp).startingDeckSize =
              (cfg.seats[j]'hjs).deck.size + (cfg.seats[j]'hjs).commanders.size ∧
            (g4.players[j]'hjp).library.size = (cfg.seats[j]'hjs).deck.size
        refine ⟨hg4_inv, hg4_fmt, by rw [hg4_players, hszMat], fun j hjp hjs => ?_⟩
        have hjpMat : j < gMat.players.size := by rw [← hg4_players]; exact hjp
        have hget : g4.players[j]'hjp = gMat.players[j]'hjpMat := by simp [hg4_players]
        rw [hget]
        rcases hexactMat j hjpMat hjs with ⟨_, _, hsd, hlib⟩
        have hmin : cfg.format.minDeckSize ≤ (cfg.seats[j]'hjs).deck.size := by
          have hv := hdecksMat (cfg.seats[j]'hjs) (Array.getElem_mem hjs)
          rw [hg0_fmt] at hv
          exact hv.1
        exact ⟨hmin, hsd, hlib⟩
      | some i =>
        unfold startAfterSeats
        simp only [hsp, hnorand, ↓reduceIte]
        let startIdx := i % gMat.players.size
        let sp : PlayerId := ((gMat.teamMembers ⟨startIdx⟩).find? gMat.stillInGame).getD ⟨startIdx⟩
        let g1a := gMat.changes #[.startingPlayer sp, .priority sp]
        let g1b := g1a.logMsg s!"Rules: {Mtg.Engine.Rules.identification}"
        let g1 := g1b.logMsg s!"Starting player: {g1b.playerName sp}"
        have hg1_players : g1.players = gMat.players := by
          dsimp only [g1, g1b, g1a, Game.changes, Game.logMsg]
          change ((((gMat.change (.startingPlayer sp)).change (.priority sp)).change (.logMsg _)).change (.logMsg _)).players = gMat.players
          rw [change_preserves_players_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_players_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_players_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_players_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl)]
        have hg1_fmt : g1.format = cfg.format := by
          dsimp only [g1, g1b, g1a, Game.changes, Game.logMsg]
          change ((((gMat.change (.startingPlayer sp)).change (.priority sp)).change (.logMsg _)).change (.logMsg _)).format = cfg.format
          rw [change_preserves_format_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_format_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_format_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_format_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              hgMat_fmt]
        have hg1_inv : g1.CoreInv := by
          dsimp only [g1, g1b, g1a, Game.changes]
          exact Game.logMsg_preserves_coreInv _
            (Game.logMsg_preserves_coreInv _
              (Game.change_priority_preserves_coreInv _
                (change_startingPlayer_preserves_coreInv_ds _ hinvMat)))
        have hMat_pos : 0 < gMat.players.size := by rw [hszMat]; omega
        have h0s : 0 < cfg.seats.size := by omega
        have hg1_pos : 0 < g1.players.size := by rw [hg1_players]; exact hMat_pos
        have h0 : (g1.players[0]'hg1_pos).lost = false ∧
            (g1.players[0]'hg1_pos).leftTheGame = false ∧
            2 ≤ (g1.players[0]'hg1_pos).library.size := by
          have hget : g1.players[0]'hg1_pos = gMat.players[0]'hMat_pos := by simp [hg1_players]
          rw [hget]
          rcases hexactMat 0 hMat_pos h0s with ⟨hl0, hlg0, _, hlib0⟩
          have hv0 := hdecksMat (cfg.seats[0]'h0s) (Array.getElem_mem h0s)
          rw [hg0_fmt] at hv0
          have hge40 : 40 ≤ (cfg.seats[0]'h0s).deck.size :=
            Nat.le_trans cfg.format.minDeckSize_ge_forty hv0.1
          exact ⟨hl0, hlg0, by omega⟩
        change (g1.continueOpeningShuffles 0).CoreInv ∧
          (g1.continueOpeningShuffles 0).format = cfg.format ∧
          (g1.continueOpeningShuffles 0).players.size = cfg.seats.size ∧
          ∀ (j : Nat) (hjp : j < (g1.continueOpeningShuffles 0).players.size)
            (hjs : j < cfg.seats.size),
            cfg.format.minDeckSize ≤ (cfg.seats[j]'hjs).deck.size ∧
            ((g1.continueOpeningShuffles 0).players[j]'hjp).startingDeckSize =
              (cfg.seats[j]'hjs).deck.size + (cfg.seats[j]'hjs).commanders.size ∧
            ((g1.continueOpeningShuffles 0).players[j]'hjp).library.size =
              (cfg.seats[j]'hjs).deck.size
        unfold Game.continueOpeningShuffles
        have ⟨hinvOut, hplOut, hfmtOut⟩ :=
          continueOpeningShuffles_first_seat_preserves_players
            (drain := Game.trampolineDrain) hg1_pos h0 hg1_inv
        have hplEq : (g1.continueOpeningShufflesWith Game.trampolineDrain 0).players = gMat.players :=
          hplOut.trans hg1_players
        refine ⟨hinvOut, hfmtOut.trans hg1_fmt, by rw [hplEq, hszMat], fun j hjp hjs => ?_⟩
        have hjpMat : j < gMat.players.size := by rw [← hplEq]; exact hjp
        have hget : (g1.continueOpeningShufflesWith Game.trampolineDrain 0).players[j]'hjp =
            gMat.players[j]'hjpMat := by simp [hplEq]
        rw [hget]
        rcases hexactMat j hjpMat hjs with ⟨_, _, hsd, hlib⟩
        have hmin : cfg.format.minDeckSize ≤ (cfg.seats[j]'hjs).deck.size := by
          have hv := hdecksMat (cfg.seats[j]'hjs) (Array.getElem_mem hjs)
          rw [hg0_fmt] at hv
          exact hv.1
        exact ⟨hmin, hsd, hlib⟩

theorem start_norandom_ok_exact_deck_sizes (cfg : StartConfig) (g : Game)
    (hnorand : cfg.norandom = true)
    (h : start cfg = .ok g) :
    g.CoreInv ∧
    g.format = cfg.format ∧
    g.players.size = cfg.seats.size ∧
    ∀ (j : Nat) (hjp : j < g.players.size) (hjs : j < cfg.seats.size),
      cfg.format.minDeckSize ≤ (cfg.seats[j]'hjs).deck.size ∧
      (g.players[j]'hjp).startingDeckSize =
        (cfg.seats[j]'hjs).deck.size + (cfg.seats[j]'hjs).commanders.size ∧
      (g.players[j]'hjp).library.size = (cfg.seats[j]'hjs).deck.size := by
  unfold start at h
  cases hs : startWithRng cfg with
  | error e => simp [hs, Functor.map, Except.map] at h
  | ok p =>
    simp only [hs, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact startWithRng_norandom_ok_exact_deck_sizes cfg p.1 p.2 hnorand hs

/-- CR 100.5: Any `--norandom` configuration with `≥ 2` seats, valid decks of
arbitrary unbounded sizes, and no companions succeeds in `Start.startWithRng`
and materializes every seat's exact unbounded deck size into `startingDeckSize`
and `library.size`. -/
theorem startWithRng_norandom_unbounded_ok (cfg : StartConfig)
    (hge : 2 ≤ cfg.seats.size) (hnorand : cfg.norandom = true)
    (hvalid : ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck ∧ seat.companion = none) :
    ∃ g rng, startWithRng cfg = .ok (g, rng) ∧
      g.CoreInv ∧
      g.format = cfg.format ∧
      g.players.size = cfg.seats.size ∧
      ∀ (j : Nat) (hjp : j < g.players.size) (hjs : j < cfg.seats.size),
        (g.players[j]'hjp).startingDeckSize =
          (cfg.seats[j]'hjs).deck.size + (cfg.seats[j]'hjs).commanders.size ∧
        (g.players[j]'hjp).library.size = (cfg.seats[j]'hjs).deck.size := by
  let g0 : Game := ({} : Game).changes #[.format cfg.format, .brawl cfg.brawl]
  have hg0_fmt : g0.format = cfg.format := by
    dsimp only [g0, Game.changes]
    change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).format = cfg.format
    rw [change_preserves_format_eq_ds (fun _ _ _ h => by cases h) (fun _ _ => rfl)]
    unfold Game.change
    rw [Game.applyEngineEvent_of_ne_materialize _ _ (.format _) none (fun _ _ _ h => by cases h),
        applyChange_format_eq_of_step_ds]
    rfl
  rcases materializeAllSeats_valid_noCompanion_ok cfg g0 (by rw [hg0_fmt]; exact hvalid) with
    ⟨gMat, hmat⟩
  have hok : startWithRng cfg = .ok (startAfterSeats cfg gMat) := by
    unfold startWithRng
    have hnotLt : ¬(cfg.seats.size < 2) := by omega
    simp only [hnotLt, ↓reduceIte, bind, Except.bind]
    change (materializeAllSeats cfg g0).bind (fun g => pure (startAfterSeats cfg g)) = _
    rw [hmat]
    rfl
  have ⟨hinv, hfmt, hsz, hexact⟩ :=
    startWithRng_norandom_ok_exact_deck_sizes cfg (startAfterSeats cfg gMat).1
      (startAfterSeats cfg gMat).2 hnorand hok
  exact ⟨(startAfterSeats cfg gMat).1, (startAfterSeats cfg gMat).2, hok, hinv, hfmt, hsz,
    fun j hjp hjs => let ⟨_, hsd, hlib⟩ := hexact j hjp hjs; ⟨hsd, hlib⟩⟩

theorem start_norandom_unbounded_ok (cfg : StartConfig)
    (hge : 2 ≤ cfg.seats.size) (hnorand : cfg.norandom = true)
    (hvalid : ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck ∧ seat.companion = none) :
    ∃ g : Game, start cfg = .ok g ∧
      g.CoreInv ∧
      g.format = cfg.format ∧
      g.players.size = cfg.seats.size ∧
      ∀ (j : Nat) (hjp : j < g.players.size) (hjs : j < cfg.seats.size),
        (g.players[j]'hjp).startingDeckSize =
          (cfg.seats[j]'hjs).deck.size + (cfg.seats[j]'hjs).commanders.size ∧
        (g.players[j]'hjp).library.size = (cfg.seats[j]'hjs).deck.size := by
  rcases startWithRng_norandom_unbounded_ok cfg hge hnorand hvalid with
    ⟨g, rng, hs, hinv, hfmt, hsz, hexact⟩
  exact ⟨g, by simp [start, hs, Functor.map, Except.map], hinv, hfmt, hsz, hexact⟩

/-- CR 100.5: For every non-Commander format (`constructed` or `limited`) and
any pair of arbitrarily large deck sizes `n₀, n₁ ≥ fmt.minDeckSize`, there
exists a live game startup achieving exact `startingDeckSize` and `library.size`
equal to `n₀` and `n₁`. -/
theorem startWithRng_norandom_exists_arbitrary_size (fmt : Format) (n₀ n₁ : Nat)
    (h₀ : fmt.minDeckSize ≤ n₀) (h₁ : fmt.minDeckSize ≤ n₁)
    (seed : UInt64 := 1) (sp : Option Nat := some 0) :
    ∃ (cfg : StartConfig) (g : Game) (rng : Rng),
      cfg.format = fmt ∧ cfg.norandom = true ∧
      startWithRng cfg = .ok (g, rng) ∧
      g.CoreInv ∧ g.format = fmt ∧ g.players.size = 2 ∧
      (∀ (h0 : 0 < g.players.size),
        (g.players[0]'h0).startingDeckSize = n₀ ∧ (g.players[0]'h0).library.size = n₀) ∧
      (∀ (h1 : 1 < g.players.size),
        (g.players[1]'h1).startingDeckSize = n₁ ∧ (g.players[1]'h1).library.size = n₁) := by
  rcases forall_ge_minDeckSize_exists_valid_deck fmt n₀ h₀ with ⟨d₀, hsz₀, hok₀, _⟩
  rcases forall_ge_minDeckSize_exists_valid_deck fmt n₁ h₁ with ⟨d₁, hsz₁, hok₁, _⟩
  let cfg : StartConfig :=
    { seats := #[{ name := "Alice", deck := d₀ }, { name := "Bob", deck := d₁ }]
      format := fmt
      seed := seed
      startingPlayer := sp
      norandom := true }
  have hvalid : ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck ∧ seat.companion = none := by
    intro seat hmem
    simp only [cfg, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨(validateDeck_ok_iff fmt d₀).mp hok₀, rfl⟩
    · exact ⟨(validateDeck_ok_iff fmt d₁).mp hok₁, rfl⟩
  rcases startWithRng_norandom_unbounded_ok cfg (by simp [cfg]) rfl hvalid with
    ⟨g, rng, hs, hinv, hfmt, hsz, hexact⟩
  refine ⟨cfg, g, rng, rfl, rfl, hs, hinv, hfmt, hsz, ?_, ?_⟩
  · intro hp0
    have ⟨hsd, hlib⟩ := hexact 0 hp0 (by simp [cfg])
    simpa [cfg, hsz₀] using And.intro hsd hlib
  · intro hp1
    have ⟨hsd, hlib⟩ := hexact 1 hp1 (by simp [cfg])
    simpa [cfg, hsz₁] using And.intro hsd hlib

end Start

/-- CR 100.5: `Rng.shuffle` preserves exact size and elements for libraries of
arbitrary unbounded size. -/
theorem Rng.shuffle_unbounded_size_and_perm (rng : Rng) (hrng : rng.state ≠ 0)
    (lib : Array ObjectId) :
    (rng.shuffle hrng lib).2.size = lib.size ∧
    List.Perm (rng.shuffle hrng lib).2.toList lib.toList :=
  ⟨rng.shuffle_size hrng lib, rng.shuffle_perm hrng lib⟩

namespace EvalExpr

/-- CR 100.5: Runtime `PlayerMetric.startingDeckSize` reads `Player.startingDeckSize`
directly with no upper-bound clamping. -/
theorem evalPlayerMetricSingleWith_startingDeckSize (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (p : PlayerId) :
    evalPlayerMetricSingleWith ops g env .startingDeckSize p =
      Int.ofNat ((((boardState g env).findPlayer? p).map (·.startingDeckSize)).getD 0) := by
  unfold evalPlayerMetricSingleWith
  rfl

end EvalExpr

theorem Start.startWithRng_norandom_ok_eval_startingDeckSize
    (ops : EvalExpr.CharacteristicOps) (cfg : StartConfig) (g : Game) (rng : Rng)
    (hnorand : cfg.norandom = true) (h : Start.startWithRng cfg = .ok (g, rng))
    (j : Nat) (hjs : j < cfg.seats.size) :
    EvalExpr.evalPlayerMetricSingleWith ops g { controller := ⟨j⟩ } .startingDeckSize ⟨j⟩ =
      Int.ofNat ((cfg.seats[j]'hjs).deck.size + (cfg.seats[j]'hjs).commanders.size) := by
  have ⟨_, _, hsz, hexact⟩ := Start.startWithRng_norandom_ok_exact_deck_sizes cfg g rng hnorand h
  have hjp : j < g.players.size := by rw [hsz]; exact hjs
  have ⟨_, hsd, _⟩ := hexact j hjp hjs
  rw [EvalExpr.evalPlayerMetricSingleWith_startingDeckSize]
  have hboard : EvalExpr.boardState g { controller := ⟨j⟩ } = g := rfl
  rw [hboard]
  unfold Game.findPlayer? Game.HasPlayer Game.playerOf
  simp only [hjp, ↓reduceDIte, Option.map_some, Option.getD_some, hsd]

/-! ## Section 5: Demo Format Selection & Unbounded Deck-List Parsing (`Mtg/Demo/DeckList.lean`, `Mtg/Demo/Cli.lean`, CR 100.5 / 100.2a–b) -/

namespace Proofs.RulesDeckSize

open Mtg.Demo

theorem demoFormat_false_limited : demoFormat false = .limited := rfl

theorem demoFormat_true_constructed : demoFormat true = .constructed := rfl

theorem demoFormat_minDeckSize (constructed : Bool) :
    (demoFormat constructed).minDeckSize = if constructed then 60 else 40 := by
  cases constructed <;> rfl

theorem demoConfig_format (seed : UInt64) (sp : Option Nat)
    (players : Array DemoPlayer) (norand constructed : Bool) :
    (demoConfig seed sp players norand constructed).format = demoFormat constructed := rfl

theorem mergeFlagValues_constructed (cli file : DemoFlagValues) :
    (mergeFlagValues cli file).constructed = (cli.constructed || file.constructed) := rfl

theorem copies_size (n : Nat) (c : CardDef) :
    (Mtg.Engine.Catalog.copies n c).size = n :=
  Array.size_replicate

theorem parseDeckListWithSideboardIn_empty_error (catalog : Array CardDef) :
    parseDeckListWithSideboardIn catalog #[] = .error "Deck list is empty" := by
  unfold parseDeckListWithSideboardIn parseDeckListWithSideboardLoop
  rfl

theorem parseDeckListWithSideboardIn_zero_count_error (catalog : Array CardDef)
    (line name : String)
    (hnotSide : isSideboardHeader line = false)
    (hnotDeck : isDeckHeader line = false)
    (hentry : deckListEntry? line = some (0, name)) :
    parseDeckListWithSideboardIn catalog #[line] =
      .error "line 1: count must be at least 1" := by
  unfold parseDeckListWithSideboardIn parseDeckListWithSideboardLoop
  simp [hnotSide, hnotDeck, hentry]
  rfl

/-- CR 100.5: A single deck-list line with an arbitrary positive count `n ≥ 1`
(no upper bound) expands into `Array.replicate n c` of exact size `n`. -/
theorem parseDeckListWithSideboardIn_single_line_unbounded (catalog : Array CardDef)
    (line name : String) (n : Nat) (c : CardDef)
    (hnotSide : isSideboardHeader line = false)
    (hnotDeck : isDeckHeader line = false)
    (hentry : deckListEntry? line = some (n, name))
    (hpos : 0 < n)
    (hfind : findCardIn? catalog name = some c) :
    parseDeckListWithSideboardIn catalog #[line] = .ok (Array.replicate n c, #[]) := by
  unfold parseDeckListWithSideboardIn parseDeckListWithSideboardLoop
  have hne0 : (n == 0) = false := beq_false_of_ne (by omega)
  simp only [Array.size_singleton, Nat.lt_one_iff, ↓reduceDIte,
    Array.getElem_singleton, hnotSide, Bool.false_eq_true, ↓reduceIte, hnotDeck,
    hentry, hne0, hfind, Array.empty_append, Mtg.Engine.Catalog.copies]
  unfold parseDeckListWithSideboardLoop
  have hnotEmpty : (Array.replicate n c).isEmpty = false :=
    array_isEmpty_false_of_pos (by simpa [Array.size_replicate] using hpos)
  simp [hnotEmpty]

theorem parseDeckListIn_single_line_unbounded (catalog : Array CardDef)
    (line name : String) (n : Nat) (c : CardDef)
    (hnotSide : isSideboardHeader line = false)
    (hnotDeck : isDeckHeader line = false)
    (hentry : deckListEntry? line = some (n, name))
    (hpos : 0 < n)
    (hfind : findCardIn? catalog name = some c) :
    parseDeckListIn catalog #[line] = .ok (Array.replicate n c) := by
  unfold parseDeckListIn
  rw [parseDeckListWithSideboardIn_single_line_unbounded catalog line name n c
    hnotSide hnotDeck hentry hpos hfind]
  rfl

private theorem parseDeckListWithSideboardLoop_replicate_lines
    (catalog : Array CardDef) (line name : String) (c : CardDef)
    (hnotSide : isSideboardHeader line = false)
    (hnotDeck : isDeckHeader line = false)
    (hentry : deckListEntry? line = some (1, name))
    (hfind : findCardIn? catalog name = some c)
    (k idx : Nat) (cards : Array CardDef)
    (hidx : idx ≤ k) (hnonempty : 0 < cards.size + (k - idx)) :
    parseDeckListWithSideboardLoop catalog (Array.replicate k line) idx false cards #[] =
      .ok (cards ++ Array.replicate (k - idx) c, #[]) := by
  unfold parseDeckListWithSideboardLoop
  by_cases hlt : idx < (Array.replicate k line).size
  · have hlt' : idx < k := by simpa [Array.size_replicate] using hlt
    have hget : (Array.replicate k line)[idx]'hlt = line := by simp
    simp only [hlt, ↓reduceDIte, hget, hnotSide, Bool.false_eq_true, ↓reduceIte,
      hnotDeck, hentry, hfind, Mtg.Engine.Catalog.copies]
    have hne : ((1 : Nat) == 0) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hstep := parseDeckListWithSideboardLoop_replicate_lines catalog line name c
      hnotSide hnotDeck hentry hfind k (idx + 1) (cards ++ Array.replicate 1 c)
      (by omega) (by rw [Array.size_append, Array.size_replicate]; omega)
    rw [hstep, Array.append_assoc]
    congr 2
    apply Array.ext'
    simp only [Array.toList_append, Array.toList_replicate, List.replicate_one, List.singleton_append]
    have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
    rw [hsub, List.replicate_succ]
  · have heq : idx = k := by simp [Array.size_replicate] at hlt; omega
    subst heq
    have hposC : 0 < cards.size := by omega
    have hnotEmpty : cards.isEmpty = false := array_isEmpty_false_of_pos hposC
    simp [hnotEmpty]
termination_by k - idx

/-- CR 100.5: Repeating a deck-list line `k` times (for any `k ≥ 1`, no upper
bound) parses via `parseDeckListIn` into `Array.replicate k c` of exact size `k`. -/
theorem parseDeckListIn_replicate_lines_unbounded (catalog : Array CardDef)
    (line name : String) (c : CardDef) (k : Nat)
    (hnotSide : isSideboardHeader line = false)
    (hnotDeck : isDeckHeader line = false)
    (hentry : deckListEntry? line = some (1, name))
    (hfind : findCardIn? catalog name = some c)
    (hpos : 0 < k) :
    parseDeckListIn catalog (Array.replicate k line) = .ok (Array.replicate k c) := by
  unfold parseDeckListIn parseDeckListWithSideboardIn
  rw [parseDeckListWithSideboardLoop_replicate_lines catalog line name c
    hnotSide hnotDeck hentry hfind k 0 #[] (Nat.zero_le k) (by simpa using hpos)]
  simp [Except.map]

/-! ## Section 6: Concrete End-to-End Non-Vacuity Witnesses (CR 100.5 / 100.2a–b / 903.5a / 101.1) -/

private def cr100_5_mountain : CardDef :=
  { name := "Mountain"
    supertypes := #[.basic]
    types := #[.land]
    subtypes := #[.mountain] }

private def cr100_5_wastes : CardDef :=
  { name := "Wastes"
    supertypes := #[.basic]
    types := #[.land] }

private def cr100_5_bear : CardDef :=
  { name := "Runeclaw Bear"
    manaCost := ManaCost.ofGeneric 2
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2) }

private def cr100_5_stdCommander : CardDef :=
  { name := "Karn, Silver Golem"
    manaCost := ManaCost.ofGeneric 5
    supertypes := #[.legendary]
    types := #[.artifact, .creature]
    power := some (.fixed 4)
    toughness := some (.fixed 4) }

private def cr100_5_noMaxCommander : CardDef :=
  { name := "Unbounded Architect"
    manaCost := ManaCost.ofGeneric 4
    supertypes := #[.legendary]
    types := #[.artifact, .creature]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    staticAbilities := #[.ruleModifying none (.play (.rulebreaker .noMaxDeckSize))] }

private theorem cr100_5_mountain_basic : isBasicLandCard cr100_5_mountain = true := by
  unfold cr100_5_mountain isBasicLandCard CardDef.isLand CardDef.hasType CardDef.hasSupertype
  simp
  decide

private theorem cr100_5_wastes_basic : isBasicLandCard cr100_5_wastes = true := by
  unfold cr100_5_wastes isBasicLandCard CardDef.isLand CardDef.hasType CardDef.hasSupertype
  simp
  decide

/-- Concrete witness: 59-card Constructed deck is rejected at both `validateDeck`
and `Start.startWithRng` with exact `.tooSmall 59 60`. -/
theorem concrete_cr100_5_constructed_59_rejected :
    validateDeck .constructed (Array.replicate 59 cr100_5_mountain) = .error (.tooSmall 59 60) ∧
    isLegalDeck .constructed (Array.replicate 59 cr100_5_mountain) = false ∧
    (Start.startWithRng {
      seats := #[
        { name := "Alice", deck := Array.replicate 59 cr100_5_mountain },
        { name := "Bob", deck := Array.replicate 60 cr100_5_mountain } ]
      format := .constructed
      seed := 1
      norandom := true }).isOk = false := by
  refine ⟨validateDeck_constructed_lt_60_error _ (by simp [Array.size_replicate]),
    isLegalDeck_lt_minDeckSize_false .constructed _ (by simp [Format.minDeckSize, Array.size_replicate]),
    Start.startWithRng_seat_tooSmall_error _
      { name := "Alice", deck := Array.replicate 59 cr100_5_mountain }
      (by simp) (by simp [Format.minDeckSize, Array.size_replicate])⟩

/-- Concrete witness: 60-card and 250-card Constructed decks both pass
`validateDeck .constructed`, and a 250-card vs. 60-card Constructed game starts
cleanly via `Start.startWithRng` (for both `startingPlayer = none` and `some 0`)
preserving `CoreInv`, `startingDeckSize`, `library.size`, and runtime
`PlayerMetric.startingDeckSize = 250`. -/
theorem concrete_cr100_5_constructed_60_and_250_accepted :
    validateDeck .constructed (Array.replicate 60 cr100_5_mountain) = .ok () ∧
    validateDeck .constructed (Array.replicate 250 cr100_5_mountain) = .ok () ∧
    (∀ sp : Option Nat,
      let cfg : StartConfig := {
        seats := #[
          { name := "Alice", deck := Array.replicate 250 cr100_5_mountain },
          { name := "Bob", deck := Array.replicate 60 cr100_5_mountain } ]
        format := .constructed
        seed := 1
        startingPlayer := sp
        norandom := true }
      ∃ g rng, Start.startWithRng cfg = .ok (g, rng) ∧
        g.CoreInv ∧ g.format = .constructed ∧ g.players.size = 2 ∧
        (∀ (h0 : 0 < g.players.size),
          (g.players[0]'h0).startingDeckSize = 250 ∧ (g.players[0]'h0).library.size = 250) ∧
        (∀ (h1 : 1 < g.players.size),
          (g.players[1]'h1).startingDeckSize = 60 ∧ (g.players[1]'h1).library.size = 60) ∧
        EvalExpr.evalPlayerMetricSingleWith EvalExpr.fullOps g
          { controller := ⟨0⟩ } .startingDeckSize ⟨0⟩ = 250) := by
  have hlim : cardDeckCopyLimit? cr100_5_mountain = none :=
    cardDeckCopyLimit?_of_basicLand cr100_5_mountain_basic
  have h60 : validateDeck .constructed (Array.replicate 60 cr100_5_mountain) = .ok () :=
    validateDeck_constructed_replicate_unlimited 60 cr100_5_mountain hlim (by decide)
  have h250 : validateDeck .constructed (Array.replicate 250 cr100_5_mountain) = .ok () :=
    validateDeck_constructed_replicate_unlimited 250 cr100_5_mountain hlim (by decide)
  refine ⟨h60, h250, fun sp => ?_⟩
  let cfg : StartConfig := {
    seats := #[
      { name := "Alice", deck := Array.replicate 250 cr100_5_mountain },
      { name := "Bob", deck := Array.replicate 60 cr100_5_mountain } ]
    format := .constructed
    seed := 1
    startingPlayer := sp
    norandom := true }
  have hvalid : ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck ∧ seat.companion = none := by
    intro seat hmem
    simp only [cfg, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨(validateDeck_ok_iff .constructed _).mp h250, rfl⟩
    · exact ⟨(validateDeck_ok_iff .constructed _).mp h60, rfl⟩
  rcases Start.startWithRng_norandom_unbounded_ok cfg (by simp [cfg]) rfl hvalid with
    ⟨g, rng, hs, hinv, hfmt, hsz, hexact⟩
  have heval := Start.startWithRng_norandom_ok_eval_startingDeckSize
    EvalExpr.fullOps cfg g rng rfl hs 0 (by simp [cfg])
  refine ⟨g, rng, hs, hinv, hfmt, hsz, ?_, ?_, ?_⟩
  · intro h0
    have ⟨hsd, hlib⟩ := hexact 0 h0 (by simp [cfg])
    simpa [cfg, Array.size_replicate] using And.intro hsd hlib
  · intro h1
    have ⟨hsd, hlib⟩ := hexact 1 h1 (by simp [cfg])
    simpa [cfg, Array.size_replicate] using And.intro hsd hlib
  · simpa [cfg, Array.size_replicate] using heval

/-- Concrete witness: 65 distinct standard non-basic cards (zero basic lands,
zero `deckLimitOverride`) pass Constructed validation with size `65 > 60`. -/
theorem concrete_cr100_5_constructed_65_distinct_nonbasic_accepted :
    ∃ cards : Array CardDef,
      cards.size = 65 ∧
      (∀ c ∈ cards, isBasicLandCard c = false ∧ c.deckLimitOverride = none) ∧
      validateDeck .constructed cards = .ok () ∧
      isLegalDeck .constructed cards = true :=
  exists_valid_constructed_distinct_nonbasic_deck_of_size 65 (by decide)

/-- Concrete witness: 39-card Limited deck is rejected (`.tooSmall 39 40`),
while 40-card and 150-card Limited decks (150 copies of a non-basic creature)
pass `validateDeck .limited` and start cleanly via `Start.startWithRng` with
`startingDeckSize = 150` and `library.size = 150`. -/
theorem concrete_cr100_5_limited_39_rejected_40_and_150_accepted :
    validateDeck .limited (Array.replicate 39 cr100_5_bear) = .error (.tooSmall 39 40) ∧
    (Start.startWithRng {
      seats := #[
        { name := "Alice", deck := Array.replicate 39 cr100_5_bear },
        { name := "Bob", deck := Array.replicate 40 cr100_5_bear } ]
      format := .limited
      seed := 1
      norandom := true }).isOk = false ∧
    validateDeck .limited (Array.replicate 40 cr100_5_bear) = .ok () ∧
    validateDeck .limited (Array.replicate 150 cr100_5_bear) = .ok () ∧
    (let cfg : StartConfig := {
      seats := #[
        { name := "Alice", deck := Array.replicate 150 cr100_5_bear },
        { name := "Bob", deck := Array.replicate 40 cr100_5_bear } ]
      format := .limited
      seed := 1
      startingPlayer := some 0
      norandom := true }
     ∃ g rng, Start.startWithRng cfg = .ok (g, rng) ∧
       g.CoreInv ∧ g.format = .limited ∧ g.players.size = 2 ∧
       (∀ (h0 : 0 < g.players.size),
         (g.players[0]'h0).startingDeckSize = 150 ∧ (g.players[0]'h0).library.size = 150)) := by
  have h40 : validateDeck .limited (Array.replicate 40 cr100_5_bear) = .ok () :=
    validateDeck_limited_replicate 40 cr100_5_bear (by decide)
  have h150 : validateDeck .limited (Array.replicate 150 cr100_5_bear) = .ok () :=
    validateDeck_limited_replicate 150 cr100_5_bear (by decide)
  refine ⟨validateDeck_limited_lt_40_error _ (by simp [Array.size_replicate]),
    Start.startWithRng_seat_tooSmall_error _
      { name := "Alice", deck := Array.replicate 39 cr100_5_bear }
      (by simp) (by simp [Format.minDeckSize, Array.size_replicate]),
    h40, h150, ?_⟩
  let cfg : StartConfig := {
    seats := #[
      { name := "Alice", deck := Array.replicate 150 cr100_5_bear },
      { name := "Bob", deck := Array.replicate 40 cr100_5_bear } ]
    format := .limited
    seed := 1
    startingPlayer := some 0
    norandom := true }
  have hvalid : ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck ∧ seat.companion = none := by
    intro seat hmem
    simp only [cfg, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨(validateDeck_ok_iff .limited _).mp h150, rfl⟩
    · exact ⟨(validateDeck_ok_iff .limited _).mp h40, rfl⟩
  rcases Start.startWithRng_norandom_unbounded_ok cfg (by decide) rfl hvalid with
    ⟨g, rng, hs, hinv, hfmt, hsz, hexact⟩
  refine ⟨g, rng, hs, hinv, hfmt, hsz, fun h0 => ?_⟩
  have ⟨hsd, hlib⟩ := hexact 0 h0 (by decide)
  simpa [cfg, Array.size_replicate] using And.intro hsd hlib

/-- Concrete witness contrasting Commander's 100-card maximum/exact size
(99 and 101 rejected, 100 accepted) against CR 101.1 `RulebreakerSpec.noMaxDeckSize`
(99 rejected as below minimum 100, 100 and 120 accepted). -/
theorem concrete_cr100_5_commander_contrast_witness :
    validateCommanderDeck #[cr100_5_stdCommander] (Array.replicate 98 cr100_5_wastes) =
      .error (.wrongDeckSize 99 100 false) ∧
    validateCommanderDeck #[cr100_5_stdCommander] (Array.replicate 99 cr100_5_wastes) = .ok () ∧
    validateCommanderDeck #[cr100_5_stdCommander] (Array.replicate 100 cr100_5_wastes) =
      .error (.wrongDeckSize 101 100 false) ∧
    validateCommanderDeck #[cr100_5_noMaxCommander] (Array.replicate 98 cr100_5_wastes) =
      .error (.wrongDeckSize 99 100 true) ∧
    validateCommanderDeck #[cr100_5_noMaxCommander] (Array.replicate 99 cr100_5_wastes) = .ok () ∧
    validateCommanderDeck #[cr100_5_noMaxCommander] (Array.replicate 119 cr100_5_wastes) = .ok () := by
  have hstdElig : isEligibleCommander cr100_5_stdCommander = true := by
    unfold cr100_5_stdCommander isEligibleCommander isCreatureOutsideBattlefield
      CardDef.hasSupertype CardDef.isCreature CardDef.hasType
    simp
    decide
  have hstdNo : ∀ cmd ∈ #[cr100_5_stdCommander], cmd.rulebreaker? ≠ some .noMaxDeckSize := by
    intro cmd hmem
    have hEq : cmd = cr100_5_stdCommander := by simpa using hmem
    subst hEq
    unfold cr100_5_stdCommander CardDef.rulebreaker?
    simp
  have hnmElig : isEligibleCommander cr100_5_noMaxCommander = true := by
    unfold cr100_5_noMaxCommander isEligibleCommander isCreatureOutsideBattlefield
      CardDef.hasSupertype CardDef.isCreature CardDef.hasType
    simp
    decide
  have hnmRb : cr100_5_noMaxCommander.rulebreaker? = some .noMaxDeckSize := by
    unfold cr100_5_noMaxCommander CardDef.rulebreaker?
    simp [RuleModification.flatten]
  have hnmLim : match commanderDeckCopyLimit? cr100_5_noMaxCommander with | some k => 1 ≤ k | none => True := by
    have hcl : commanderDeckCopyLimit? cr100_5_noMaxCommander = some 1 := by
      unfold cr100_5_noMaxCommander commanderDeckCopyLimit? isBasicLandCard
        CardDef.isLand CardDef.hasType CardDef.hasSupertype
      simp
      decide
    rw [hcl]
    exact Nat.le_refl 1
  have hwCI : cardFullColorIdentity cr100_5_wastes = ColorSet.empty := rfl
  have hstd99 : validateCommanderDeck #[cr100_5_stdCommander] (Array.replicate 98 cr100_5_wastes) =
      .error (.wrongDeckSize 99 100 false) :=
    validateCommanderDeck_standard_lt_100_error _ _ none (by decide) (by decide)
      (fun h2 => by simp at h2)
      (fun c hc => by
        have hcEq : c = cr100_5_stdCommander := by simpa using hc
        subst hcEq
        exact hstdElig)
      hstdNo (by simp [Array.size_replicate])
  have hstd101 : validateCommanderDeck #[cr100_5_stdCommander] (Array.replicate 100 cr100_5_wastes) =
      .error (.wrongDeckSize 101 100 false) :=
    validateCommanderDeck_standard_gt_100_error _ _ none (by decide) (by decide)
      (fun h2 => by simp at h2)
      (fun c hc => by
        have hcEq : c = cr100_5_stdCommander := by simpa using hc
        subst hcEq
        exact hstdElig)
      hstdNo (by simp [Array.size_replicate])
  have hnm99 : validateCommanderDeck #[cr100_5_noMaxCommander] (Array.replicate 98 cr100_5_wastes) =
      .error (.wrongDeckSize 99 100 true) :=
    validateCommanderDeck_noMaxDeckSize_lt_100_error _ _ none (by decide) (by decide)
      (fun h2 => by simp at h2)
      (fun c hc => by
        have hcEq : c = cr100_5_noMaxCommander := by simpa using hc
        subst hcEq
        exact hnmElig)
      ⟨cr100_5_noMaxCommander, by simp, hnmRb⟩ (by simp [Array.size_replicate])
  have hnm100 : validateCommanderDeck #[cr100_5_noMaxCommander] (Array.replicate 99 cr100_5_wastes) = .ok () :=
    validateCommanderDeck_noMaxDeckSize_unbounded cr100_5_noMaxCommander cr100_5_wastes 99
      hnmElig hnmRb hnmLim cr100_5_wastes_basic hwCI (by decide) (by decide)
  have hnm120 : validateCommanderDeck #[cr100_5_noMaxCommander] (Array.replicate 119 cr100_5_wastes) = .ok () :=
    validateCommanderDeck_noMaxDeckSize_unbounded cr100_5_noMaxCommander cr100_5_wastes 119
      hnmElig hnmRb hnmLim cr100_5_wastes_basic hwCI (by decide) (by decide)
  have hstd100 : validateCommanderDeck #[cr100_5_stdCommander] (Array.replicate 99 cr100_5_wastes) = .ok () := by
    rw [validateCommanderDeck_ok_iff]
    unfold CommanderDeckValid
    dsimp only
    have hdirW : ∀ (b : Bool) (rbs : Array RulebreakerSpec),
        cardDirectlyAllowedInCommanderCI (commanderColorIdentity #[cr100_5_stdCommander] none)
          b rbs cr100_5_wastes = true := by
      intro b rbs
      unfold cardDirectlyAllowedInCommanderCI
      rw [hwCI, colorSetSubset_empty_ds]
      rfl
    have hextraEmpty : ∀ (b : Bool) (rbs : Array RulebreakerSpec),
        ((Array.replicate 99 cr100_5_wastes).toList.filter fun card =>
          !cardDirectlyAllowedInCommanderCI (commanderColorIdentity #[cr100_5_stdCommander] none)
            b rbs card) = [] := by
      intro b rbs
      rw [List.filter_eq_nil_iff]
      intro card hmem
      rw [Array.toList_replicate] at hmem
      have hcEq : card = cr100_5_wastes := (List.mem_replicate.mp hmem).2
      subst hcEq
      simp only [hdirW b rbs, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
    refine ⟨by simp, by simp, fun _ _ h => by simp at h, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      have hEq : c = cr100_5_stdCommander := by simpa using hc
      subst hEq; exact hstdElig
    · rw [hasNoMaxSize_false_of_forall hstdNo _ (fun rb hne => by cases rb <;> simp at hne ⊢)]
      simp only [Bool.false_eq_true, ↓reduceIte, Array.size_singleton, Array.size_replicate]
    · intro name c maxAllowed hfind hlim
      have hmem := Array.mem_of_find?_eq_some hfind
      have hname : c.name = name := beq_iff_eq.mp
        (Array.find?_some (p := fun (card : CardDef) => card.name == name) hfind)
      rw [Array.mem_append] at hmem
      rcases hmem with h1 | h2
      · have hcEq : c = cr100_5_stdCommander := by simpa using h1
        subst hcEq
        have hlim1 : maxAllowed = 1 := by
          have hcl : commanderDeckCopyLimit? cr100_5_stdCommander = some 1 := by
            unfold cr100_5_stdCommander commanderDeckCopyLimit? isBasicLandCard
              CardDef.isLand CardDef.hasType CardDef.hasSupertype
            simp
            decide
          rw [hcl] at hlim
          exact (Option.some.inj hlim).symm
        have hcntW : (Array.replicate 99 cr100_5_wastes).toList.countP
            (fun card => card.name == name) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx hbeq
          rw [Array.toList_replicate] at hx
          have hxEq : x = cr100_5_wastes := (List.mem_replicate.mp hx).2
          subst hxEq
          have hne : cr100_5_stdCommander.name ≠ cr100_5_wastes.name := by decide
          exact hne (hname.trans (beq_iff_eq.mp hbeq).symm)
        rw [Array.toList_append, List.countP_append, hcntW, Nat.add_zero]
        simp [hname, hlim1]
      · have hcEq : c = cr100_5_wastes := (Array.mem_replicate.mp h2).2
        subst hcEq
        unfold commanderDeckCopyLimit? at hlim
        simp [cr100_5_wastes_basic] at hlim
    · intro _ h; cases h
    · intro card hmem
      rw [hextraEmpty] at hmem
      cases hmem
    · intro hne; exact False.elim (hne (hextraEmpty _ _))
  exact ⟨hstd99, hstd100, hstd101, hnm99, hnm100, hnm120⟩

/-- Concrete end-to-end Demo pipeline witness: parsing `"250 Mountain"` via
`parseDeckListIn` yields a 250-card deck that passes `validateDeck .constructed`
and starts a Constructed game via `Start.startWithRng` with `startingDeckSize = 250`
and `library.size = 250`. -/
theorem concrete_cr100_5_demo_decklist_to_start_witness :
    ∃ deck : Array CardDef,
      parseDeckListIn #[cr100_5_mountain] #["250 Mountain"] = .ok deck ∧
      deck.size = 250 ∧
      validateDeck (demoFormat true) deck = .ok () ∧
      (let cfg : StartConfig := {
        seats := #[{ name := "Alice", deck := deck }, { name := "Bob", deck := deck }]
        format := demoFormat true
        seed := 1
        startingPlayer := some 0
        norandom := true }
       ∃ g rng, Start.startWithRng cfg = .ok (g, rng) ∧
         g.CoreInv ∧ g.format = .constructed ∧
         (∀ (h0 : 0 < g.players.size),
           (g.players[0]'h0).startingDeckSize = 250 ∧ (g.players[0]'h0).library.size = 250)) := by
  have htrimLine : "250 Mountain".trimAscii.copy = "250 Mountain" :=
    trimAscii_copy_eq_self_of_ends_non_ws_ds "250 Mountain" (by decide) (by decide)
  have hlowLine : "250 Mountain".map Char.toLower = "250 mountain" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  have hnotSide : isSideboardHeader "250 Mountain" = false := by
    unfold isSideboardHeader
    rw [htrimLine, hlowLine]
    decide
  have hnotDeck : isDeckHeader "250 Mountain" = false := by
    unfold isDeckHeader
    rw [htrimLine, hlowLine]
    decide
  have htrimMtn : "Mountain".trimAscii.copy = "Mountain" :=
    trimAscii_copy_eq_self_of_ends_non_ws_ds "Mountain" (by decide) (by decide)
  have hentry : deckListEntry? "250 Mountain" = some (250, "Mountain") := by
    unfold deckListEntry?
    rw [htrimLine]
    dsimp only
    rw [hlowLine]
    have hnotHash : "250 Mountain".startsWith "#" = false := by
      cases hs : "250 Mountain".startsWith "#" with
      | false => rfl
      | true =>
        exfalso
        rw [String.startsWith_string_iff] at hs
        rcases hs with ⟨t, ht⟩
        simp at ht
    have hnotSkip : ("250 Mountain".isEmpty || "250 Mountain".startsWith "#") = false := by
      rw [hnotHash]; decide
    have hnotHdr : (("250 mountain" == "deck") || ("250 mountain" == "sideboard")) = false := by decide
    simp only [hnotSkip, Bool.false_eq_true, ↓reduceIte, hnotHdr]
    have hprefix : parseDeckCountPrefix "250 Mountain" = some (250, "Mountain") := by
      unfold parseDeckCountPrefix
      have h250 : ("250").toNat? = some 250 := by
        unfold String.toNat? String.Slice.toNat?
        have hisNat : ("250").toSlice.isNat = true := by
          simp only [String.Slice.isNat, String.Slice.forIn_eq_forIn_toList, String.copy_toSlice]
          decide
        rw [hisNat]
        simp only [↓reduceIte, Option.some.injEq]
        rw [String.Slice.foldl_eq_foldl_toList, String.copy_toSlice]
        decide
      have hdigits : ("250 Mountain".toList.takeWhile Char.isDigit) = ['2', '5', '0'] := by decide
      have hdrop : ("250 Mountain".toList.drop 3) = ' ' :: "Mountain".toList := by decide
      have hof : String.ofList ['2', '5', '0'] = "250" := by decide
      have hofM : String.ofList "Mountain".toList = "Mountain" := String.ofList_toList
      simp only [hdigits, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hof, h250,
        List.length_cons, List.length_nil, hdrop, hofM, htrimMtn]
      decide
    rw [hprefix]
  have hfind : findCardIn? #[cr100_5_mountain] "Mountain" = some cr100_5_mountain := by
    unfold findCardIn?
    simp [cr100_5_mountain]
  have hparse : parseDeckListIn #[cr100_5_mountain] #["250 Mountain"] =
      .ok (Array.replicate 250 cr100_5_mountain) :=
    parseDeckListIn_single_line_unbounded #[cr100_5_mountain] "250 Mountain" "Mountain" 250
      cr100_5_mountain hnotSide hnotDeck hentry (by decide) hfind
  have hval : validateDeck (demoFormat true) (Array.replicate 250 cr100_5_mountain) = .ok () :=
    validateDeck_constructed_replicate_unlimited 250 cr100_5_mountain
      (cardDeckCopyLimit?_of_basicLand cr100_5_mountain_basic) (by decide)
  let cfg : StartConfig := {
    seats := #[
      { name := "Alice", deck := Array.replicate 250 cr100_5_mountain },
      { name := "Bob", deck := Array.replicate 250 cr100_5_mountain } ]
    format := demoFormat true
    seed := 1
    startingPlayer := some 0
    norandom := true }
  have hvalid : ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck ∧ seat.companion = none := by
    intro seat hmem
    simp only [cfg, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      exact ⟨(validateDeck_ok_iff .constructed _).mp hval, rfl⟩
  rcases Start.startWithRng_norandom_unbounded_ok cfg (by decide) rfl hvalid with
    ⟨g, rng, hs, hinv, hfmt, _, hexact⟩
  refine ⟨Array.replicate 250 cr100_5_mountain, hparse, Array.size_replicate, hval,
    g, rng, hs, hinv, hfmt, fun h0 => ?_⟩
  have ⟨hsd, hlib⟩ := hexact 0 h0 (by decide)
  simpa [cfg, Array.size_replicate] using And.intro hsd hlib

end Proofs.RulesDeckSize

end Mtg.Engine
