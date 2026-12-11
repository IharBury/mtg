import Mtg.Engine.Game.Activation
import Mtg.Engine.Proofs.LayersLayer6

/-!
# CR 702.8 Flash Rule Proofs (`Mtg.Engine.Proofs.RulesFlash`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.8 (Flash)** and its interactions with CR 101.2, CR 113.6,
CR 113.7a, CR 116.2a/f, CR 117.1a, CR 122.1b, CR 304.1, CR 305.2b/305.3/305.7,
CR 307.1/307.5, CR 406.3, CR 601.3, CR 609.4, CR 612.2 / 613.1c, CR 613.1a/f,
CR 702.37a, CR 702.61a, CR 702.62a, CR 702.143a, CR 702.178b, and CR 708.2a:

- **CR 702.8a** (static ability AST / canonical name / `SimpleKeyword.ofName?`
  / `KeywordAbility.ofSimpleName?` / tag matching / direct empty
  `KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change
  invariance / `EventObject.hasSimpleKeyword ... .flash` LKI consistency)
- **CR 702.8b** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .flash ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_flash_count_le_one` / `currentKeywords_flash_count`
  whenever the base card or LKI snapshot has at most one printed flash
  instance)
- **CR 122.1b** (no keyword counter grants flash:
  `CounterKind.grantedKeyword?_ne_flash`,
  `keywordCounterAbilities_hasFlash_false`, and
  `keywordCounterAbilities_flash_count_zero`)
- **CR 702.8a / 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b /
  708.2a** (zone-scope characterization in `keywordFunctionsInZone` showing
  flash functions in every castable zone — `.hand`, `.graveyard`, `.exile`,
  `.command`, `.library`, `.stack` — as well as `.battlefield`, and not in
  `.ante` or `.outside`; `resolveProtectionKeywords` and
  `baseKeywordsWithCounters` characterizations for LKI snapshots, face-down
  objects, and face-up objects; `hasFlash_lkiSnapshot`; `mkLayer6InitState`
  masked/count bounds; `applyLayer6Removal` / `applyLayer6Entry` /
  `finalizeLayer6State` / `evalLayer6Loop` / `runLayer6Entries` /
  `evalLayer6Aux` flash semantics and `countSimple ≤ 1` preservation; and
  `evalLayer6Fast` vs. `evalLayer6` agreement)
- **CR 702.8a / 304.1 / 307.1** (printed `CardDef.hasInstantSpeed` and
  `CardDef.hasSorcerySpeed` characterizations)
- **CR 702.8a / 117.1a / 406.3 / 609.4 / 702.37a / 702.143a / 708.2a** (runtime
  cast timing in `Game.timingAllowsCast`: spell-zone and origin-zone flash both
  reduce `timingAllowsCast` directly to `timingPrioOk` — equal to
  `Game.hasPriority` under default arguments — matching instant timing
  identically via `timingAllowsCast_spell_flash_eq_instant` and
  `timingAllowsCast_origin_flash_eq_instant`, while still requiring priority
  when `requirePriority = true`; CR 609.4 `"as though it had flash"` overrides
  from play permissions and `.nextSpellHasFlash`; CR 708.2a / 702.37a face-down
  Morph masking on `morphSpellFace` vs. CR 702.143a / 406.3 unmasked face-up
  timing probe for exiled face-down cards; and sorcery-speed fallback when no
  flash or override applies)
- **CR 305.2b / 305.3 / 117.1a / 702.62a / 601.3 / 702.61a** (land-play
  restrictions that still apply even with flash — off-turn plays under CR 305.3,
  no land plays remaining under CR 305.2b, and missing priority under CR 117.1a
  / 702.8a — in `Game.canPlayLand` and `Game.playLandWith`; note that
  `Game.canPlayLand` is currently a card-independent `asSorcery?` gate and does
  not model CR 702.8a / 701.18b / 305.9 on-turn instant-speed flash lands
  outside a main phase or with a nonempty stack; cards with flash may be
  suspended at instant speed via `Game.suspendCard`; and global instant-stopping
  casting locks still reject casting even with flash).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.flash` -/

private theorem simpleKeyword_beq_flash_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.flash) = true ↔ sk = .flash := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem flash_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.flash == sk) = true ↔ sk = .flash := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_flash_iff (k : KeywordAbility) :
    (k == Keyword.flash) = true ↔ k = Keyword.flash := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.flash) = true ↔
      KeywordAbility.simple sk = .simple .flash
    rw [simpleKeyword_beq_flash_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem flash_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.flash == k) = true ↔ k = Keyword.flash := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.flash == sk) = true ↔
      KeywordAbility.simple sk = .simple .flash
    rw [flash_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_flash_symm (k : KeywordAbility) :
    (Keyword.flash == k) = (k == Keyword.flash) :=
  Bool.eq_iff_iff.mpr
    ((flash_beq_keyword_iff k).trans (keyword_beq_flash_iff k).symm)

private theorem list_countFlash_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.flash then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.flash then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.flash) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_flash_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .flash =
      KeywordAbility.countSimple ks .flash +
        if (k == Keyword.flash) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.flash) = true
  · simp [Keyword.flash] at hk ⊢
    simp [hk]
  · simp [Keyword.flash] at hk ⊢
    simp [hk]

private theorem hasFlash_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasFlash ks = ks.toList.any (· == Keyword.flash) := by
  unfold KeywordAbility.hasFlash KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.flash == x) =
      (fun x : KeywordAbility => x == Keyword.flash) := by
    funext x
    exact keyword_beq_flash_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countFlash_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.flash) = false) :
    xs.foldl (fun n k => if k == Keyword.flash then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_flash_eq_zero_of_not_hasFlash
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFlash ks = false) :
    KeywordAbility.countSimple ks .flash = 0 := by
  rw [hasFlash_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countFlash_eq_zero_of_any_false h

private theorem list_countFlash_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.flash) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.flash then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.flash) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countFlash_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.flash) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_flash_pos_of_hasFlash {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFlash ks = true) :
    0 < KeywordAbility.countSimple ks .flash := by
  rw [hasFlash_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countFlash_pos_of_any_true h

private theorem list_filter_countFlash_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.flash then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.flash then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.flash) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countFlash_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.flash) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countFlash_foldl (rest.filter p) 1, list_countFlash_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_flash_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .flash ≤
      KeywordAbility.countSimple ks .flash := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countFlash_le ks.toList p

private theorem trimAscii_copy_eq_self_of_ends_non_ws (s : String)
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

private theorem zone_beq_self_flash (z : Zone) : (z == z) = true := by
  cases z with
  | battlefield | stack | exile | command | ante => rfl
  | library p | hand p | graveyard p | outside p =>
    cases p with
    | mk idx => exact beq_self_eq_true idx

/-! ### 1. CR 702.8a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.8a: Canonical Oracle text name of `SimpleKeyword.flash`. -/
theorem flash_oracleName : SimpleKeyword.flash.oracleName = "flash" := rfl

/-- CR 702.8a: `SimpleKeyword.flash` belongs to `SimpleKeyword.all`. -/
theorem flash_mem_all : SimpleKeyword.flash ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.8a: `SimpleKeyword.ofName?` parses `"flash"` to `some .flash`. -/
theorem flash_ofName? : SimpleKeyword.ofName? "flash" = some .flash := by
  unfold SimpleKeyword.ofName?
  have htr : "flash".trimAscii.copy = "flash" :=
    trimAscii_copy_eq_self_of_ends_non_ws "flash" (by decide) (by decide)
  have hlow : "flash".map Char.toLower = "flash" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.8a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Flash"` to
`some .flash`. -/
theorem flash_ofName?_title : SimpleKeyword.ofName? "Flash" = some .flash := by
  unfold SimpleKeyword.ofName?
  have htr : "Flash".trimAscii.copy = "Flash" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Flash" (by decide) (by decide)
  have hlow : "Flash".map Char.toLower = "flash" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.8b: Multiple instances of flash on the same object are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem flash_not_cumulative : SimpleKeyword.flash.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.8a: Layer-3 text-changing effects leave `Keyword.flash`
unchanged. -/
theorem applyTextChanges_flash (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.flash = Keyword.flash := by
  change (if tcs.isEmpty then Keyword.flash else _) = Keyword.flash
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.8a: `KeywordAbility.ofSimpleName?` parses `"flash"` to `some Keyword.flash`. -/
theorem ofSimpleName?_flash :
    KeywordAbility.ofSimpleName? "flash" = some Keyword.flash := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "flash".trimAscii.copy = "flash" :=
    trimAscii_copy_eq_self_of_ends_non_ws "flash" (by decide) (by decide)
  have hlow : "flash".map Char.toLower = "flash" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.flash_ofName?]
  rfl

/-- CR 702.8a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Flash"` to
`some Keyword.flash`. -/
theorem ofSimpleName?_flash_title :
    KeywordAbility.ofSimpleName? "Flash" = some Keyword.flash := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Flash".trimAscii.copy = "Flash" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Flash" (by decide) (by decide)
  have hlow : "Flash".map Char.toLower = "flash" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.flash_ofName?]
  rfl

/-- CR 702.8a: `Keyword.flash` matches the simple keyword tag `.simple sk` if and only if
`sk = .flash`. -/
theorem matchesTag_flash_simple_iff (sk : SimpleKeyword) :
    Keyword.flash.matchesTag (.simple sk) = true ↔ sk = .flash := by
  change (SimpleKeyword.flash == sk) = true ↔ sk = .flash
  exact flash_beq_simpleKeyword_iff sk

/-- CR 702.8a: `Keyword.flash` never matches any parameterized keyword tag. -/
theorem matchesTag_flash_param (pt : ParamKeywordTag) :
    Keyword.flash.matchesTag (.param pt) = false := rfl

/-- CR 702.8a: Flash is a direct static ability with an empty `KeywordAbility.expand`
(no expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_flash_empty :
    KeywordAbility.expand Keyword.flash = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.8a: Layer-3 text-changing effects neither add nor remove flash
from any keyword array. -/
theorem hasFlash_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasFlash (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasFlash ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.flash) =
        (k == Keyword.flash) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.flash) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasFlash
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasFlash ks
  split
  · rfl
  · rw [hasFlash_eq_any_list, hasFlash_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.flash) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.flash) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.8a: Layer-3 text-changing effects preserve the exact number of
flash instances in any keyword array. -/
theorem countSimple_applyTextChanges_flash (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .flash =
      KeywordAbility.countSimple ks .flash := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.flash) =
        (k == Keyword.flash) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.flash) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .flash =
    KeywordAbility.countSimple ks .flash
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.flash) = true then n + 1 else n) =
        (if (k == Keyword.flash) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.flash) = true then n + 1 else n) =
        (fun n k =>
          if (k == Keyword.flash) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.8b — Redundancy & Deduplication of Multiple Flash Instances -/

/-- CR 702.8b: Multiple instances of flash on the same object are redundant. -/
theorem flash_not_cumulative : Keyword.flash.isCumulative = false := rfl

/-- `KeywordAbility.hasFlash ks = true` if and only if `Keyword.flash ∈ ks`. -/
theorem hasFlash_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasFlash ks = true ↔ Keyword.flash ∈ ks := by
  rw [hasFlash_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_flash_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.flash, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .flash` if and only if
`KeywordAbility.hasFlash ks = true`. -/
theorem countSimple_flash_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .flash ↔ KeywordAbility.hasFlash ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasFlash ks with
    | true => rfl
    | false =>
      have hz := countSimple_flash_eq_zero_of_not_hasFlash h
      omega
  · exact countSimple_flash_pos_of_hasFlash

/-- CR 702.8b: Adding `Keyword.flash` to a keyword array that already has flash is a no-op. -/
theorem add_flash_of_hasFlash {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFlash ks = true) :
    KeywordAbility.add ks Keyword.flash = ks := by
  unfold add
  have hcont : ks.contains Keyword.flash = true := h
  simp [flash_not_cumulative, hcont]

/-- Adding `Keyword.flash` guarantees `hasFlash = true`. -/
theorem add_flash_hasFlash (ks : Array KeywordAbility) :
    KeywordAbility.hasFlash (KeywordAbility.add ks Keyword.flash) = true := by
  by_cases h : KeywordAbility.hasFlash ks = true
  · rw [add_flash_of_hasFlash h]; exact h
  · have hfalse : ks.contains Keyword.flash = false := Bool.eq_false_iff.mpr h
    rw [hasFlash_iff_mem]
    unfold add
    simp only [flash_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasFlash = true` iff `ks` already had flash or
`k = Keyword.flash`. -/
theorem add_hasFlash_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasFlash (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasFlash ks = true ∨ k = Keyword.flash := by
  rw [hasFlash_iff_mem, hasFlash_iff_mem]
  unfold add
  split
  · rw [Array.mem_push]
    exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
  · rename_i hnot
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hnot
    have hcont : ks.contains k = true := by
      cases hc : ks.contains k with
      | true => rfl
      | false => exact absurd hc hnot.2
    constructor
    · intro hm; exact Or.inl hm
    · rintro (hm | rfl)
      · exact hm
      · exact (hasFlash_iff_mem ks).mp hcont

/-- CR 702.8b: Merging two flash instances deduplicates to a single instance. -/
theorem merge_flash_dup :
    KeywordAbility.merge #[Keyword.flash] #[Keyword.flash] = #[Keyword.flash] := by
  have hf : KeywordAbility.hasFlash #[Keyword.flash] = true :=
    (hasFlash_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_flash_of_hasFlash hf]

/-- CR 702.8b: Merging `#[Keyword.flash]` into an array that already has flash is a no-op. -/
theorem merge_flash_of_hasFlash {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFlash ks = true) :
    KeywordAbility.merge ks #[Keyword.flash] = ks := by
  unfold merge
  simp [add_flash_of_hasFlash h]

private theorem foldl_add_hasFlash_iff (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasFlash (xs.foldl add a) = true ↔
      KeywordAbility.hasFlash a = true ∨ Keyword.flash ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasFlash_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has flash iff either input array has flash. -/
theorem merge_hasFlash_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasFlash (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasFlash a = true ∨ KeywordAbility.hasFlash b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasFlash_iff, Array.mem_toList_iff, ← hasFlash_iff_mem]

/-- CR 702.8b: Adding `Keyword.flash` to an array with at most one flash instance produces
exactly one flash instance (never two). -/
theorem countSimple_add_flash_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .flash ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.flash) .flash = 1 := by
  by_cases h : KeywordAbility.hasFlash ks = true
  · rw [add_flash_of_hasFlash h]
    have hpos := countSimple_flash_pos_of_hasFlash h
    omega
  · have hfalse : KeywordAbility.hasFlash ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_flash_eq_zero_of_not_hasFlash hfalse
    have hcont : ks.contains Keyword.flash = false := hfalse
    unfold add
    simp only [flash_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_flash_push, hz]
    have hbeq : (Keyword.flash == Keyword.flash) = true := rfl
    simp [hbeq]

/-- CR 702.8b: Adding any keyword `k` to an array with at most one flash instance preserves
`countSimple ... .flash ≤ 1`. -/
theorem countSimple_add_flash_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .flash ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .flash ≤ 1 := by
  by_cases hk : (k == Keyword.flash) = true
  · have heq : k = Keyword.flash := (keyword_beq_flash_iff k).mp hk
    subst heq
    rw [countSimple_add_flash_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_flash_push]
      have hkF : (k == Keyword.flash) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.8b: Merging any keyword array `b` (even containing repeated flash entries) into an
array `a` with at most one flash instance never exceeds one flash instance. -/
theorem countSimple_merge_flash_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .flash ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .flash ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_flash_le_one a k hle)

private theorem foldl_merge_hasFlash_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasFlash (xss.foldl merge acc) = true ↔
      KeywordAbility.hasFlash acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasFlash ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasFlash_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hf⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hf⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hf⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hf)
      · exact Or.inr ⟨ys, hys, hf⟩

/-- `KeywordAbility.mergeAll kss` has flash iff some input array in `kss` has flash. -/
theorem mergeAll_hasFlash_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasFlash (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasFlash ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasFlash_iff]
  have hempty : KeywordAbility.hasFlash #[] = false := by
    simp [KeywordAbility.hasFlash, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.8b: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.flash` instance, regardless of how many flash entries appear across `kss`. -/
theorem countSimple_mergeAll_flash_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .flash ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .flash ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .flash ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_flash_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.8a / 113.7a: `EventObject.hasSimpleKeyword o .flash` agrees with
`KeywordAbility.hasFlash` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_flash_eq_hasFlash (o : EventObject) :
    o.hasSimpleKeyword .flash = KeywordAbility.hasFlash o.keywords := rfl

/-- CR 702.8a / 113.7a: `EventObject.hasSimpleKeyword o .flash = true` if and only if
`Keyword.flash ∈ o.keywords`. -/
theorem hasSimpleKeyword_flash_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .flash = true ↔ Keyword.flash ∈ o.keywords :=
  KeywordAbility.hasFlash_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — No Flash Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.flash`. -/
theorem grantedKeyword?_ne_flash (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.flash := by
  cases k <;> simp [grantedKeyword?, Keyword.flash]

end CounterKind

/-! ### 4. Printed `CardDef` Timing (`CardDef.hasInstantSpeed` / `CardDef.hasSorcerySpeed`) -/

namespace CardDef

/-- CR 702.8a / 304.1: `CardDef.hasInstantSpeed c = true` iff `c` is an instant or has
printed `Keyword.flash`. -/
theorem hasInstantSpeed_iff (c : CardDef) :
    c.hasInstantSpeed = true ↔ c.isInstant = true ∨ KeywordAbility.hasFlash c.keywords = true := by
  simp [hasInstantSpeed]

/-- CR 702.8a: Any `CardDef` with printed `Keyword.flash` has `hasInstantSpeed = true`. -/
theorem hasInstantSpeed_of_flash (c : CardDef)
    (hflash : KeywordAbility.hasFlash c.keywords = true) :
    c.hasInstantSpeed = true :=
  (hasInstantSpeed_iff c).mpr (Or.inr hflash)

/-- CR 304.1: Any instant `CardDef` has `hasInstantSpeed = true`. -/
theorem hasInstantSpeed_of_instant (c : CardDef) (hinst : c.isInstant = true) :
    c.hasInstantSpeed = true :=
  (hasInstantSpeed_iff c).mpr (Or.inl hinst)

/-- CR 702.8a / 304.1: A `CardDef` with printed `Keyword.flash` matches an instant's
`hasInstantSpeed`. -/
theorem hasInstantSpeed_flash_eq_instant (c inst : CardDef)
    (hflash : KeywordAbility.hasFlash c.keywords = true)
    (hinst : inst.isInstant = true) :
    c.hasInstantSpeed = inst.hasInstantSpeed := by
  rw [hasInstantSpeed_of_flash c hflash, hasInstantSpeed_of_instant inst hinst]

/-- CR 702.8a / 302.1 / 307.1: `CardDef.hasSorcerySpeed c = true` iff `c` is neither an
instant, nor a land, nor has printed `Keyword.flash`. -/
theorem hasSorcerySpeed_iff (c : CardDef) :
    c.hasSorcerySpeed = true ↔
      c.isInstant = false ∧ c.isLand = false ∧ KeywordAbility.hasFlash c.keywords = false := by
  unfold hasSorcerySpeed
  simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc]

/-- CR 702.8a: Printed `Keyword.flash` clears `CardDef.hasSorcerySpeed`. -/
theorem hasSorcerySpeed_false_of_flash (c : CardDef)
    (hflash : KeywordAbility.hasFlash c.keywords = true) :
    c.hasSorcerySpeed = false := by
  unfold hasSorcerySpeed
  simp [hflash]

end CardDef

namespace Game

private theorem foldl_keywordCounters_hasFlash_false (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (hnone : ∀ p ∈ entries, p.2 ≠ Keyword.flash)
    (hacc : KeywordAbility.hasFlash acc = false) :
    KeywordAbility.hasFlash
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = false := by
  induction entries generalizing acc with
  | nil => exact hacc
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 ≠ Keyword.flash :=
      fun q hq => hnone q (List.mem_cons_of_mem _ hq)
    have hkw : kw ≠ Keyword.flash := hnone (k, kw) List.mem_cons_self
    simp only [List.foldl_cons]
    apply ih _ hrest
    split
    · apply Bool.eq_false_iff.mpr
      intro hmem
      rw [KeywordAbility.merge_hasFlash_iff] at hmem
      rcases hmem with haccT | hkwArr
      · exact Bool.noConfusion (hacc.symm.trans haccT)
      · rw [KeywordAbility.hasFlash_iff_mem] at hkwArr
        split at hkwArr
        · exact hkw (Array.eq_of_mem_replicate hkwArr).symm
        · rw [← Array.mem_toList_iff] at hkwArr
          simp only [List.mem_singleton] at hkwArr
          exact hkw hkwArr.symm
    · exact hacc

/-- CR 122.1b / 702.8a: Keyword counters on `o` never grant `Keyword.flash`. -/
theorem keywordCounterAbilities_hasFlash_false (o : GameObject) :
    KeywordAbility.hasFlash (keywordCounterAbilities o) = false := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.hasFlash, KeywordAbility.hasSimple]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnone : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ Keyword.flash := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp [hgk] at hmap
        subst hmap
        intro heq
        exact CounterKind.grantedKeyword?_ne_flash k (hgk.trans (congrArg some heq))
    exact foldl_keywordCounters_hasFlash_false o CounterKind.keywordCounters.toList #[]
      hnone (by simp [KeywordAbility.hasFlash, KeywordAbility.hasSimple])

/-- CR 122.1b / 702.8b: `keywordCounterAbilities o` always contains zero `Keyword.flash`
instances. -/
theorem keywordCounterAbilities_flash_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .flash = 0 :=
  countSimple_flash_eq_zero_of_not_hasFlash (keywordCounterAbilities_hasFlash_false o)

/-! ### 5. CR 702.8a / 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a & CR 613.1f Layer 6 -/

/-- CR 702.8a / 113.6b,e / 702.178b: `keywordFunctionsInZone` enables `Keyword.flash` in every
castable zone (`isCastableZoneKind`: `.hand`, `.graveyard`, `.exile`, `.command`, `.library`,
`.stack`) as well as `.battlefield` (the general battlefield-zone default), and returns
`false` in `.ante` and `.outside`. -/
theorem keywordFunctionsInZone_flash_iff (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.flash = true ↔
      zk = .battlefield ∨ isCastableZoneKind zk = true := by
  cases zk <;> decide

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions in every zone from which a card or spell
could be played (`isCastableZoneKind zk = true`). -/
theorem keywordFunctionsInZone_flash_of_isCastableZoneKind (zk : ZoneKind)
    (hcast : isCastableZoneKind zk = true) :
    keywordFunctionsInZone zk Keyword.flash = true :=
  (keywordFunctionsInZone_flash_iff zk).mpr (Or.inr hcast)

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions in `.hand`. -/
theorem keywordFunctionsInZone_flash_hand :
    keywordFunctionsInZone .hand Keyword.flash = true := rfl

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions in `.graveyard`. -/
theorem keywordFunctionsInZone_flash_graveyard :
    keywordFunctionsInZone .graveyard Keyword.flash = true := rfl

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions in `.exile`. -/
theorem keywordFunctionsInZone_flash_exile :
    keywordFunctionsInZone .exile Keyword.flash = true := rfl

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions in `.command`. -/
theorem keywordFunctionsInZone_flash_command :
    keywordFunctionsInZone .command Keyword.flash = true := rfl

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions in `.library`. -/
theorem keywordFunctionsInZone_flash_library :
    keywordFunctionsInZone .library Keyword.flash = true := rfl

/-- CR 702.8a / 113.6b,e: `Keyword.flash` functions on `.stack`. -/
theorem keywordFunctionsInZone_flash_stack :
    keywordFunctionsInZone .stack Keyword.flash = true := rfl

/-- CR 113.6 / 702.178b: `keywordFunctionsInZone` returns `true` for `Keyword.flash` on
`.battlefield`. -/
theorem keywordFunctionsInZone_flash_battlefield :
    keywordFunctionsInZone .battlefield Keyword.flash = true := rfl

/-- CR 702.8a / 113.6b,e / 702.178b: `Keyword.flash` does not function in non-castable zones
(`.ante` and `.outside`). -/
theorem keywordFunctionsInZone_flash_nonCastable_offBattlefield (zk : ZoneKind)
    (hbf : zk ≠ .battlefield) (hnc : isCastableZoneKind zk = false) :
    keywordFunctionsInZone zk Keyword.flash = false := by
  cases zk with
  | battlefield => exact absurd rfl hbf
  | hand | graveyard | exile | command | library | stack => exact Bool.noConfusion hnc
  | ante | outside => rfl

/-- CR 702.8a: Any multiplicity of `Keyword.flash` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_flash_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.flash) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepFlash (src : GameObject) (cmdId? : Option ColorSet)
    (dropUnchosen : Bool) (acc : Array KeywordAbility) (k : KeywordAbility) :
    Array KeywordAbility :=
  match k with
  | .protection .chosenCardType =>
    match src.status.chosenCardType with
    | some t => acc.push (.protection (.cardType t))
    | none => if dropUnchosen then acc else acc.push (.protection .chosenCardType)
  | .protection (.color .chosenOnSource) =>
    match src.status.chosenColor with
    | some c => acc.push (.protection (.color (.literal c)))
    | none => if dropUnchosen then acc else acc.push (.protection (.color .chosenOnSource))
  | .protection (.subtype .chosenOnSource) =>
    match src.status.chosenCreatureType with
    | some ty => acc.push (.protection (.subtype (.literal ty)))
    | none => if dropUnchosen then acc else acc.push (.protection (.subtype .chosenOnSource))
  | .protection .notInCommanderIdentity =>
    match cmdId? with
    | some cmdCI =>
      Color.all.foldl (fun a c =>
        if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) acc
    | none => if dropUnchosen then acc else acc.push (.protection .notInCommanderIdentity)
  | .hexproof (some (.color .chosenOnSource)) =>
    match src.status.chosenColor with
    | some c => acc.push (.hexproof (some (.color (.literal c))))
    | none => if dropUnchosen then acc else acc.push (.hexproof (some (.color .chosenOnSource)))
  | .hexproof (some (.subtype .chosenOnSource)) =>
    match src.status.chosenCreatureType with
    | some ty => acc.push (.hexproof (some (.subtype (.literal ty))))
    | none =>
      if dropUnchosen then acc else acc.push (.hexproof (some (.subtype .chosenOnSource)))
  | other => acc.push other

private theorem hasFlash_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasFlash (a.push k) =
      (KeywordAbility.hasFlash a || (k == Keyword.flash)) := by
  rw [hasFlash_eq_any_list, hasFlash_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepFlash_hasFlash (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasFlash (resolveProtStepFlash src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasFlash acc || (k == Keyword.flash)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasFlash
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasFlash a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasFlash_push]
        change (KeywordAbility.hasFlash a || false) = KeywordAbility.hasFlash a
        exact Bool.or_false _
  unfold resolveProtStepFlash
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.flash) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasFlash_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasFlash_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasFlash_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasFlash_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasFlash_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasFlash_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasFlash_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasFlash_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasFlash_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasFlash_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.flash) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasFlash_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasFlash_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasFlash_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasFlash_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasFlash_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasFlash_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasFlash_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasFlash_push]; exact Bool.or_false _
  | _ => exact hasFlash_push acc _

private theorem resolveProtectionKeywords_foldl_hasFlash (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasFlash
      (ks.foldl (resolveProtStepFlash src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasFlash acc || ks.any (· == Keyword.flash)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepFlash_hasFlash, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.flash`. -/
theorem resolveProtectionKeywords_hasFlash (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasFlash (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasFlash ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepFlash src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasFlash, hasFlash_eq_any_list ks]
  have hempty : KeywordAbility.hasFlash #[] = false := by
    simp [KeywordAbility.hasFlash, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepFlash_countSimple_flash (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
      (resolveProtStepFlash src cmdId? dropUnchosen acc k) .flash =
      KeywordAbility.countSimple acc .flash +
        if (k == Keyword.flash) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .flash =
        KeywordAbility.countSimple a .flash := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_flash_push]
        change KeywordAbility.countSimple a .flash + (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepFlash
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.flash) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_flash_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_flash_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_flash_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_flash_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_flash_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_flash_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_flash_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_flash_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_flash_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_flash_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.flash) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_flash_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_flash_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_flash_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_flash_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_flash_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_flash_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_flash_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_flash_push]; exact Nat.add_zero _
  | _ => exact countSimple_flash_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_flash (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
      (ks.foldl (resolveProtStepFlash src cmdId? dropUnchosen) acc) .flash =
      KeywordAbility.countSimple acc .flash +
        ks.foldl (fun n k => if k == Keyword.flash then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepFlash_countSimple_flash]
    by_cases hk : (k == Keyword.flash) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countFlash_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.flash`. -/
theorem resolveProtectionKeywords_countSimple_flash (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?)
        .flash =
      KeywordAbility.countSimple ks .flash := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepFlash src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_flash]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.8a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded flash status. -/
theorem baseKeywordsWithCounters_lki_hasFlash (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasFlash (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFlash o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasFlash o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.8a: A face-down masked non-LKI object has no flash in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
flash). -/
theorem baseKeywordsWithCounters_faceDown_hasFlash (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasFlash (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasFlash_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.8a: A face-up non-LKI object has flash in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has flash (regardless of
Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasFlash (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasFlash (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFlash (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasFlash_iff, resolveProtectionKeywords_hasFlash,
    keywordCounterAbilities_hasFlash_false]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasFlash_applyTextChanges, or_false]

/-- CR 113.7a / 702.8a: On an LKI snapshot, `Game.hasFlash` evaluates directly to
`KeywordAbility.hasFlash o.printed.keywords`. -/
theorem hasFlash_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasFlash o = KeywordAbility.hasFlash o.printed.keywords := by
  unfold hasFlash hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasFlash o o.printed.keywords false

/-- CR 613.1f / 702.8a: `"loses all abilities"` (`AbilityRemoval.all`) removes flash. -/
theorem applyLayer6Removal_all_hasFlash (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasFlash (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasFlash, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.8a: `"loses indestructible"` leaves flash untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasFlash (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasFlash (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasFlash st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasFlash_iff_mem, KeywordAbility.hasFlash_iff_mem, Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.8a: `"loses [keywords]"` removes flash when `Keyword.flash ∈ ks`. -/
theorem applyLayer6Removal_loseFlash_hasFlash (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.flash ∈ ks) :
    KeywordAbility.hasFlash (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hf
  rw [KeywordAbility.hasFlash_iff_mem, Array.mem_filter] at hf
  rcases hf with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.flash (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.8a: `"loses [keywords]"` leaves flash untouched when
`Keyword.flash ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_flash (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.flash ∉ ks) :
    KeywordAbility.hasFlash (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasFlash st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasFlash_iff_mem, KeywordAbility.hasFlash_iff_mem, Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk =>
        have hsk : sk = .flash := (simpleKeyword_beq_flash_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.8b: Layer-6 ability removals never increase the count of flash instances. -/
theorem applyLayer6Removal_countSimple_flash_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .flash ≤
      KeywordAbility.countSimple st.kw .flash := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_flash_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_flash_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .flash ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.8a: Any Layer-6 entry whose `addKw` contains flash grants flash to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasFlash_of_addFlash (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasFlash e.addKw = true) :
    KeywordAbility.hasFlash (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasFlash_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasFlash_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasFlash_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.8b: Applying any Layer-6 entry preserves the single-instance flash bound
`countSimple ... .flash ≤ 1`. -/
theorem applyLayer6Entry_countSimple_flash_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .flash ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .flash ≤ 1 := by
  have hbase :
      KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf e.rem cur).kw .flash ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_flash_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_flash_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_flash_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_flash_le_one _ _ hbase

/-- CR 613.1f / 702.8a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasFlash`. -/
theorem evalLayer6Fast_hasFlash_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFlash (g.evalLayer6Fast o).kw =
      KeywordAbility.hasFlash (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasFlash (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed flash. -/
theorem mkLayer6InitState_masked_hasFlash (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasFlash
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasFlash, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.8b: `mkLayer6InitState` produces at most as many flash instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_flash_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .flash ≤
      KeywordAbility.countSimple bc.keywords .flash := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_flash]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_flash]
        exact Nat.le_refl _

/-- CR 613.1f / 101.2 / 702.8b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of flash instances. -/
theorem finalizeLayer6State_countSimple_flash_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      .flash ≤
      KeywordAbility.countSimple st.kw .flash := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_flash_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_flash_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_flash_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.8b: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .flash ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_flash_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .flash ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .flash ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_flash_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.8b: `runLayer6Entries` preserves `countSimple ... .flash ≤ 1` whenever
`initState` has at most one flash instance and `finalize` does not increase flash count. -/
theorem runLayer6Entries_countSimple_flash_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .flash ≤
      KeywordAbility.countSimple s.kw .flash)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .flash ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .flash ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_flash_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_flash_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.8b: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one flash
instance on any object whose base card (or LKI snapshot) has at most one printed flash
instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous effects
in `g`. -/
theorem evalLayer6Aux_countSimple_flash_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .flash ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .flash ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .flash ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_flash]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc :
          (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
            g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_flash_le_one
      · intro s
        exact finalizeLayer6State_countSimple_flash_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_flash_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.8b / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.flash`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed flash instance
(`hle`). -/
theorem evalLayer6Fast_flash_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .flash ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .flash ≤ 1 :=
  evalLayer6Aux_countSimple_flash_le_one g false .full 2 o hle

/-- CR 702.8b / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.flash` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed flash instance (`hle`). -/
theorem evalLayer6_flash_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .flash ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .flash ≤ 1 :=
  evalLayer6Aux_countSimple_flash_le_one g true .full 2 o hle

/-- CR 702.8b / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.flash`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed flash instance
(`hle`). -/
theorem currentKeywords_flash_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .flash ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .flash ≤ 1 :=
  evalLayer6Aux_countSimple_flash_le_one g false .keywords 2 o hle

/-- CR 702.8b / 613.1f: Exact flash instance count in `Game.currentKeywords g o` (`1` if
`g.hasFlash o = true` and `0` if `g.hasFlash o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed flash instance (`hle`). -/
theorem currentKeywords_flash_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .flash ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .flash =
      if g.hasFlash o then 1 else 0 := by
  have hbound := currentKeywords_flash_count_le_one g o hle
  cases hf : g.hasFlash o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .flash :=
      (KeywordAbility.countSimple_flash_pos_iff _).mpr hf
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_flash_eq_zero_of_not_hasFlash hf

/-! ### 6. CR 702.8a — Runtime Cast Timing (`Game.timingAllowsCast`) & Instant Equivalence -/

/-- Exact `dummy` object constructed inside `Game.timingAllowsCast`. -/
def timingProbeDummy (p : PlayerId) (face : CardDef) (card? : Option GameObject) : GameObject :=
  card?.getD
    { id := noSourceSentinelId, owner := p, controller := some p, zone := .hand p,
      printed := face, status := if face.name == "" then { faceDown := true } else {} }

/-- Exact `actualFace` computed inside `Game.timingAllowsCast`. -/
def timingProbeActualFace (g : Game) (face : CardDef) (card? : Option GameObject) : CardDef :=
  match card?.bind (fun o => g.actualPrintedManaCost? o face) with
  | some mc => if mc == face.manaCost then face else { face with manaCost := mc }
  | none =>
    if face.name == "" then { face with manaCost := { symbols := #[] } }
    else face

/-- Exact stack-zone spell probe `spellObj` evaluated inside `Game.timingAllowsCast`. -/
def timingProbeSpellObj (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject) : GameObject :=
  let dummy := timingProbeDummy p face card?
  { dummy with
    zone := .stack
    controller := some p
    printed := timingProbeActualFace g face card?
    status := { dummy.status with faceDown := (face.name == "") } }

/-- Exact `ObjectView` constructed for peer/next-spell flash predicates inside
`Game.timingAllowsCast`. -/
def timingProbeSpellView (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject) : ObjectView :=
  let dummy := timingProbeDummy p face card?
  EvalExpr.spellFaceView g dummy (timingProbeActualFace g face card?) p
    (g.actualCastManaValue dummy face)

/-- Exact origin-zone object probe `originFaceObj` evaluated inside `Game.timingAllowsCast`
when `card? = some card` (CR 702.8a: flash functioning in the card's origin zone). -/
def timingProbeOriginObj (g : Game) (face : CardDef) (card : GameObject) : GameObject :=
  { card with
    printed := timingProbeActualFace g face (some card)
    status := { card.status with faceDown := (face.name == "") } }

/-- Exact priority gate `prioOk` checked by `Game.timingAllowsCast`. -/
def timingPrioOk (g : Game) (p : PlayerId)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (requirePriority : Bool := true) : Bool :=
  if !requirePriority then true
  else if excludeStackId.isSome || ignorePending then
    !g.over && g.priority == p && g.playersReceivePriority
  else g.hasPriority p

/-- Default-argument `timingPrioOk` (`excludeStackId = none`, `ignorePending = false`,
`requirePriority = true`) is `Game.hasPriority g p`. -/
theorem timingPrioOk_default (g : Game) (p : PlayerId) :
    timingPrioOk g p none false true = g.hasPriority p := rfl

/-- When `requirePriority = false`, `timingPrioOk` is unconditionally `true`. -/
theorem timingPrioOk_requirePriority_false (g : Game) (p : PlayerId)
    (excludeStackId : Option ObjectId) (ignorePending : Bool) :
    timingPrioOk g p excludeStackId ignorePending false = true := rfl

/-- CR 117.1a / 505: Having sorcery-speed timing (`Game.asSorcery? g p = true`) implies having
priority (`Game.hasPriority g p = true`), because players always receive priority during
main phases. -/
theorem hasPriority_of_asSorcery (g : Game) (p : PlayerId)
    (h : g.asSorcery? p = true) :
    g.hasPriority p = true := by
  unfold asSorcery? at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨hnotOver, hpend⟩, _⟩, hmain⟩, _⟩, hprio⟩
  have hrecv : g.playersReceivePriority = true := by
    unfold playersReceivePriority
    cases hst : g.step with
    | precombatMain | postcombatMain => rfl
    | untap | upkeep | draw | beginningOfCombat | declareAttackers | declareBlockers
      | combatDamage | endOfCombat | «end» | cleanup =>
      rw [hst] at hmain
      exact Bool.noConfusion hmain
  unfold hasPriority
  simp [hnotOver, hpend, hprio, hrecv]

/-- CR 117.1a / 702.8a: `Game.timingAllowsCast = true` always requires `timingPrioOk = true`. -/
theorem timingAllowsCast_implies_prioOk (g : Game) (p : PlayerId) (face : CardDef)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none) (requirePriority : Bool := true)
    (h : g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority = true) :
    timingPrioOk g p excludeStackId ignorePending requirePriority = true := by
  unfold timingAllowsCast at h
  dsimp only at h
  exact (Bool.and_eq_true _ _).mp h |>.1

/-- CR 117.1a / 702.8a: Whenever `timingPrioOk = false`, `Game.timingAllowsCast` returns
`false`, even if the card is an instant or has flash. -/
theorem timingAllowsCast_false_of_prioOk_false (g : Game) (p : PlayerId) (face : CardDef)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none) (requirePriority : Bool := true)
    (h : timingPrioOk g p excludeStackId ignorePending requirePriority = false) :
    g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority = false := by
  cases htc : g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority with
  | false => rfl
  | true =>
    have hok := timingAllowsCast_implies_prioOk g p face excludeStackId ignorePending card?
      requirePriority htc
    exact Bool.noConfusion (h.symm.trans hok)

/-- CR 117.1a / 702.8a: Under default arguments (`excludeStackId = none`, `ignorePending = false`,
`requirePriority = true`), `Game.timingAllowsCast = true` requires `Game.hasPriority g p = true`. -/
theorem timingAllowsCast_implies_hasPriority (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject := none)
    (h : g.timingAllowsCast p face none false card? true = true) :
    g.hasPriority p = true :=
  timingAllowsCast_implies_prioOk g p face none false card? true h

/-- CR 117.1a / 702.8a: Flash does not bypass priority — when `g.hasPriority p = false`,
`Game.timingAllowsCast` returns `false` under default arguments. -/
theorem timingAllowsCast_false_of_no_priority (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject := none)
    (hnoPrio : g.hasPriority p = false) :
    g.timingAllowsCast p face none false card? true = false :=
  timingAllowsCast_false_of_prioOk_false g p face none false card? true hnoPrio

private theorem bool_timing_of_override (p0 a b c d e s : Bool)
    (h : a = false ∨ b = true ∨ c = true ∨ d = true ∨ e = true) :
    (p0 && if (a && !b && !c && !d && !e) = true then s else true) = p0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

private theorem bool_timing_sorcery (p0 a b c d e s : Bool)
    (ha : a = true) (hb : b = false) (hc : c = false) (hd : d = false) (he : e = false)
    (hp : s = true → p0 = true) :
    (p0 && if (a && !b && !c && !d && !e) = true then s else true) = s := by
  subst ha hb hc hd he
  cases hs : s with
  | false => simp
  | true => simp [hp hs]

/-- CR 702.8a: When the stack-zone spell probe `timingProbeSpellObj g p face card?` has flash,
`Game.timingAllowsCast` reduces directly to `timingPrioOk` (bypassing `sorceryOk`). -/
theorem timingAllowsCast_eq_prioOk_of_spell_flash (g : Game) (p : PlayerId) (face : CardDef)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none) (requirePriority : Bool := true)
    (hflash : g.hasFlash (timingProbeSpellObj g p face card?) = true) :
    g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority =
      timingPrioOk g p excludeStackId ignorePending requirePriority := by
  have hkw : KeywordAbility.hasFlash (g.currentKeywords (timingProbeSpellObj g p face card?)) =
      true := hflash
  unfold timingAllowsCast
  dsimp only
  apply bool_timing_of_override
  left
  change (!_ && !_ &&
      !KeywordAbility.hasFlash (g.currentKeywords (timingProbeSpellObj g p face card?)) && !_) =
    false
  rw [hkw]
  simp

/-- CR 702.8a: Under default arguments, when the stack-zone spell probe has flash,
`Game.timingAllowsCast` equals `Game.hasPriority g p`. -/
theorem timingAllowsCast_eq_hasPriority_of_spell_flash (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject := none)
    (hflash : g.hasFlash (timingProbeSpellObj g p face card?) = true) :
    g.timingAllowsCast p face none false card? true = g.hasPriority p :=
  timingAllowsCast_eq_prioOk_of_spell_flash g p face none false card? true hflash

/-- CR 702.8a: When the origin-zone card probe `timingProbeOriginObj g face card` has flash
(flash functioning in hand, graveyard, exile, command, or library), `Game.timingAllowsCast`
reduces directly to `timingPrioOk` (bypassing `sorceryOk`). -/
theorem timingAllowsCast_eq_prioOk_of_origin_flash (g : Game) (p : PlayerId) (face : CardDef)
    (card : GameObject)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (requirePriority : Bool := true)
    (hflash : g.hasFlash (timingProbeOriginObj g face card) = true) :
    g.timingAllowsCast p face excludeStackId ignorePending (some card) requirePriority =
      timingPrioOk g p excludeStackId ignorePending requirePriority := by
  have hkw : KeywordAbility.hasFlash (g.currentKeywords (timingProbeOriginObj g face card)) =
      true := hflash
  unfold timingAllowsCast
  dsimp only
  apply bool_timing_of_override
  left
  change (!_ && !_ && !_ &&
      !KeywordAbility.hasFlash (g.currentKeywords (timingProbeOriginObj g face card))) = false
  rw [hkw]
  simp

/-- CR 702.8a: Under default arguments, when the origin-zone card probe has flash,
`Game.timingAllowsCast` equals `Game.hasPriority g p`. -/
theorem timingAllowsCast_eq_hasPriority_of_origin_flash (g : Game) (p : PlayerId) (face : CardDef)
    (card : GameObject)
    (hflash : g.hasFlash (timingProbeOriginObj g face card) = true) :
    g.timingAllowsCast p face none false (some card) true = g.hasPriority p :=
  timingAllowsCast_eq_prioOk_of_origin_flash g p face card none false true hflash

/-- CR 304.1 / 117.1a: When the evaluated spell face has card type `.instant`,
`Game.timingAllowsCast` reduces directly to `timingPrioOk`. -/
theorem timingAllowsCast_eq_prioOk_of_instant (g : Game) (p : PlayerId) (face : CardDef)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none) (requirePriority : Bool := true)
    (hinst : (g.faceCdaCharacteristics (timingProbeSpellObj g p face card?)
      (timingProbeActualFace g face card?)).1.contains .instant = true) :
    g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority =
      timingPrioOk g p excludeStackId ignorePending requirePriority := by
  unfold timingAllowsCast
  dsimp only
  apply bool_timing_of_override
  left
  change (!(g.faceCdaCharacteristics (timingProbeSpellObj g p face card?)
      (timingProbeActualFace g face card?)).1.contains .instant && !_ && !_ && !_) = false
  rw [hinst]
  simp

/-- CR 304.1 / 117.1a: Under default arguments, an instant spell's `Game.timingAllowsCast`
equals `Game.hasPriority g p`. -/
theorem timingAllowsCast_eq_hasPriority_of_instant (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject := none)
    (hinst : (g.faceCdaCharacteristics (timingProbeSpellObj g p face card?)
      (timingProbeActualFace g face card?)).1.contains .instant = true) :
    g.timingAllowsCast p face none false card? true = g.hasPriority p :=
  timingAllowsCast_eq_prioOk_of_instant g p face none false card? true hinst

/-- CR 702.8a ("You may play this card any time you could cast an instant"): Under identical
game state and priority parameters, a spell with flash on its stack-zone probe has the exact
same `Game.timingAllowsCast` result as any instant spell. -/
theorem timingAllowsCast_spell_flash_eq_instant (g : Game) (p : PlayerId)
    (face instFace : CardDef)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? instCard? : Option GameObject := none) (requirePriority : Bool := true)
    (hflash : g.hasFlash (timingProbeSpellObj g p face card?) = true)
    (hinst : (g.faceCdaCharacteristics (timingProbeSpellObj g p instFace instCard?)
      (timingProbeActualFace g instFace instCard?)).1.contains .instant = true) :
    g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority =
      g.timingAllowsCast p instFace excludeStackId ignorePending instCard? requirePriority := by
  rw [timingAllowsCast_eq_prioOk_of_spell_flash g p face excludeStackId ignorePending card?
        requirePriority hflash,
      timingAllowsCast_eq_prioOk_of_instant g p instFace excludeStackId ignorePending instCard?
        requirePriority hinst]

/-- CR 702.8a ("You may play this card any time you could cast an instant"): Under identical
game state and priority parameters, a card with flash on its origin-zone probe has the exact
same `Game.timingAllowsCast` result as any instant spell. -/
theorem timingAllowsCast_origin_flash_eq_instant (g : Game) (p : PlayerId)
    (face instFace : CardDef) (card : GameObject)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (instCard? : Option GameObject := none) (requirePriority : Bool := true)
    (hflash : g.hasFlash (timingProbeOriginObj g face card) = true)
    (hinst : (g.faceCdaCharacteristics (timingProbeSpellObj g p instFace instCard?)
      (timingProbeActualFace g instFace instCard?)).1.contains .instant = true) :
    g.timingAllowsCast p face excludeStackId ignorePending (some card) requirePriority =
      g.timingAllowsCast p instFace excludeStackId ignorePending instCard? requirePriority := by
  rw [timingAllowsCast_eq_prioOk_of_origin_flash g p face card excludeStackId ignorePending
        requirePriority hflash,
      timingAllowsCast_eq_prioOk_of_instant g p instFace excludeStackId ignorePending instCard?
        requirePriority hinst]

/-- CR 702.8a / 117.1a: Whenever `p` has priority and the spell probe has flash,
`Game.timingAllowsCast` returns `true` — regardless of whose turn it is, what step or phase
the turn is in, or whether the stack is empty. -/
theorem timingAllowsCast_of_spell_flash_and_hasPriority (g : Game) (p : PlayerId)
    (face : CardDef) (card? : Option GameObject := none)
    (hprio : g.hasPriority p = true)
    (hflash : g.hasFlash (timingProbeSpellObj g p face card?) = true) :
    g.timingAllowsCast p face none false card? true = true := by
  rw [timingAllowsCast_eq_hasPriority_of_spell_flash g p face card? hflash, hprio]

/-- CR 702.8a / 117.1a: Whenever `p` has priority and the origin-zone card probe has flash,
`Game.timingAllowsCast` returns `true` — regardless of whose turn it is, what step or phase
the turn is in, or whether the stack is empty. -/
theorem timingAllowsCast_of_origin_flash_and_hasPriority (g : Game) (p : PlayerId)
    (face : CardDef) (card : GameObject)
    (hprio : g.hasPriority p = true)
    (hflash : g.hasFlash (timingProbeOriginObj g face card) = true) :
    g.timingAllowsCast p face none false (some card) true = true := by
  rw [timingAllowsCast_eq_hasPriority_of_origin_flash g p face card hflash, hprio]

/-- CR 702.8a: For play-permission ranking (`requirePriority = false`), spell-zone flash
unconditionally yields `Game.timingAllowsCast = true`. -/
theorem timingAllowsCast_of_requirePriority_false_and_spell_flash (g : Game) (p : PlayerId)
    (face : CardDef) (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none)
    (hflash : g.hasFlash (timingProbeSpellObj g p face card?) = true) :
    g.timingAllowsCast p face excludeStackId ignorePending card? false = true := by
  rw [timingAllowsCast_eq_prioOk_of_spell_flash g p face excludeStackId ignorePending card? false
    hflash]
  rfl

/-- CR 702.8a: For play-permission ranking (`requirePriority = false`), origin-zone flash
unconditionally yields `Game.timingAllowsCast = true`. -/
theorem timingAllowsCast_of_requirePriority_false_and_origin_flash (g : Game) (p : PlayerId)
    (face : CardDef) (card : GameObject)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (hflash : g.hasFlash (timingProbeOriginObj g face card) = true) :
    g.timingAllowsCast p face excludeStackId ignorePending (some card) false = true := by
  rw [timingAllowsCast_eq_prioOk_of_origin_flash g p face card excludeStackId ignorePending false
    hflash]
  rfl

/-- CR 609.4 / 702.8a: An active play permission with `asFlash = true` in `g.playPermissionsFor`
also reduces `Game.timingAllowsCast` directly to `timingPrioOk`. -/
theorem timingAllowsCast_eq_prioOk_of_perm_asFlash (g : Game) (p : PlayerId) (face : CardDef)
    (card : GameObject) (pm : PlayPermission)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (requirePriority : Bool := true)
    (hmem : pm ∈ g.playPermissionsFor p card) (hasf : pm.asFlash = true) :
    g.timingAllowsCast p face excludeStackId ignorePending (some card) requirePriority =
      timingPrioOk g p excludeStackId ignorePending requirePriority := by
  have hany : (g.playPermissionsFor p card).any (·.asFlash) = true := by
    rw [← Array.any_toList, List.any_eq_true]
    exact ⟨pm, Array.mem_toList_iff.mpr hmem, hasf⟩
  unfold timingAllowsCast
  dsimp only
  apply bool_timing_of_override
  right; right; right; right
  rw [hany]
  rfl

/-- CR 609.4 / 702.8a: An active exiled-by-source play permission with `asFlash = true` reduces
`Game.timingAllowsCast` directly to `timingPrioOk`. -/
theorem timingAllowsCast_eq_prioOk_of_exiled_perm_asFlash (g : Game) (p : PlayerId)
    (face : CardDef) (card : GameObject) (pm : PlayPermission)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (requirePriority : Bool := true)
    (hperm : g.exiledBySourcePlayPermission? p card = some pm) (hasf : pm.asFlash = true) :
    g.timingAllowsCast p face excludeStackId ignorePending (some card) requirePriority =
      timingPrioOk g p excludeStackId ignorePending requirePriority := by
  have hany : (g.exiledBySourcePlayPermission? p card).any (·.asFlash) = true := by
    rw [hperm]; exact hasf
  unfold timingAllowsCast
  dsimp only
  apply bool_timing_of_override
  right; right; right; right
  rw [hany]
  exact Bool.or_true _

/-- CR 609.4 / 702.8a: An active `.playerRule p (.nextSpellHasFlash .anyObject) d` continuous
effect reduces `Game.timingAllowsCast` directly to `timingPrioOk`. -/
theorem timingAllowsCast_eq_prioOk_of_nextSpellHasFlash_anyObject (g : Game) (p : PlayerId)
    (face : CardDef) (eid : EffectId) (d : EffectDuration)
    (excludeStackId : Option ObjectId := none) (ignorePending : Bool := false)
    (card? : Option GameObject := none) (requirePriority : Bool := true)
    (hmem : (eid, ContinuousEffectSpec.playerRule p (.nextSpellHasFlash .anyObject) d) ∈
      g.activeEffects)
    (hact : g.durationActive d = true) :
    g.timingAllowsCast p face excludeStackId ignorePending card? requirePriority =
      timingPrioOk g p excludeStackId ignorePending requirePriority := by
  have hpeq : (p == p) = true := by cases p with | mk idx => exact beq_self_eq_true idx
  unfold timingAllowsCast
  dsimp only
  apply bool_timing_of_override
  right; right; right; left
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨(eid, .playerRule p (.nextSpellHasFlash .anyObject) d),
    Array.mem_toList_iff.mpr hmem, ?_⟩
  dsimp only
  rw [hpeq, hact]
  rfl

/-- CR 708.2a / 702.37a: When timing-checking a face-down Morph cast (`morphSpellFace`, whose
`name` is `""`), the stack-zone probe `timingProbeSpellObj` is face-down masked. -/
theorem timingProbeSpellObj_morph_isFaceDownMasked (g : Game) (p : PlayerId)
    (card? : Option GameObject) :
    isFaceDownMasked (timingProbeSpellObj g p morphSpellFace card?) = true := by
  rfl

/-- CR 708.2a / 702.37a / 702.8a: Because `morphSpellFace` produces a face-down masked stack
probe, printed flash is stripped from `baseKeywordsWithCounters` on a face-down Morph cast
(for any non-LKI card). -/
theorem baseKeywordsWithCounters_timingProbeSpellObj_morph_hasFlash_false (g : Game)
    (p : PlayerId) (card? : Option GameObject)
    (hlki : ∀ card, card? = some card → card.isLkiSnapshot = false) :
    KeywordAbility.hasFlash
        (g.baseKeywordsWithCounters (timingProbeSpellObj g p morphSpellFace card?)) = false := by
  apply baseKeywordsWithCounters_faceDown_hasFlash g _ _ (timingProbeSpellObj_morph_isFaceDownMasked g p card?)
  cases card? with
  | none => rfl
  | some card => exact hlki card rfl

/-- CR 702.143a / 406.3 / 702.8a: When casting a named face (`face.name ≠ ""`), even from a
face-down exiled card (such as a foretold card), neither `timingProbeSpellObj` nor
`timingProbeOriginObj` is face-down masked, so the face's printed flash remains visible. -/
theorem timingProbeSpellObj_faceUp_not_faceDownMasked (g : Game) (p : PlayerId)
    (face : CardDef) (card? : Option GameObject) (hname : face.name ≠ "") :
    isFaceDownMasked (timingProbeSpellObj g p face card?) = false := by
  have hbeq : (face.name == "") = false := beq_false_of_ne hname
  unfold isFaceDownMasked timingProbeSpellObj
  simp [hbeq]

/-- CR 702.143a / 406.3 / 702.8a: When casting a named face (`face.name ≠ ""`),
`timingProbeOriginObj` has `faceDown = false`, so `isFaceDownMasked` is `false`. -/
theorem timingProbeOriginObj_faceUp_not_faceDownMasked (g : Game) (face : CardDef)
    (card : GameObject) (hname : face.name ≠ "") :
    isFaceDownMasked (timingProbeOriginObj g face card) = false := by
  have hbeq : (face.name == "") = false := beq_false_of_ne hname
  unfold isFaceDownMasked timingProbeOriginObj
  simp [hbeq]

/-- CR 307.5 / 117.1a / 702.8a: Under default arguments, a non-instant, non-land spell without
flash (on either its stack or origin probe) and without any self/peer/effect/permission
`"as though it had flash"` override is allowed by `Game.timingAllowsCast` if and only if
`Game.asSorcery? g p = true`. -/
theorem timingAllowsCast_eq_asSorcery_of_no_flash (g : Game) (p : PlayerId) (face : CardDef)
    (card? : Option GameObject := none)
    (hnotInst : (g.faceCdaCharacteristics (timingProbeSpellObj g p face card?)
      (timingProbeActualFace g face card?)).1.contains .instant = false)
    (hnotLand : (g.faceCdaCharacteristics (timingProbeSpellObj g p face card?)
      (timingProbeActualFace g face card?)).1.contains .land = false)
    (hnoSpellFlash : g.hasFlash (timingProbeSpellObj g p face card?) = false)
    (hnoOriginFlash : ∀ card, card? = some card →
      g.hasFlash (timingProbeOriginObj g face card) = false)
    (hnoSelf : g.staticAbilities (timingProbeSpellObj g p face card?) = #[])
    (hnoPeer : g.battlefieldAndEmblems = #[])
    (hnoEff : g.activeEffects = #[])
    (hnoPerm : ∀ card, card? = some card →
      ((g.playPermissionsFor p card).any (·.asFlash) ||
        (g.exiledBySourcePlayPermission? p card).any (·.asFlash)) = false) :
    g.timingAllowsCast p face none false card? true = g.asSorcery? p := by
  have hkw : KeywordAbility.hasFlash (g.currentKeywords (timingProbeSpellObj g p face card?)) =
      false := hnoSpellFlash
  cases card? with
  | none =>
    unfold timingAllowsCast
    dsimp only
    apply bool_timing_sorcery
    · change (!(g.faceCdaCharacteristics (timingProbeSpellObj g p face none)
          (timingProbeActualFace g face none)).1.contains .instant &&
        !(g.faceCdaCharacteristics (timingProbeSpellObj g p face none)
          (timingProbeActualFace g face none)).1.contains .land &&
        !KeywordAbility.hasFlash (g.currentKeywords (timingProbeSpellObj g p face none)) &&
        !false) = true
      rw [hnotInst, hnotLand, hkw]
      rfl
    · change (g.staticAbilities (timingProbeSpellObj g p face none)).any _ = false
      rw [hnoSelf, ← Array.any_toList]; rfl
    · rw [hnoPeer, ← Array.any_toList]; rfl
    · rw [hnoEff, ← Array.any_toList]; rfl
    · rfl
    · exact hasPriority_of_asSorcery g p
  | some card =>
    have horig : KeywordAbility.hasFlash (g.currentKeywords (timingProbeOriginObj g face card)) =
        false := hnoOriginFlash card rfl
    have hperm :
        ((g.playPermissionsFor p card).any (·.asFlash) ||
          (g.exiledBySourcePlayPermission? p card).any (·.asFlash)) = false := hnoPerm card rfl
    unfold timingAllowsCast
    dsimp only
    apply bool_timing_sorcery
    · change (!(g.faceCdaCharacteristics (timingProbeSpellObj g p face (some card))
          (timingProbeActualFace g face (some card))).1.contains .instant &&
        !(g.faceCdaCharacteristics (timingProbeSpellObj g p face (some card))
          (timingProbeActualFace g face (some card))).1.contains .land &&
        !KeywordAbility.hasFlash (g.currentKeywords (timingProbeSpellObj g p face (some card))) &&
        !KeywordAbility.hasFlash (g.currentKeywords (timingProbeOriginObj g face card))) = true
      rw [hnotInst, hnotLand, hkw, horig]
      rfl
    · change (g.staticAbilities (timingProbeSpellObj g p face (some card))).any _ = false
      rw [hnoSelf, ← Array.any_toList]; rfl
    · rw [hnoPeer, ← Array.any_toList]; rfl
    · rw [hnoEff, ← Array.any_toList]; rfl
    · exact hperm
    · exact hasPriority_of_asSorcery g p

/-! ### 7. CR 305.2b/305.3/117.1a Land-Play Restrictions, CR 702.62a Suspend & CR 601.3 / 702.61a Cast Locks

Note on CR 702.8a / 701.18b / 305.9: “You may play this card any time you could cast an
instant” includes playing a land with flash on your own turn outside a main phase or with a
nonempty stack when you have priority and a land play remaining (`Game.canPlayLand` currently
checks the card-independent default `asSorcery?` window and does not inspect a card). The
theorems below cover strictly the land-play restrictions that hold even for a land with flash:
off-turn plays (CR 305.3), exhausted land plays (CR 305.2b), and missing priority
(CR 117.1a / 702.8a). -/

private theorem canPlayLand_implies_asSorcery (g : Game) (p : PlayerId)
    (h : g.canPlayLand p = true) :
    g.asSorcery? p = true := by
  unfold canPlayLand at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

private theorem canPlayLand_false_of_not_asSorcery (g : Game) (p : PlayerId)
    (h : g.asSorcery? p = false) :
    g.canPlayLand p = false := by
  unfold canPlayLand
  simp [h]

/-- CR 305.3: A player cannot play a land, for any reason, during another player's turn
(`g.activePlayer ≠ p`), even if the land has flash. -/
theorem canPlayLand_false_of_opponent_turn (g : Game) (p : PlayerId)
    (hne : g.activePlayer ≠ p) :
    g.canPlayLand p = false := by
  have hbeq : (g.activePlayer == p) = false := by
    cases ha : g.activePlayer with
    | mk i =>
      cases hp : p with
      | mk j =>
        have hneIdx : i ≠ j := fun heq => hne (by rw [ha, hp, heq])
        change (i == j) = false
        exact beq_false_of_ne hneIdx
  apply canPlayLand_false_of_not_asSorcery
  unfold asSorcery?
  simp [hbeq]

/-- CR 305.2b: A player cannot play a land, for any reason, if they have no land plays
remaining this turn (`g.landPlaysAllowed p ≤ g.loggedLandsPlayed p`), even if the land has
flash. -/
theorem canPlayLand_false_of_no_land_plays_remaining (g : Game) (p : PlayerId)
    (hlim : g.landPlaysAllowed p ≤ g.loggedLandsPlayed p) :
    g.canPlayLand p = false := by
  have hlt : decide (g.loggedLandsPlayed p < g.landPlaysAllowed p) = false :=
    decide_eq_false (by omega)
  unfold canPlayLand
  simp [hlt]

/-- CR 117.1a / 702.8a: Without priority (`g.hasPriority p = false`), a player could not cast
an instant and cannot play a land. -/
theorem canPlayLand_false_of_no_priority (g : Game) (p : PlayerId)
    (hnoPrio : g.hasPriority p = false) :
    g.canPlayLand p = false := by
  cases h : g.canPlayLand p with
  | false => rfl
  | true =>
    have hp := hasPriority_of_asSorcery g p (canPlayLand_implies_asSorcery g p h)
    exact Bool.noConfusion (hnoPrio.symm.trans hp)

/-- CR 305.3: `Game.playLandWith` rejects playing a land during another player's turn
(`g.activePlayer ≠ p`), even if the land has flash. -/
theorem playLandWith_err_of_opponent_turn (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (id : ObjectId) (hne : g.activePlayer ≠ p) :
    g.playLandWith drain p id = .error "Can't play a land now (CR 116.2a / 305.3)" := by
  unfold playLandWith
  rw [canPlayLand_false_of_opponent_turn g p hne]
  rfl

/-- CR 305.2b: `Game.playLandWith` rejects playing a land when `p` has no land plays remaining
this turn (`g.landPlaysAllowed p ≤ g.loggedLandsPlayed p`), even if the land has flash. -/
theorem playLandWith_err_of_no_land_plays_remaining (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (id : ObjectId) (hlim : g.landPlaysAllowed p ≤ g.loggedLandsPlayed p) :
    g.playLandWith drain p id = .error "Can't play a land now (CR 116.2a / 305.3)" := by
  unfold playLandWith
  rw [canPlayLand_false_of_no_land_plays_remaining g p hlim]
  rfl

/-- CR 117.1a / 702.8a: `Game.playLandWith` rejects playing a land when `p` does not have
priority (`g.hasPriority p = false`). -/
theorem playLandWith_err_of_no_priority (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (id : ObjectId) (hnoPrio : g.hasPriority p = false) :
    g.playLandWith drain p id = .error "Can't play a land now (CR 116.2a / 305.3)" := by
  unfold playLandWith
  rw [canPlayLand_false_of_no_priority g p hnoPrio]
  rfl

/-- Extract `(n, costSpec)` from a `KeywordAbility.suspend` entry (CR 702.62a). -/
def suspendKeywordSpec? : KeywordAbility → Option (Nat × CostSpec)
  | .suspend n cs => some (n, cs)
  | _ => none

/-- CR 702.8a / 702.62a / 116.2f: Suspending a card with Suspend `n costSpec` (with a
non-Phyrexian payable mana cost) and spell-zone flash from hand succeeds via
`Game.suspendCard` whenever `p` has priority and no global casting lock applies — even when
`Game.asSorcery? g p = false` (e.g., on an opponent's turn or with spells on the stack). -/
theorem suspendCard_ok_of_spell_flash_nonPhyrexian (g : Game) (p : PlayerId) (id : ObjectId)
    (o : GameObject) (pl : Player) (n : Nat) (costSpec : CostSpec)
    (pool' : ManaPool) (spentUnits : Array ManaUnit)
    (hprio : g.hasPriority p = true)
    (hcant : g.cantCastSpellsThisTurn p = false)
    (hss : g.splitSecondOnStack = false)
    (hlock : g.combatLocksNonManaAbilities = false)
    (hopp : g.opponentsCantCastOnActiveTurn p = false)
    (hfind : g.findObject? id = some o)
    (hzone : o.zone = .hand p)
    (hdisc : isDiscardableCard o = true)
    (hsusp : (g.currentKeywords o).findSome? suspendKeywordSpec? = some (n, costSpec))
    (hname : g.spellNameForbidden (g.baseCard o).name = false)
    (hflash : g.hasFlash (timingProbeSpellObj g p (g.baseCard o) (some o)) = true)
    (hpl : g.findPlayer? p = some pl)
    (hnoPhyr : costSpec.manaCost.hasPhyrexian = false)
    (hpay : costSpec.manaCost.includesManaPayment = true →
      pl.manaPool.payUnits? costSpec.manaCost (g.withSpendAsAnyColor p {}) =
        some (pool', spentUnits)) :
    (g.suspendCard p id).isOk = true := by
  have hzne : (o.zone != .hand p) = false := by
    rw [hzone]
    unfold bne
    rw [zone_beq_self_flash]
    rfl
  have htim : g.timingAllowsCast p (g.baseCard o) none false (some o) true = true :=
    timingAllowsCast_of_spell_flash_and_hasPriority g p (g.baseCard o) (some o) hprio hflash
  have hcongr : ∀ (f : KeywordAbility → Option (Nat × CostSpec)),
      (∀ k, f k = suspendKeywordSpec? k) →
      (g.currentKeywords o).findSome? f = some (n, costSpec) := by
    intro f hf
    rw [show f = suspendKeywordSpec? from funext hf]
    exact hsusp
  delta suspendCard
  simp only [hprio, hcant, hss, hlock, hopp, hfind, hzne, hdisc,
    Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rw [hcongr _ (fun k => by cases k <;> rfl)]
  simp only [hname, htim, hpl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hinc : costSpec.manaCost.includesManaPayment with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Except.isOk, Except.toBool]
  | true =>
    simp only [↓reduceIte, hnoPhyr, Bool.not_false, hpay hinc, Except.isOk, Except.toBool]

/-- CR 702.8a / 702.62a / 116.2f: Suspending a card with Suspend `n costSpec` (with a
non-Phyrexian payable mana cost) and origin-zone flash in hand succeeds via `Game.suspendCard`
whenever `p` has priority and no global casting lock applies — even when
`Game.asSorcery? g p = false`. -/
theorem suspendCard_ok_of_origin_flash_nonPhyrexian (g : Game) (p : PlayerId) (id : ObjectId)
    (o : GameObject) (pl : Player) (n : Nat) (costSpec : CostSpec)
    (pool' : ManaPool) (spentUnits : Array ManaUnit)
    (hprio : g.hasPriority p = true)
    (hcant : g.cantCastSpellsThisTurn p = false)
    (hss : g.splitSecondOnStack = false)
    (hlock : g.combatLocksNonManaAbilities = false)
    (hopp : g.opponentsCantCastOnActiveTurn p = false)
    (hfind : g.findObject? id = some o)
    (hzone : o.zone = .hand p)
    (hdisc : isDiscardableCard o = true)
    (hsusp : (g.currentKeywords o).findSome? suspendKeywordSpec? = some (n, costSpec))
    (hname : g.spellNameForbidden (g.baseCard o).name = false)
    (hflash : g.hasFlash (timingProbeOriginObj g (g.baseCard o) o) = true)
    (hpl : g.findPlayer? p = some pl)
    (hnoPhyr : costSpec.manaCost.hasPhyrexian = false)
    (hpay : costSpec.manaCost.includesManaPayment = true →
      pl.manaPool.payUnits? costSpec.manaCost (g.withSpendAsAnyColor p {}) =
        some (pool', spentUnits)) :
    (g.suspendCard p id).isOk = true := by
  have hzne : (o.zone != .hand p) = false := by
    rw [hzone]
    unfold bne
    rw [zone_beq_self_flash]
    rfl
  have htim : g.timingAllowsCast p (g.baseCard o) none false (some o) true = true :=
    timingAllowsCast_of_origin_flash_and_hasPriority g p (g.baseCard o) o hprio hflash
  have hcongr : ∀ (f : KeywordAbility → Option (Nat × CostSpec)),
      (∀ k, f k = suspendKeywordSpec? k) →
      (g.currentKeywords o).findSome? f = some (n, costSpec) := by
    intro f hf
    rw [show f = suspendKeywordSpec? from funext hf]
    exact hsusp
  delta suspendCard
  simp only [hprio, hcant, hss, hlock, hopp, hfind, hzne, hdisc,
    Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rw [hcongr _ (fun k => by cases k <;> rfl)]
  simp only [hname, htim, hpl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hinc : costSpec.manaCost.includesManaPayment with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Except.isOk, Except.toBool]
  | true =>
    simp only [↓reduceIte, hnoPhyr, Bool.not_false, hpay hinc, Except.isOk, Except.toBool]

/-- CR 702.8a / 601.3 / 702.61a: Flash ("any time you could cast an instant") does not override
global prohibitions that stop instant spells (`splitSecondOnStack`,
`combatLocksNonManaAbilities`, `opponentsCantCastOnActiveTurn`, `cantCastSpellsThisTurn`, or
`cantCastFromZoneByRule`) in `Game.canCastFrontFace`. -/
theorem canCastFrontFace_false_of_global_cast_lock (g : Game) (p : PlayerId) (o : GameObject)
    (hlock : g.splitSecondOnStack = true ∨
      g.combatLocksNonManaAbilities = true ∨
      g.opponentsCantCastOnActiveTurn p = true ∨
      g.cantCastSpellsThisTurn p = true ∨
      g.cantCastFromZoneByRule p o.zone.kind = true) :
    g.canCastFrontFace p o = false := by
  unfold canCastFrontFace
  dsimp only
  rcases hlock with h | h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · cases (g.baseCard o).isSplitCard <;> simp [h]

/-- CR 702.8a / 601.3 / 702.37a / 702.61a: Global casting prohibitions that stop instants also
reject face-down Morph casting in `Game.canCastMorphFaceDown` regardless of flash. -/
theorem canCastMorphFaceDown_false_of_global_cast_lock (g : Game) (p : PlayerId) (o : GameObject)
    (hlock : g.splitSecondOnStack = true ∨
      g.combatLocksNonManaAbilities = true ∨
      g.opponentsCantCastOnActiveTurn p = true ∨
      g.cantCastSpellsThisTurn p = true ∨
      g.cantCastFromZoneByRule p o.zone.kind = true) :
    g.canCastMorphFaceDown p o = false := by
  unfold canCastMorphFaceDown
  dsimp only
  rcases hlock with h | h | h | h | h <;> simp [h]

/-- CR 702.8a / 601.3 / 702.61a: Global casting prohibitions that stop instants reject
`Game.canCast` (both front-face and Morph face-down) regardless of flash. -/
theorem canCast_false_of_global_cast_lock (g : Game) (p : PlayerId) (o : GameObject)
    (hlock : g.splitSecondOnStack = true ∨
      g.combatLocksNonManaAbilities = true ∨
      g.opponentsCantCastOnActiveTurn p = true ∨
      g.cantCastSpellsThisTurn p = true ∨
      g.cantCastFromZoneByRule p o.zone.kind = true) :
    g.canCast p o = false := by
  unfold canCast
  rw [canCastFrontFace_false_of_global_cast_lock g p o hlock,
    canCastMorphFaceDown_false_of_global_cast_lock g p o hlock]
  rfl

/-- CR 702.8a / 601.3 / 702.61a / 716.3: Global casting prohibitions that stop instants also
reject Adventure casting in `Game.canCastAdventure` regardless of flash. -/
theorem canCastAdventure_false_of_global_cast_lock (g : Game) (p : PlayerId) (o : GameObject)
    (hlock : g.splitSecondOnStack = true ∨
      g.combatLocksNonManaAbilities = true ∨
      g.opponentsCantCastOnActiveTurn p = true ∨
      g.cantCastSpellsThisTurn p = true ∨
      g.cantCastFromZoneByRule p o.zone.kind = true) :
    g.canCastAdventure p o = false := by
  unfold canCastAdventure
  cases (g.baseCard o).adventure with
  | none => rfl
  | some adv =>
    dsimp only
    rcases hlock with h | h | h | h | h <;> simp [h]

/-- CR 702.8a / 601.3: The timing guard inside `Game.validateCastSpellBase` (`timingAllowsCast ||
anyIgnoreTiming || sneakCost.isSome`) is unconditionally satisfied whenever `timingPrioOk`
holds and the spell probe has flash. -/
theorem validateCastSpellBase_timing_clause_of_spell_flash (g : Game) (p : PlayerId)
    (face : CardDef) (card : GameObject) (excludeIdOverride : Option ObjectId)
    (anyIgnoreTiming : Bool) (sneakCost : Option CostSpec)
    (hprio : timingPrioOk g p excludeIdOverride false true = true)
    (hflash : g.hasFlash (timingProbeSpellObj g p face (some card)) = true) :
    (g.timingAllowsCast p face (excludeStackId := excludeIdOverride) (card? := some card) ||
      anyIgnoreTiming || sneakCost.isSome) = true := by
  rw [timingAllowsCast_eq_prioOk_of_spell_flash g p face excludeIdOverride false (some card) true
    hflash, hprio]
  rfl

/-- CR 702.8a / 601.3: The timing guard inside `Game.validateCastSpellBase` is unconditionally
satisfied whenever `timingPrioOk` holds and the origin-zone card probe has flash. -/
theorem validateCastSpellBase_timing_clause_of_origin_flash (g : Game) (p : PlayerId)
    (face : CardDef) (card : GameObject) (excludeIdOverride : Option ObjectId)
    (anyIgnoreTiming : Bool) (sneakCost : Option CostSpec)
    (hprio : timingPrioOk g p excludeIdOverride false true = true)
    (hflash : g.hasFlash (timingProbeOriginObj g face card) = true) :
    (g.timingAllowsCast p face (excludeStackId := excludeIdOverride) (card? := some card) ||
      anyIgnoreTiming || sneakCost.isSome) = true := by
  rw [timingAllowsCast_eq_prioOk_of_origin_flash g p face card excludeIdOverride false true
    hflash, hprio]
  rfl

end Game
end Mtg.Engine
