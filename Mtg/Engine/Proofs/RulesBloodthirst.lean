import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Deck
import Mtg.Engine.Game.EtbReplacements
import Mtg.Engine.Proofs.RulesBloodthirstLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.54 Bloodthirst Rendering, Counter-Total, ETB Replacement, Layer-7, SBA & Cleanup Proofs (`Mtg.Engine.Proofs.RulesBloodthirst`)

Re-exports `Mtg.Engine.Proofs.RulesBloodthirstLayer6` (CR 702.54a–c AST / parsing / tag matching /
empty expansion / CR 400.7a–b stack-transfer classification / Layer-3 text-change invariance,
CR 702.54c / CR 113.2c cumulativity across fixed, dynamic, and mixed instances, CR 122.1b absence
of bloodthirst keyword counters, CR 113.6 / 113.6h / 614.12 zone scope, CR 613.1f / 708.2a Layer-6
/ LKI / face-down / snapshot consistency, CR 102.2–3 / 119.2–3,8 / 120.3,8 / 702.90b / 800.4i / 810.9
opponent-damage tracking in `GameEvent.damageDealtToPlayersThisTurn` and
`Game.opponentDamageDealtThisTurn`, CR 616.1e/g replacement tiering and commutation,
`Status.withCounterBag`, and CR 704.5q counter annihilation) and proves the complete runtime
CR 702.54a–c semantics (`Card/CostManaPrint.lean`, `Deck.lean`, `Game/EtbReplacements.lean`,
`Game/Layers/Layer7.lean`, `Game/State/PermanentReducers.lean`):

- **CR 702.54a–b / CR 903.4 (Canonical Oracle Rendering & Commander Color Identity)**:
  - `KeywordAbility.isInlineKeyword` is `false` for `Bloodthirst N` and `true` for `Bloodthirst X`;
    `ToOracle.toOracle` renders `"bloodthirst N"` / `"Bloodthirst N"` and `"bloodthirst X"` /
    `"Bloodthirst X"`; and `keywordColors` returns `ColorSet.empty` for both variants.
- **CR 702.54a–c / CR 113.2c / CR 612.2 (Closed-Form `bloodthirstCounterTotal` Arithmetic)**:
  - Exact closed form: `0` when `oppDmg = 0`, and
    `(KeywordAbility.bloodthirstValues kws).foldl (· + ·) 0 + KeywordAbility.bloodthirstXCount kws * oppDmg`
    when `oppDmg > 0`.
  - Specializations for fixed `Bloodthirst N` (independent of `oppDmg` once `oppDmg > 0`, and `0`
    for `Bloodthirst 0`), dynamic `Bloodthirst X` (`= oppDmg`), multi-instance fixed/dynamic/mixed
    cumulativity, additivity across `++` and `KeywordAbility.merge`, Layer-3 text-change invariance,
    zero on non-Bloodthirst arrays, and exact positivity iff.
- **CR 400.7a–b / CR 613.7a–b (`mkEtbStackKeywordBoard` Stack-to-Battlefield Lookahead)**:
  - Identity when `originStackId? = none`, invariance of `objects` / `players` / `events` /
    `turnNumber`, exact transfer of an active `.whileInZone stackId .stack` Bloodthirst grant
    onto `cur.id` as `.indefinite` while preserving its original creation timestamp (CR 400.7a /
    613.7b), and exact transfer of an active static `.grantKeywords` spell grant onto `cur.id`
    while preserving the granting permanent's original timestamp (CR 400.7b / 613.7a).
- **CR 702.54a–c / CR 122.6 / CR 614.1c / CR 614.12 / CR 616.1e / CR 708.2a
  (`bloodthirstEtbReplacementSpec?` & `collectEtbSelfCountersAndCopy`)**:
  - Exact `some`/`none` iff characterization of `bloodthirstEtbReplacementSpec?`: emits `none`
    whenever `oppDmg = 0` or `bloodthirstTotal = 0` (including `Bloodthirst 0` and ungranted
    face-down permanents per CR 708.2a, honoring CR 122.6's no-`"one or more"` guard), and emits
    `some` with `id = { kind := .entersWithBloodthirstCounters, object := some cur.id }`,
    `kind = .entersWithCountersSelf cur.id .plusOnePlusOne bloodthirstTotal`, and
    `affectedPlayer = ctrl` whenever `oppDmg > 0` and `bloodthirstTotal > 0`.
  - Direct end-to-end inclusion/absence theorems on `collectEtbSelfCountersAndCopy` for both
    face-down and face-up permanents.
- **CR 616.1e / CR 616.1g / CR 101.2 / CR 122.6 (`applyEtbCandidateTapAndCounters`,
  `applyEtbCandidate`, & `replaceCountersPutChoice`)**:
  - Applying the Bloodthirst ETB spec adds `bloodthirstTotal` `.plusOnePlusOne` counters to
    `st.rawCounters` while leaving `st.cur` and all non-`+1/+1` counters untouched, returning no
    extra applied IDs and `stop = false`, and wrapping `curCause` in `applyEtbCandidate`.
  - CR 616.1g `replaceCountersPutChoice`: returns `0` on `n = 0` (CR 122.6) or when
    `cantHaveCountersPutOn target .plusOnePlusOne = true` (*Solemnity*, CR 101.2), preserves `n`
    unchanged on a modifier-free board, and applies a single additive (*Hardened Scales* /
    *Doc Samson*) or multiplicative (*Doubling Season*) `.modifyCountersPut` effect once to the
    combined Bloodthirst counter count (`n * mult + add`).
- **CR 613.4c–d / CR 704.5f / CR 514.2 (Layer 7c–7d P/T, `0/0` Survival, & Cleanup Persistence)**:
  - Bloodthirst `+1/+1` counters contribute `+n/+n` in Layer 7c BEFORE Layer 7d P/T switching
    (`snapshotPT_bloodthirst_layer7c_7d`); a `0/0` creature entering with `n ≥ 1` Bloodthirst
    counters has `power ≥ 1` and `toughness ≥ 1` (surviving CR 704.5f); and cleanup continuous
    effect expiration / permanent designation clearing leaves Bloodthirst `+1/+1` counters
    unchanged across turns (CR 514.2).
-/

namespace Mtg.Engine

/-! ### 1. CR 702.54a–b / CR 903.4 — Canonical Oracle Rendering & Commander Color Identity -/

namespace KeywordAbility

/-- CR 702.54a: Fixed `Bloodthirst N` prints as a standalone parameterized keyword line
(`isInlineKeyword = false`). -/
theorem isInlineKeyword_bloodthirst (n : Nat) :
    (Keyword.bloodthirst n).isInlineKeyword = false := rfl

/-- CR 702.54b: Parameter-free `Bloodthirst X` prints inline (`isInlineKeyword = true`). -/
theorem isInlineKeyword_bloodthirstX :
    Keyword.bloodthirstX.isInlineKeyword = true := rfl

/-- CR 702.54a: Canonical lowercase Oracle rendering of `Keyword.bloodthirst n`. -/
theorem toOracleStr_bloodthirst_lower (n : Nat) :
    KeywordAbility.toOracleStr { capitalize := false } (Keyword.bloodthirst n) =
      s!"bloodthirst {n}" := by
  simp [KeywordAbility.toOracleStr, Keyword.bloodthirst, CountedKeyword.oracleName]
  rfl

/-- CR 702.54a: Canonical capitalized Oracle rendering of `Keyword.bloodthirst n`. -/
theorem toOracleStr_bloodthirst_title (n : Nat) :
    KeywordAbility.toOracleStr { capitalize := true } (Keyword.bloodthirst n) =
      s!"Bloodthirst {n}" := by
  have h1 : KeywordAbility.toOracleStr { capitalize := true } (Keyword.bloodthirst n) =
      capitalizeAscii ("bloodthirst " ++ toString n) := rfl
  have h2 : s!"Bloodthirst {n}" = "Bloodthirst " ++ toString n := rfl
  rw [h1, h2]
  unfold capitalizeAscii
  rw [String.toList_append]
  have hpre : "bloodthirst ".toList = ['b', 'l', 'o', 'o', 'd', 't', 'h', 'i', 'r', 's', 't', ' '] := by
    decide
  rw [hpre]
  simp only [List.cons_append]
  have hupper : 'b'.toUpper = 'B' := by decide
  rw [hupper]
  apply String.toList_inj.mp
  rw [String.toList_ofList, String.toList_append]
  have hpre2 : "Bloodthirst ".toList = ['B', 'l', 'o', 'o', 'd', 't', 'h', 'i', 'r', 's', 't', ' '] := by
    decide
  rw [hpre2]
  rfl

/-- CR 702.54b: Canonical lowercase Oracle rendering of `Keyword.bloodthirstX`. -/
theorem toOracleStr_bloodthirstX_lower :
    KeywordAbility.toOracleStr { capitalize := false } Keyword.bloodthirstX =
      "bloodthirst X" := rfl

/-- CR 702.54b: Canonical capitalized Oracle rendering of `Keyword.bloodthirstX`. -/
theorem toOracleStr_bloodthirstX_title :
    KeywordAbility.toOracleStr { capitalize := true } Keyword.bloodthirstX =
      "Bloodthirst X" := by
  decide

end KeywordAbility

/-- CR 903.4 / 702.54a: `Bloodthirst N` contributes no colors to Commander color identity. -/
theorem keywordColors_bloodthirst (n : Nat) :
    keywordColors (Keyword.bloodthirst n) = ColorSet.empty := rfl

/-- CR 903.4 / 702.54b: `Bloodthirst X` contributes no colors to Commander color identity. -/
theorem keywordColors_bloodthirstX :
    keywordColors Keyword.bloodthirstX = ColorSet.empty := rfl

/-! ### 2. CR 702.54a–c / CR 113.2c / CR 612.2 — Closed-Form `bloodthirstCounterTotal` Arithmetic -/

namespace Game

private def bloodthirstKwContribution (oppDmg : Nat) : KeywordAbility → Nat
  | .counted .bloodthirst n => n
  | .simple (.mechanic .bloodthirstX) => oppDmg
  | _ => 0

private theorem list_foldl_add_shift_nat (l : List Nat) (init : Nat) :
    l.foldl (· + ·) init = init + l.foldl (· + ·) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + x), ih x, Nat.add_assoc]

private theorem list_foldl_countSimple_shift_bt (l : List KeywordAbility) (init : Nat) :
    l.foldl (fun n k => if k == Keyword.bloodthirstX then n + 1 else n) init =
      init + l.foldl (fun n k => if k == Keyword.bloodthirstX then n + 1 else n) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    cases (x == Keyword.bloodthirstX)
    · exact ih init
    · simp only [↓reduceIte]
      rw [ih (init + 1), ih 1, Nat.add_assoc]

/-- CR 702.54a–b: When no opponent was dealt damage this turn (`oppDmg = 0`), Bloodthirst
contributes `0` `+1/+1` counters regardless of keywords. -/
theorem bloodthirstCounterTotal_zero_dmg (kws : Array KeywordAbility) :
    bloodthirstCounterTotal kws 0 = 0 := rfl

/-- CR 702.54a–b: An empty keyword array contributes `0` Bloodthirst counters. -/
theorem bloodthirstCounterTotal_empty (oppDmg : Nat) :
    bloodthirstCounterTotal #[] oppDmg = 0 := by
  unfold bloodthirstCounterTotal
  split <;> rfl

/-- CR 702.54a–c: Exact closed-form evaluation of `bloodthirstCounterTotal` whenever `oppDmg > 0`:
equals the sum of all fixed `Bloodthirst N` values plus `bloodthirstXCount * oppDmg`. -/
theorem bloodthirstCounterTotal_eq_closed_form (kws : Array KeywordAbility) {oppDmg : Nat}
    (hpos : oppDmg > 0) :
    bloodthirstCounterTotal kws oppDmg =
      (KeywordAbility.bloodthirstValues kws).foldl (· + ·) 0 +
        KeywordAbility.bloodthirstXCount kws * oppDmg := by
  unfold bloodthirstCounterTotal
  have hne : (oppDmg == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.bloodthirstValues_eq_countedValues,
    KeywordAbility.bloodthirstXCount_eq_countSimple]
  unfold KeywordAbility.countSimple KeywordAbility.countedValues
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_filterMap]
  have hgo : ∀ (l : List KeywordAbility),
      l.foldl (fun acc kw => acc + bloodthirstKwContribution oppDmg kw) 0 =
        (l.filterMap (KeywordAbility.countedVal? .bloodthirst)).foldl (· + ·) 0 +
          l.foldl (fun n k => if k == Keyword.bloodthirstX then n + 1 else n) 0 * oppDmg := by
    intro l
    induction l with
    | nil => simp
    | cons kw rest ih =>
      simp only [List.foldl_cons, List.filterMap_cons, Nat.zero_add]
      have hshift :
          rest.foldl (fun acc x => acc + bloodthirstKwContribution oppDmg x)
            (bloodthirstKwContribution oppDmg kw) =
          bloodthirstKwContribution oppDmg kw +
            rest.foldl (fun acc x => acc + bloodthirstKwContribution oppDmg x) 0 := by
        have hstep : ∀ (xs : List KeywordAbility) (s : Nat),
            xs.foldl (fun acc x => acc + bloodthirstKwContribution oppDmg x) s =
              s + xs.foldl (fun acc x => acc + bloodthirstKwContribution oppDmg x) 0 := by
          intro xs
          induction xs with
          | nil => intro s; simp
          | cons z zs ihz =>
            intro s
            simp only [List.foldl_cons, Nat.zero_add]
            rw [ihz (s + bloodthirstKwContribution oppDmg z),
              ihz (bloodthirstKwContribution oppDmg z), Nat.add_assoc]
        exact hstep rest (bloodthirstKwContribution oppDmg kw)
      rw [hshift, ih]
      by_cases hbx : kw = Keyword.bloodthirstX
      · subst hbx
        have hcb : bloodthirstKwContribution oppDmg Keyword.bloodthirstX = oppDmg := rfl
        have hval : KeywordAbility.countedVal? .bloodthirst Keyword.bloodthirstX = none := rfl
        have hbeq : (Keyword.bloodthirstX == Keyword.bloodthirstX) = true := rfl
        simp only [hcb, hval, hbeq, ↓reduceIte]
        rw [list_foldl_countSimple_shift_bt rest 1, Nat.add_mul, Nat.one_mul]
        omega
      · have hbeq : (kw == Keyword.bloodthirstX) = false :=
          Bool.eq_false_iff.mpr fun hc => hbx ((keyword_beq_simple_iff kw (.mechanic .bloodthirstX)).mp hc)
        cases kw with
        | counted ck n =>
          cases ck with
          | bloodthirst =>
            have hval : KeywordAbility.countedVal? .bloodthirst (.counted .bloodthirst n) = some n := rfl
            simp only [bloodthirstKwContribution, hval, hbeq, Bool.false_eq_true, ↓reduceIte,
              List.foldl_cons, Nat.zero_add]
            rw [list_foldl_add_shift_nat _ n]
            omega
          | _ =>
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact Nat.zero_add _
        | simple sk =>
          cases sk with
          | mechanic mk =>
            cases mk with
            | bloodthirstX => exact absurd rfl hbx
            | _ =>
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              exact Nat.zero_add _
          | _ =>
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact Nat.zero_add _
        | _ =>
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          exact Nat.zero_add _
  refine Eq.trans ?_ (hgo kws.toList)
  apply congrArg (fun f => List.foldl f 0 kws.toList)
  funext acc kw
  cases kw with
  | counted ck n => cases ck <;> rfl
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> rfl
    | _ => rfl
  | _ => rfl

/-- CR 702.54a: A single `Bloodthirst n` contributes `0` when `oppDmg = 0` and fixed `n`
(independent of the damage amount) whenever `oppDmg > 0`. In particular, `Bloodthirst 0` always
contributes `0`. -/
theorem bloodthirstCounterTotal_singleton_fixed (n oppDmg : Nat) :
    bloodthirstCounterTotal #[Keyword.bloodthirst n] oppDmg =
      if oppDmg = 0 then 0 else n := by
  by_cases h0 : oppDmg = 0
  · subst h0; rfl
  · have hpos : oppDmg > 0 := Nat.pos_of_ne_zero h0
    have hne : (Keyword.bloodthirst n == Keyword.bloodthirstX) = false := rfl
    rw [bloodthirstCounterTotal_eq_closed_form _ hpos]
    have hx : KeywordAbility.bloodthirstXCount #[Keyword.bloodthirst n] = 0 := by
      rw [KeywordAbility.bloodthirstXCount_eq_countSimple]
      unfold KeywordAbility.countSimple
      rw [← Array.foldl_toList]
      simp only [List.foldl_cons, List.foldl_nil]
      change (if (Keyword.bloodthirst n == Keyword.bloodthirstX) = true then 0 + 1 else 0) = 0
      simp [hne]
    rw [hx]
    simp [h0, KeywordAbility.bloodthirstValues, Keyword.bloodthirst]

/-- CR 702.54b: A single `Bloodthirst X` contributes `oppDmg` (which is `0` when `oppDmg = 0` and
equals total opponent damage this turn when `oppDmg > 0`). -/
theorem bloodthirstCounterTotal_singleton_X (oppDmg : Nat) :
    bloodthirstCounterTotal #[Keyword.bloodthirstX] oppDmg = oppDmg := by
  by_cases h0 : oppDmg = 0
  · subst h0; rfl
  · have hpos : oppDmg > 0 := Nat.pos_of_ne_zero h0
    rw [bloodthirstCounterTotal_eq_closed_form _ hpos]
    have hv : KeywordAbility.bloodthirstValues #[Keyword.bloodthirstX] = #[] := by decide
    have hx : KeywordAbility.bloodthirstXCount #[Keyword.bloodthirstX] = 1 := by decide
    rw [hv, hx]
    simp

/-- CR 702.54c: Two fixed `Bloodthirst` instances apply separately, contributing `m + n` counters
whenever `oppDmg > 0`. -/
theorem bloodthirstCounterTotal_pair_fixed (m n : Nat) {oppDmg : Nat} (hpos : oppDmg > 0) :
    bloodthirstCounterTotal #[Keyword.bloodthirst m, Keyword.bloodthirst n] oppDmg = m + n := by
  rw [bloodthirstCounterTotal_eq_closed_form _ hpos]
  have hnem : (Keyword.bloodthirst m == Keyword.bloodthirstX) = false := rfl
  have hnen : (Keyword.bloodthirst n == Keyword.bloodthirstX) = false := rfl
  have hx : KeywordAbility.bloodthirstXCount #[Keyword.bloodthirst m, Keyword.bloodthirst n] = 0 := by
    rw [KeywordAbility.bloodthirstXCount_eq_countSimple]
    unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
    change (if (Keyword.bloodthirst n == Keyword.bloodthirstX) = true then
      (if (Keyword.bloodthirst m == Keyword.bloodthirstX) = true then 0 + 1 else 0) + 1
      else (if (Keyword.bloodthirst m == Keyword.bloodthirstX) = true then 0 + 1 else 0)) = 0
    simp [hnem, hnen]
  rw [hx]
  simp [KeywordAbility.bloodthirstValues, Keyword.bloodthirst]

/-- CR 702.54b–c: Two `Bloodthirst X` instances apply separately, contributing `2 * oppDmg` counters. -/
theorem bloodthirstCounterTotal_pair_X (oppDmg : Nat) :
    bloodthirstCounterTotal #[Keyword.bloodthirstX, Keyword.bloodthirstX] oppDmg = 2 * oppDmg := by
  by_cases h0 : oppDmg = 0
  · subst h0; rfl
  · have hpos : oppDmg > 0 := Nat.pos_of_ne_zero h0
    rw [bloodthirstCounterTotal_eq_closed_form _ hpos]
    have hv : KeywordAbility.bloodthirstValues #[Keyword.bloodthirstX, Keyword.bloodthirstX] = #[] := by
      decide
    have hx : KeywordAbility.bloodthirstXCount #[Keyword.bloodthirstX, Keyword.bloodthirstX] = 2 := by
      decide
    rw [hv, hx]
    simp

/-- CR 702.54a–c: Mixed `Bloodthirst n` and `Bloodthirst X` apply separately, contributing
`n + oppDmg` counters whenever `oppDmg > 0`. -/
theorem bloodthirstCounterTotal_mixed (n : Nat) {oppDmg : Nat} (hpos : oppDmg > 0) :
    bloodthirstCounterTotal #[Keyword.bloodthirst n, Keyword.bloodthirstX] oppDmg = n + oppDmg := by
  rw [bloodthirstCounterTotal_eq_closed_form _ hpos]
  have hnen : (Keyword.bloodthirst n == Keyword.bloodthirstX) = false := rfl
  have hbx : (Keyword.bloodthirstX == Keyword.bloodthirstX) = true := rfl
  have hx : KeywordAbility.bloodthirstXCount #[Keyword.bloodthirst n, Keyword.bloodthirstX] = 1 := by
    rw [KeywordAbility.bloodthirstXCount_eq_countSimple]
    unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
    change (if (Keyword.bloodthirstX == Keyword.bloodthirstX) = true then
      (if (Keyword.bloodthirst n == Keyword.bloodthirstX) = true then 0 + 1 else 0) + 1
      else (if (Keyword.bloodthirst n == Keyword.bloodthirstX) = true then 0 + 1 else 0)) = 1
    simp [hnen, hbx]
  rw [hx]
  simp [KeywordAbility.bloodthirstValues, Keyword.bloodthirst, Keyword.bloodthirstX]

/-- CR 702.54c: `bloodthirstCounterTotal` is additive over array concatenation `a ++ b`. -/
theorem bloodthirstCounterTotal_append (a b : Array KeywordAbility) (oppDmg : Nat) :
    bloodthirstCounterTotal (a ++ b) oppDmg =
      bloodthirstCounterTotal a oppDmg + bloodthirstCounterTotal b oppDmg := by
  by_cases h0 : oppDmg = 0
  · subst h0; simp [bloodthirstCounterTotal]
  · have hpos : oppDmg > 0 := Nat.pos_of_ne_zero h0
    have hvalApp : KeywordAbility.countedValues .bloodthirst (a ++ b) =
        KeywordAbility.countedValues .bloodthirst a ++ KeywordAbility.countedValues .bloodthirst b := by
      apply Array.ext'
      unfold KeywordAbility.countedValues
      rw [Array.toList_filterMap, Array.toList_append, Array.toList_append,
        Array.toList_filterMap, Array.toList_filterMap, List.filterMap_append]
    rw [bloodthirstCounterTotal_eq_closed_form _ hpos,
      bloodthirstCounterTotal_eq_closed_form _ hpos,
      bloodthirstCounterTotal_eq_closed_form _ hpos,
      KeywordAbility.bloodthirstValues_eq_countedValues,
      KeywordAbility.bloodthirstValues_eq_countedValues,
      KeywordAbility.bloodthirstValues_eq_countedValues,
      hvalApp,
      KeywordAbility.bloodthirstXCount_eq_countSimple,
      KeywordAbility.bloodthirstXCount_eq_countSimple,
      KeywordAbility.bloodthirstXCount_eq_countSimple,
      KeywordAbility.countSimple_append]
    rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
      Array.toList_append, List.foldl_append, list_foldl_add_shift_nat, Nat.add_mul]
    omega

/-- CR 702.54c / CR 113.2c: `bloodthirstCounterTotal` is additive across `KeywordAbility.merge`. -/
theorem bloodthirstCounterTotal_merge (a b : Array KeywordAbility) (oppDmg : Nat) :
    bloodthirstCounterTotal (KeywordAbility.merge a b) oppDmg =
      bloodthirstCounterTotal a oppDmg + bloodthirstCounterTotal b oppDmg := by
  by_cases h0 : oppDmg = 0
  · subst h0; simp [bloodthirstCounterTotal]
  · have hpos : oppDmg > 0 := Nat.pos_of_ne_zero h0
    rw [bloodthirstCounterTotal_eq_closed_form _ hpos,
      bloodthirstCounterTotal_eq_closed_form _ hpos,
      bloodthirstCounterTotal_eq_closed_form _ hpos,
      KeywordAbility.bloodthirstValues_merge,
      KeywordAbility.bloodthirstXCount_merge]
    rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
      Array.toList_append, List.foldl_append, list_foldl_add_shift_nat, Nat.add_mul]
    omega

/-- CR 612.2 / 613.1c / 702.54a–c: Layer-3 text changes preserve `bloodthirstCounterTotal`. -/
theorem bloodthirstCounterTotal_applyTextChanges (tcs : Array TextChange)
    (kws : Array KeywordAbility) (oppDmg : Nat) :
    bloodthirstCounterTotal (HasTextChange.applyTextChanges tcs kws) oppDmg =
      bloodthirstCounterTotal kws oppDmg := by
  by_cases h0 : oppDmg = 0
  · subst h0; simp [bloodthirstCounterTotal]
  · have hpos : oppDmg > 0 := Nat.pos_of_ne_zero h0
    rw [bloodthirstCounterTotal_eq_closed_form _ hpos,
      bloodthirstCounterTotal_eq_closed_form _ hpos,
      KeywordAbility.bloodthirstValues_applyTextChanges,
      KeywordAbility.bloodthirstXCount_applyTextChanges]

/-- CR 702.54a–b: If `kws` contains no Bloodthirst ability (`hasBloodthirst = false`),
`bloodthirstCounterTotal kws oppDmg = 0`. -/
theorem bloodthirstCounterTotal_eq_zero_of_not_hasBloodthirst (kws : Array KeywordAbility)
    (oppDmg : Nat) (hno : KeywordAbility.hasBloodthirst kws = false) :
    bloodthirstCounterTotal kws oppDmg = 0 := by
  by_cases h0 : oppDmg = 0
  · subst h0; rfl
  · have hpos : oppDmg > 0 := Nat.pos_of_ne_zero h0
    rw [KeywordAbility.hasBloodthirst_eq_or, Bool.or_eq_false_iff] at hno
    have hcntZero : KeywordAbility.countedCount .bloodthirst kws = 0 := by
      cases hcnt : KeywordAbility.countedCount .bloodthirst kws with
      | zero => rfl
      | succ m =>
        have hp : KeywordAbility.countedCount .bloodthirst kws > 0 := by omega
        have ht := (KeywordAbility.countedCount_pos_iff .bloodthirst kws).mp hp
        rw [hno.1] at ht
        exact Bool.noConfusion ht
    have hvalEmpty : KeywordAbility.bloodthirstValues kws = #[] := by
      have hsz : (KeywordAbility.bloodthirstValues kws).size = 0 := by
        rw [KeywordAbility.bloodthirstValues_eq_countedValues,
          ← KeywordAbility.countedCount_eq_countedValues_size]
        exact hcntZero
      exact Array.eq_empty_of_size_eq_zero hsz
    have hxZero : KeywordAbility.bloodthirstXCount kws = 0 :=
      KeywordAbility.countSimple_eq_zero_of_not_hasSimple (.mechanic .bloodthirstX) hno.2
    rw [bloodthirstCounterTotal_eq_closed_form _ hpos, hvalEmpty, hxZero]
    simp

/-- CR 702.54a–c / CR 122.6: Exact positivity characterization of `bloodthirstCounterTotal`:
positive iff `oppDmg > 0` AND either some fixed `Bloodthirst N` instance has `N > 0` or at least
one `Bloodthirst X` instance is present. -/
theorem bloodthirstCounterTotal_pos_iff (kws : Array KeywordAbility) (oppDmg : Nat) :
    bloodthirstCounterTotal kws oppDmg > 0 ↔
      oppDmg > 0 ∧
        ((∃ n ∈ KeywordAbility.bloodthirstValues kws, n > 0) ∨
          KeywordAbility.bloodthirstXCount kws > 0) := by
  by_cases h0 : oppDmg = 0
  · subst h0; simp [bloodthirstCounterTotal]
  · have hpos : oppDmg > 0 := Nat.pos_of_ne_zero h0
    rw [bloodthirstCounterTotal_eq_closed_form _ hpos]
    have hsumPos : ∀ (l : List Nat), l.foldl (· + ·) 0 > 0 ↔ ∃ n ∈ l, n > 0 := by
      intro l
      induction l with
      | nil => simp
      | cons x rest ih =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [list_foldl_add_shift_nat rest x]
        constructor
        · intro h
          by_cases hx : x > 0
          · exact ⟨x, List.mem_cons_self, hx⟩
          · have hr : rest.foldl (· + ·) 0 > 0 := by omega
            obtain ⟨n, hn, hnp⟩ := ih.mp hr
            exact ⟨n, List.mem_cons_of_mem _ hn, hnp⟩
        · rintro ⟨n, hn, hnp⟩
          cases hn with
          | head => omega
          | tail _ hm =>
            have hr := ih.mpr ⟨n, hm, hnp⟩
            omega
    have hsumPosArr : (KeywordAbility.bloodthirstValues kws).foldl (· + ·) 0 > 0 ↔
        ∃ n ∈ KeywordAbility.bloodthirstValues kws, n > 0 := by
      rw [← Array.foldl_toList, hsumPos]
      constructor
      · rintro ⟨n, hn, hp⟩; exact ⟨n, Array.mem_toList_iff.mp hn, hp⟩
      · rintro ⟨n, hn, hp⟩; exact ⟨n, Array.mem_toList_iff.mpr hn, hp⟩
    constructor
    · intro htot
      refine ⟨hpos, ?_⟩
      by_cases hx : KeywordAbility.bloodthirstXCount kws > 0
      · exact Or.inr hx
      · have hx0 : KeywordAbility.bloodthirstXCount kws = 0 := by omega
        rw [hx0, Nat.zero_mul, Nat.add_zero] at htot
        exact Or.inl (hsumPosArr.mp htot)
    · rintro ⟨_, hdisj⟩
      rcases hdisj with hN | hX
      · have hs := hsumPosArr.mpr hN; omega
      · have hm : KeywordAbility.bloodthirstXCount kws * oppDmg > 0 := Nat.mul_pos hX hpos
        omega

/-! ### Local Lawful / Reflexive `BEq` Instances for Runtime Replacement Proofs -/

private local instance instLawfulBEqPlayerIdBt : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

private local instance instLawfulBEqObjectIdBt : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instReflBEqEffectIdBt : ReflBEq EffectId where
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instReflBEqCounterKindBt : ReflBEq CounterKind where
  rfl {a} := by
    change (a.ctorIdx == a.ctorIdx) = true
    exact Nat.beq_refl a.ctorIdx

private local instance instReflBEqColorBt : ReflBEq Color where
  rfl {a} := by cases a <;> rfl

private local instance instReflBEqCardTypeBt : ReflBEq CardType where
  rfl {a} := Nat.beq_refl a.ctorIdx

private local instance instReflBEqCardSubtypeBt : ReflBEq CardSubtype where
  rfl {a} := by cases a with | mk i => exact beq_self_eq_true i

private local instance instReflBEqAttackTargetBt : ReflBEq AttackTarget where
  rfl {a} := by
    change instBEqAttackTarget.beq a a = true
    cases a <;> unfold instBEqAttackTarget.beq <;> simp

private local instance instReflBEqReplacementEffectKindBt : ReflBEq ReplacementEffectKind where
  rfl {a} := by
    change instBEqReplacementEffectKind.beq a a = true
    cases a <;> first | rfl | (unfold instBEqReplacementEffectKind.beq; dsimp only [ReplacementEffectKind.ctorIdx]; simp)

private local instance instReflBEqReplacementIdBt : ReflBEq ReplacementId where
  rfl {a} := by
    change instBEqReplacementId.beq a a = true
    cases a
    unfold instBEqReplacementId.beq
    simp

/-! ### 3. CR 400.7a–b / CR 613.7a–b — `mkEtbStackKeywordBoard` Stack-to-Battlefield Lookahead -/

/-- CR 400.7a–b: When `originStackId? = none` (non-cast entry such as reanimate, blink, token, or
put onto battlefield), `mkEtbStackKeywordBoard` returns `board` unchanged. -/
theorem mkEtbStackKeywordBoard_none (g board : Game) (cur : GameObject)
    (kwPred : KeywordAbility → Bool) :
    mkEtbStackKeywordBoard g board cur none kwPred = board := rfl

/-- CR 400.7a–b: `mkEtbStackKeywordBoard` modifies only `board.activeEffects`, preserving
`objects`, `players`, `events`, and `turnNumber`. -/
theorem mkEtbStackKeywordBoard_preserves_board_fields (g board : Game) (cur : GameObject)
    (originStackId? : Option ObjectId) (kwPred : KeywordAbility → Bool) :
    let b' := mkEtbStackKeywordBoard g board cur originStackId? kwPred
    b'.objects = board.objects ∧ b'.players = board.players ∧
    b'.events = board.events ∧ b'.turnNumber = board.turnNumber := by
  cases originStackId? with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some sid =>
    unfold mkEtbStackKeywordBoard
    dsimp only
    have hite : ∀ (c : Bool) (effs : Array (EffectId × ContinuousEffectSpec)),
        let b' := if c then board else { board with activeEffects := effs }
        b'.objects = board.objects ∧ b'.players = board.players ∧
        b'.events = board.events ∧ b'.turnNumber = board.turnNumber :=
      fun c _ => by cases c <;> exact ⟨rfl, rfl, rfl, rfl⟩
    exact hite _ _

/-- CR 400.7a / CR 613.7b / CR 702.54a–b: When a live stack spell `stackObj` (`id = stackId`) has
an active `.whileInZone stackId .stack` Layer-6 grant carrying Bloodthirst in `g.activeEffects`
(e.g. *Bloodlord of Vaasgoth*) and no non-`gainAsYouCast` static spell Bloodthirst grants on `g`,
`mkEtbStackKeywordBoard` injects that grant onto `cur.id` with duration `.indefinite` and its
original `timestampOverride?`, preserving exact CR 613.7b timestamp ordering against battlefield
ability-removal effects (such as *Dress Down*). -/
theorem mkEtbStackKeywordBoard_transfers_stack_bloodthirst (g board : Game) (cur stackObj : GameObject)
    (stackId : ObjectId) (eid : EffectId) (ab : AbilitySet) (rem : AbilityRemoval)
    (hneId : stackId ≠ cur.id)
    (hbt : ab.keywords.any KeywordAbility.isBloodthirst = true)
    (hdur : g.durationActive (.whileInZone stackId .stack) = true)
    (hgEff : g.activeEffects = #[(eid, .layered (.objects #[stackId]) (.abilities ab rem) (.whileInZone stackId .stack))])
    (hfindStack : g.findObject? stackId = some stackObj)
    (hnoStatic :
      (g.staticSpellKeywordGrantsWithTs (stackObj.controller.getD stackObj.owner) stackObj).filterMap
        (fun (srcId, kw, ts, gainAsYouCast) =>
          if !gainAsYouCast && KeywordAbility.isBloodthirst kw then some (srcId, kw, ts) else none) = #[])
    (hboardEff : board.activeEffects = #[]) :
    let origTs := ab.timestampOverride?.getD (g.effectTimestamp eid 0)
    (mkEtbStackKeywordBoard g board cur (some stackId) KeywordAbility.isBloodthirst).activeEffects =
      #[(eid, .layered (.objects #[stackId, cur.id])
        (.abilities { ab with timestampOverride? := some origTs } rem)
        .indefinite)] := by
  unfold mkEtbStackKeywordBoard
  dsimp only
  simp only [hfindStack, hnoStatic, hboardEff]
  simp [hgEff, hbt, hdur]
  rw [List.filterMap_cons, List.filterMap_nil]
  dsimp only
  rcases Array.any_iff_exists.mp hbt with ⟨i, hi, _, hki⟩
  have hbtEx : ∃ (i : Nat) (h : i < ab.keywords.size), ab.keywords[i].isBloodthirst = true :=
    ⟨i, hi, hki.2⟩
  simp [hdur, hbtEx, hneId.symm]

/-- CR 400.7b / CR 613.7a / CR 702.54a–b: When a live stack spell `stackObj` receives a static
spell Bloodthirst grant `(srcId, kw, ts, false)` from pre-entry `g` (e.g. `"Creature spells you
cast have bloodthirst 2."`, with `gainAsYouCast = false`), `mkEtbStackKeywordBoard` injects that
grant onto `cur.id` with its original static source timestamp `ts` so Layer-6 lookahead sees it
even on a face-down permanent while preserving CR 613.7a ordering. -/
theorem mkEtbStackKeywordBoard_transfers_static_spell_bloodthirst (g board : Game)
    (cur stackObj : GameObject) (stackId srcId : ObjectId) (kw : KeywordAbility) (ts : Nat × Nat)
    (hbt : KeywordAbility.isBloodthirst kw = true)
    (hgNoEff : g.activeEffects = #[])
    (hfindStack : g.findObject? stackId = some stackObj)
    (hstatic : g.staticSpellKeywordGrantsWithTs (stackObj.controller.getD stackObj.owner) stackObj =
      #[(srcId, kw, ts, false)])
    (hboardEff : board.activeEffects = #[]) :
    (mkEtbStackKeywordBoard g board cur (some stackId) KeywordAbility.isBloodthirst).activeEffects =
      #[(⟨g.nextEffectId⟩,
        .layered (.objects #[cur.id])
          (.abilities { keywords := #[kw], timestampOverride? := some ts } .none)
          .indefinite)] := by
  unfold mkEtbStackKeywordBoard
  dsimp only
  simp only [hgNoEff, hfindStack, hstatic, hboardEff]
  have hfilt :
      (#[(srcId, kw, ts, false)] : Array (ObjectId × KeywordAbility × (Nat × Nat) × Bool)).filterMap
        (fun (srcId', kw', ts', gainAsYouCast) =>
          if !gainAsYouCast && KeywordAbility.isBloodthirst kw' then some (srcId', kw', ts') else none) =
      #[(srcId, kw, ts)] := by
    apply Array.ext'
    rw [Array.toList_filterMap]
    simp [hbt]
  simp only [hfilt]
  simp

/-! ### 4. CR 702.54a–c / CR 122.6 / CR 614.1c,12 / CR 616.1e / CR 708.2a — `bloodthirstEtbReplacementSpec?` & `collectEtbSelfCountersAndCopy` -/

/-- CR 702.54a–b / CR 122.6: When no opponent was dealt damage this turn,
`bloodthirstEtbReplacementSpec?` returns `none` (no ETB counter replacement is emitted). -/
theorem bloodthirstEtbReplacementSpec?_eq_none_of_zero_dmg (g board : Game) (cur curBf : GameObject)
    (ctrl : PlayerId) (originStackId? : Option ObjectId)
    (h0 : g.opponentDamageDealtThisTurn ctrl = 0) :
    bloodthirstEtbReplacementSpec? g board cur curBf ctrl originStackId? = none := by
  unfold bloodthirstEtbReplacementSpec?
  simp [h0]

/-- CR 702.54a–c / CR 122.6: Exact `some` biconditional for `bloodthirstEtbReplacementSpec?`:
it returns `some spec` iff `oppDmg > 0` and `total = bloodthirstCounterTotal ... oppDmg > 0`, in
which case `spec` has `id = { kind := .entersWithBloodthirstCounters, object := some cur.id }`,
`source = some cur.id`, `controller = some ctrl`, `affectedPlayer = ctrl`, and
`kind = .entersWithCountersSelf cur.id .plusOnePlusOne total`. -/
theorem bloodthirstEtbReplacementSpec?_eq_some_iff (g board : Game) (cur curBf : GameObject)
    (ctrl : PlayerId) (originStackId? : Option ObjectId) (spec : ReplacementSpec) :
    bloodthirstEtbReplacementSpec? g board cur curBf ctrl originStackId? = some spec ↔
      let oppDmg := g.opponentDamageDealtThisTurn ctrl
      let bloodthirstBoard := mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isBloodthirst
      let total := bloodthirstCounterTotal (bloodthirstBoard.currentKeywords curBf) oppDmg
      oppDmg > 0 ∧ total > 0 ∧
      spec = {
        id := { kind := .entersWithBloodthirstCounters, object := some cur.id }
        source := some cur.id
        controller := some ctrl
        affectedPlayer := ctrl
        kind := .entersWithCountersSelf cur.id .plusOnePlusOne total
      } := by
  unfold bloodthirstEtbReplacementSpec?
  dsimp only
  by_cases hd : g.opponentDamageDealtThisTurn ctrl > 0
  · simp only [hd, ↓reduceIte]
    by_cases ht :
        bloodthirstCounterTotal
          ((mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isBloodthirst).currentKeywords curBf)
          (g.opponentDamageDealtThisTurn ctrl) > 0
    · simp only [ht, ↓reduceIte, Option.some.injEq, true_and]
      exact ⟨Eq.symm, Eq.symm⟩
    · simp [ht]
  · simp [hd]

/-- CR 702.54a / CR 122.6: Even when an opponent was dealt damage this turn, a permanent whose only
Bloodthirst keyword is `Bloodthirst 0` produces `none` so `"one or more"` counter replacements do
not apply. -/
theorem bloodthirstEtbReplacementSpec?_bloodthirst_zero_none (g board : Game) (cur curBf : GameObject)
    (ctrl : PlayerId) (originStackId? : Option ObjectId)
    (hkw : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isBloodthirst).currentKeywords curBf =
      #[Keyword.bloodthirst 0]) :
    bloodthirstEtbReplacementSpec? g board cur curBf ctrl originStackId? = none := by
  unfold bloodthirstEtbReplacementSpec?
  dsimp only
  rw [hkw]
  by_cases hd : g.opponentDamageDealtThisTurn ctrl > 0
  · have hne : g.opponentDamageDealtThisTurn ctrl ≠ 0 := Nat.ne_of_gt hd
    simp [hd, bloodthirstCounterTotal_singleton_fixed, hne]
  · simp [hd]

/-- CR 702.54a: When `oppDmg > 0` and `curBf` has sole keyword `Bloodthirst n` (`n > 0`),
`bloodthirstEtbReplacementSpec?` returns `some` with exact counter count `n` (fixed `n`,
independent of `oppDmg`). -/
theorem bloodthirstEtbReplacementSpec?_fixed (g board : Game) (cur curBf : GameObject)
    (ctrl : PlayerId) (originStackId? : Option ObjectId) (n : Nat)
    (hn : n > 0) (hd : g.opponentDamageDealtThisTurn ctrl > 0)
    (hkw : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isBloodthirst).currentKeywords curBf =
      #[Keyword.bloodthirst n]) :
    bloodthirstEtbReplacementSpec? g board cur curBf ctrl originStackId? =
      some {
        id := { kind := .entersWithBloodthirstCounters, object := some cur.id }
        source := some cur.id
        controller := some ctrl
        affectedPlayer := ctrl
        kind := .entersWithCountersSelf cur.id .plusOnePlusOne n
      } := by
  rw [bloodthirstEtbReplacementSpec?_eq_some_iff]
  have hne : g.opponentDamageDealtThisTurn ctrl ≠ 0 := Nat.ne_of_gt hd
  simp only [hkw, bloodthirstCounterTotal_singleton_fixed, hne, ↓reduceIte]
  exact ⟨hd, hn, trivial⟩

/-- CR 702.54b: When `oppDmg > 0` and `curBf` has sole keyword `Bloodthirst X`,
`bloodthirstEtbReplacementSpec?` returns `some` with exact counter count `oppDmg`. -/
theorem bloodthirstEtbReplacementSpec?_X (g board : Game) (cur curBf : GameObject)
    (ctrl : PlayerId) (originStackId? : Option ObjectId)
    (hd : g.opponentDamageDealtThisTurn ctrl > 0)
    (hkw : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isBloodthirst).currentKeywords curBf =
      #[Keyword.bloodthirstX]) :
    bloodthirstEtbReplacementSpec? g board cur curBf ctrl originStackId? =
      some {
        id := { kind := .entersWithBloodthirstCounters, object := some cur.id }
        source := some cur.id
        controller := some ctrl
        affectedPlayer := ctrl
        kind := .entersWithCountersSelf cur.id .plusOnePlusOne (g.opponentDamageDealtThisTurn ctrl)
      } := by
  rw [bloodthirstEtbReplacementSpec?_eq_some_iff]
  simp only [hkw, bloodthirstCounterTotal_singleton_X]
  exact ⟨hd, hd, trivial⟩

/-- CR 702.54a–c: When `oppDmg > 0` and `curBf` has mixed `Bloodthirst n` and `Bloodthirst X`,
`bloodthirstEtbReplacementSpec?` returns `some` with exact combined counter count `n + oppDmg`. -/
theorem bloodthirstEtbReplacementSpec?_cumulative_mixed (g board : Game) (cur curBf : GameObject)
    (ctrl : PlayerId) (originStackId? : Option ObjectId) (n : Nat)
    (hd : g.opponentDamageDealtThisTurn ctrl > 0)
    (hkw : (mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isBloodthirst).currentKeywords curBf =
      #[Keyword.bloodthirst n, Keyword.bloodthirstX]) :
    bloodthirstEtbReplacementSpec? g board cur curBf ctrl originStackId? =
      some {
        id := { kind := .entersWithBloodthirstCounters, object := some cur.id }
        source := some cur.id
        controller := some ctrl
        affectedPlayer := ctrl
        kind := .entersWithCountersSelf cur.id .plusOnePlusOne (n + g.opponentDamageDealtThisTurn ctrl)
      } := by
  rw [bloodthirstEtbReplacementSpec?_eq_some_iff]
  simp only [hkw, bloodthirstCounterTotal_mixed n hd]
  exact ⟨hd, by omega, trivial⟩

/-- CR 708.2a / CR 702.54a–b: A face-down non-LKI permanent entering without Layer-6 or stack
Bloodthirst grants (`currentKeywords curBf = #[]` on `mkEtbStackKeywordBoard`) produces `none` even
if its printed front face has Bloodthirst and an opponent was dealt damage this turn. -/
theorem bloodthirstEtbReplacementSpec?_faceDown_no_grants (g board : Game) (cur curBf : GameObject)
    (ctrl : PlayerId) (originStackId? : Option ObjectId)
    (hnoBt : KeywordAbility.hasBloodthirst
      ((mkEtbStackKeywordBoard g board cur originStackId? KeywordAbility.isBloodthirst).currentKeywords curBf) = false) :
    bloodthirstEtbReplacementSpec? g board cur curBf ctrl originStackId? = none := by
  unfold bloodthirstEtbReplacementSpec?
  dsimp only
  by_cases hd : g.opponentDamageDealtThisTurn ctrl > 0
  · simp [hd, bloodthirstCounterTotal_eq_zero_of_not_hasBloodthirst _ _ hnoBt]
  · simp [hd]

/-- CR 702.54a–c / CR 708.2a / CR 616.1e: Direct end-to-end characterization of
`collectEtbSelfCountersAndCopy` on a face-down permanent (`cur.status.faceDown = true`) with
`flatSelfReps = #[]` and `ravenousX = 0`: appends `btSpec` iff `bloodthirstEtbReplacementSpec?`
returns `some btSpec` (so printed Bloodthirst is masked per CR 708.2a while stack/Layer-6 granted
Bloodthirst on a face-down spell still fires). -/
theorem collectEtbSelfCountersAndCopy_faceDown_eq (g board : Game) (cur curBf : GameObject)
    (ctrl : PlayerId) (bc : CardDef) (curApplied : Array ReplacementId)
    (preBfOk : GameObject → Bool) (originStackId? : Option ObjectId)
    (specs : Array ReplacementSpec)
    (hfd : cur.status.faceDown = true)
    (hnoRav : ((cur.chosenX.orElse (fun _ => g.chosenXOf? cur.id)).orElse
      (fun _ => originStackId?.bind g.chosenXOf?)).getD 0 = 0) :
    collectEtbSelfCountersAndCopy g board cur curBf ctrl bc #[] curApplied preBfOk originStackId? specs =
      match bloodthirstEtbReplacementSpec? g board cur curBf ctrl originStackId? with
      | some btSpec => specs.push btSpec
      | none => specs := by
  unfold collectEtbSelfCountersAndCopy
  cases hbt : bloodthirstEtbReplacementSpec? g board cur curBf ctrl originStackId? <;>
    (simp only [hfd, Bool.not_true, ↓reduceIte, hnoRav, Nat.lt_irrefl]; simp)

private theorem array_foldl_zero_of_step_bt {α : Type} (xs : Array α) (f : Nat → α → Nat)
    (hstep : ∀ x ∈ xs, f 0 x = 0) : xs.foldl f 0 = 0 := by
  rw [← Array.foldl_toList]
  have hgo : ∀ (l : List α), (∀ x ∈ l, f 0 x = 0) → l.foldl f 0 = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.foldl_cons, hl x List.mem_cons_self]
      exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
  exact hgo xs.toList (fun x hx => hstep x (Array.mem_toList_iff.mp hx))

/-- CR 702.54a–c / CR 614.12 / CR 616.1e: Direct end-to-end characterization of
`collectEtbSelfCountersAndCopy` on a face-up non-planeswalker, non-battle, non-Saga permanent
without printed self-replacements (`flatSelfReps = #[]`), Sunburst, Vanishing, Graft, Modular,
Fading, or Ravenous: `collectEtbSelfCountersAndCopy` appends the Bloodthirst replacement spec iff
`bloodthirstEtbReplacementSpec?` returns `some btSpec`. -/
theorem collectEtbSelfCountersAndCopy_faceUp_bloodthirst_eq (g board : Game)
    (cur curBf : GameObject) (ctrl : PlayerId) (bc : CardDef)
    (curApplied : Array ReplacementId) (preBfOk : GameObject → Bool)
    (originStackId? : Option ObjectId) (specs : Array ReplacementSpec)
    (hfu : cur.status.faceDown = false)
    (hnotPw : board.isPlaneswalker curBf = false)
    (hnotBattle : board.isBattle curBf = false)
    (hnotSaga : board.hasSubtype curBf .saga = false)
    (hnoSun : KeywordAbility.countSimple (board.currentKeywords curBf) .sunburst = 0)
    (hnoStackSun : ∀ p ∈ g.activeEffects,
      match p.2 with
      | .layered (.objects _) (.abilities abMod _) _ =>
        KeywordAbility.countSimple abMod.keywords .sunburst = 0
      | _ => True)
    (hnoOtherEtbKw : ∀ kw ∈ board.currentKeywords curBf,
      match kw with
      | .counted .vanishing _ | .counted .graft _ | .counted .modular _ | .counted .fading _ => False
      | _ => True)
    (hnoRav : ((cur.chosenX.orElse (fun _ => g.chosenXOf? cur.id)).orElse
      (fun _ => originStackId?.bind g.chosenXOf?)).getD 0 = 0) :
    collectEtbSelfCountersAndCopy g board cur curBf ctrl bc #[] curApplied preBfOk originStackId? specs =
      match bloodthirstEtbReplacementSpec? g board cur curBf ctrl originStackId? with
      | some btSpec => specs.push btSpec
      | none => specs := by
  have hforNil : ∀ {σ : Type} (s : σ)
      (f : StaticReplacementSpec → σ → Id (ForInStep σ)),
      forIn (#[] : Array StaticReplacementSpec) s f = pure s := fun _ _ => by simp
  have hpeel : ∀ {α : Type} (c : Prop) [Decidable c] (a b r : α),
      ¬ c → b = r → (if c then a else b) = r := fun _ _ _ _ _ hnot hbr => by
    rw [ite_eq_right (fun hc => absurd hc hnot), hbr]
  unfold collectEtbSelfCountersAndCopy
  simp only [hfu, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hnotPw, hnotBattle, hnotSaga,
    Bool.false_and, hforNil, hnoSun, Nat.zero_add, hnoRav, Nat.lt_irrefl]
  dsimp only [Id.run, Bind.bind, Pure.pure]
  cases hbt : bloodthirstEtbReplacementSpec? g board cur curBf ctrl originStackId? <;>
    (dsimp only; try apply congrArg (fun arr => arr.push _))
  all_goals
    apply hpeel _ _ _ _ (fun hsun => by
      cases originStackId? with
      | none => simp at hsun
      | some sid =>
        dsimp only at hsun
        rw [array_foldl_zero_of_step_bt] at hsun
        · omega
        · intro p hp
          rcases p with ⟨eid, eff⟩
          have h := hnoStackSun (eid, eff) hp
          cases eff with
          | layered sc le dur =>
            cases sc with
            | objects ids =>
              cases le with
              | abilities abMod rem => dsimp only at h ⊢; split <;> simp [h]
              | _ => rfl
            | _ => rfl
          | _ => rfl)
    apply hpeel _ _ _ _ (fun hvan => by
      rw [array_foldl_zero_of_step_bt] at hvan
      · omega
      · intro kw hkw
        have h := hnoOtherEtbKw kw hkw
        cases kw with
        | counted ck n => cases ck <;> first | exact False.elim h | rfl
        | _ => rfl)
    apply hpeel _ _ _ _ (fun hgraft => by
      rw [array_foldl_zero_of_step_bt] at hgraft
      · omega
      · intro kw hkw
        have h := hnoOtherEtbKw kw hkw
        cases kw with
        | counted ck n => cases ck <;> first | exact False.elim h | rfl
        | _ => rfl)
    apply hpeel _ _ _ _ (fun hmod => by
      rw [array_foldl_zero_of_step_bt] at hmod
      · omega
      · intro kw hkw
        have h := hnoOtherEtbKw kw hkw
        cases kw with
        | counted ck n => cases ck <;> first | exact False.elim h | rfl
        | _ => rfl)
    apply hpeel _ _ _ _ (fun hfade => by
      rw [array_foldl_zero_of_step_bt] at hfade
      · omega
      · intro kw hkw
        have h := hnoOtherEtbKw kw hkw
        cases kw with
        | counted ck n => cases ck <;> first | exact False.elim h | rfl
        | _ => rfl)
    rfl

/-! ### 5. CR 616.1e / CR 616.1g / CR 101.2 / CR 122.6 — Applying Bloodthirst ETB & Contained Counter Replacements -/

/-- CR 702.54a–c / CR 616.1e: Applying Bloodthirst's `.entersWithCountersSelf cur.id .plusOnePlusOne n`
(`n > 0`) inside `applyEtbCandidateTapAndCounters` adds exactly `n` `.plusOnePlusOne` counters to
`st.rawCounters`, leaves all other counter kinds, `st.cur`, and `st.curCause` unchanged, emits no
extra sibling applied IDs, and does not terminate the ETB replacement loop. -/
theorem applyEtbCandidateTapAndCounters_bloodthirst (st : EtbLoopState)
    (spec : ReplacementSpec) (board : Game) (oid : ObjectId) (n : Nat)
    (hn : n > 0) (hid : spec.id.kind = .entersWithBloodthirstCounters)
    (hkind : spec.kind = .entersWithCountersSelf oid .plusOnePlusOne n) :
    let (st', extra, stop) := applyEtbCandidateTapAndCounters st spec board
    st'.rawCounters = st.rawCounters.add .plusOnePlusOne n ∧
    st'.rawCounters.count .plusOnePlusOne = st.rawCounters.count .plusOnePlusOne + n ∧
    (∀ ck : CounterKind, ck ≠ .plusOnePlusOne → st'.rawCounters.count ck = st.rawCounters.count ck) ∧
    st'.cur = st.cur ∧ st'.curCause = st.curCause ∧ extra = #[] ∧ stop = false := by
  unfold applyEtbCandidateTapAndCounters
  simp only [hkind, hid, hn, ↓reduceIte]
  refine ⟨trivial, ?_, ?_, trivial, trivial, trivial, trivial⟩
  · rw [CounterBag.add_count]; simp
  · intro ck hne; rw [CounterBag.add_count]; simp [hne]

/-- CR 702.54a–c / CR 616.1e: Full `applyEtbCandidate` dispatch on the Bloodthirst replacement spec
wraps `curCause` via `wrapReplacedCause` and adds `n` `.plusOnePlusOne` counters to `st.rawCounters`. -/
theorem applyEtbCandidate_bloodthirst (g : Game) (st : EtbLoopState)
    (chosen : ReplacementCandidate) (spec : ReplacementSpec) (board : Game)
    (curBf : GameObject) (flatSelfReps : Array StaticReplacementSpec)
    (oid : ObjectId) (n : Nat) (hn : n > 0)
    (hid : spec.id.kind = .entersWithBloodthirstCounters)
    (hkind : spec.kind = .entersWithCountersSelf oid .plusOnePlusOne n) :
    let ctrl := st.cur.controller.getD st.cur.owner
    let (st', extra, stop) := applyEtbCandidate g st chosen spec board curBf flatSelfReps
    st'.rawCounters = st.rawCounters.add .plusOnePlusOne n ∧
    st'.rawCounters.count .plusOnePlusOne = st.rawCounters.count .plusOnePlusOne + n ∧
    st'.cur = st.cur ∧
    st'.curCause = g.wrapReplacedCause chosen.id st.curCause (some ctrl) ∧
    extra = #[] ∧ stop = false := by
  unfold applyEtbCandidate
  simp only [hkind]
  have htap := applyEtbCandidateTapAndCounters_bloodthirst
    { st with curCause := g.wrapReplacedCause chosen.id st.curCause (some (st.cur.controller.getD st.cur.owner)) }
    spec board oid n hn hid hkind
  exact ⟨htap.1, htap.2.1, htap.2.2.2.1, htap.2.2.2.2.1, htap.2.2.2.2.2.1, htap.2.2.2.2.2.2⟩

private theorem runReplacementLoopPure_empty_bt {α β : Type} (g : Game) (init : α)
    (collect : α → Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α)
    (applied order : Array ReplacementId) (steps : Nat)
    (hemp : collect init = #[]) :
    g.runReplacementLoopPure init collect applyChosen applied order (steps + 1) =
      { state := init, applied := applied, choice? := none, remainingOrder := order } := by
  unfold Game.runReplacementLoopPure Game.runReplacementLoop Game.runReplacementLoopGo
  simp [hemp, Game.selectNextReplacementStep]

private theorem selectReplacementFromPool_singleton_bt (c : ReplacementCandidate)
    (chooser : PlayerId)
    (hnotPrompt : (c.id.kind == .asEntersChooseCreatureTypePrompt ||
      c.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c.id.kind == .asEntersChooseCardNamePrompt ||
      c.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c.id.kind == .asEntersPayLifePrompt) = false) :
    Game.selectReplacementFromPool #[c] chooser #[] = .chosen c #[] := by
  simp only [Bool.or_eq_false_iff] at hnotPrompt
  unfold Game.selectReplacementFromPool
  simp [hnotPrompt]

private theorem selectNextReplacementStep_singleton_unapplied_bt (g : Game)
    (c : ReplacementCandidate) (applied : Array ReplacementId)
    (hnotApp : applied.contains c.id = false)
    (hnotPrompt : (c.id.kind == .asEntersChooseCreatureTypePrompt ||
      c.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c.id.kind == .asEntersChooseCardNamePrompt ||
      c.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c.id.kind == .asEntersPayLifePrompt) = false) :
    g.selectNextReplacementStep #[c] applied #[] = .chosen c #[] := by
  unfold Game.selectNextReplacementStep
  have hunapp : (#[c] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id) = #[c] := by
    apply Array.ext'; rw [Array.toList_filter]; simp [hnotApp]
  have hmin : (#[c] : Array ReplacementCandidate).foldl (fun m x => min m x.tier.rank) 100 = c.tier.rank := by
    rw [← Array.foldl_toList]; simp only [List.foldl_cons, List.foldl_nil]
    cases c.tier <;> decide
  have hinTier : (#[c] : Array ReplacementCandidate).filter
      (fun x => x.tier.rank == (#[c] : Array ReplacementCandidate).foldl (fun m y => min m y.tier.rank) 100) = #[c] := by
    rw [hmin]
    apply Array.ext'; rw [Array.toList_filter]; simp
  have hsz : 0 < (#[c] : Array ReplacementCandidate).size := Nat.zero_lt_one
  dsimp only
  rw [hunapp]
  simp only [hsz, ↓reduceDIte]
  have hstep : ∀ (pool : Array ReplacementCandidate) (chooser : PlayerId),
      pool = #[c] → Game.selectReplacementFromPool pool chooser #[] = .chosen c #[] := by
    intro pool chooser hp; subst hp; exact selectReplacementFromPool_singleton_bt c chooser hnotPrompt
  apply hstep
  rw [hinTier]
  cases hf : g.apnapPlayers.find? (fun p => (#[c] : Array ReplacementCandidate).any (fun x =>
      (if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer) == p)) with
  | none => rfl
  | some p =>
    have hpred := Array.find?_some hf
    rw [← Array.any_toList] at hpred
    simp only [List.any_cons, List.any_nil, Bool.or_false] at hpred
    apply Array.ext'; rw [Array.toList_filter]; simp [hpred]

private theorem selectNextReplacementStep_singleton_applied_bt (g : Game)
    (c : ReplacementCandidate) (applied order : Array ReplacementId)
    (happ : applied.contains c.id = true) :
    g.selectNextReplacementStep #[c] applied order = .none := by
  unfold Game.selectNextReplacementStep
  have hunapp : (#[c] : Array ReplacementCandidate).filter (fun x => !applied.contains x.id) = #[] := by
    apply Array.ext'; rw [Array.toList_filter]; simp [happ]
  dsimp only
  rw [hunapp]
  rfl

private theorem runReplacementLoopPure_singleton_bt {α β : Type} (g : Game) (init : α)
    (collect : α → Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α)
    (applied : Array ReplacementId) (steps : Nat)
    (c : ReplacementCandidate) (payload : β)
    (hnotApp : applied.contains c.id = false)
    (hnotPrompt : (c.id.kind == .asEntersChooseCreatureTypePrompt ||
      c.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      c.id.kind == .asEntersChooseCardNamePrompt ||
      c.id.kind == .asEntersChooseAnyCardNamePrompt ||
      c.id.kind == .asEntersPayLifePrompt) = false)
    (hstep0 : collect init = #[(c, payload)])
    (hstep1 : collect (applyChosen init c payload) = #[(c, payload)]) :
    g.runReplacementLoopPure init collect applyChosen applied #[] (steps + 2) =
      { state := applyChosen init c payload, applied := applied.push c.id, choice? := none, remainingOrder := #[] } := by
  unfold Game.runReplacementLoopPure Game.runReplacementLoop Game.runReplacementLoopGo
  have hmap : (#[(c, payload)] : Array (ReplacementCandidate × β)).map Prod.fst = #[c] := by simp
  have hfind : (#[(c, payload)] : Array (ReplacementCandidate × β)).find? (fun p => p.1.id == c.id) = some (c, payload) := by
    rw [Array.find?_eq_some_iff_getElem]
    exact ⟨beq_self_eq_true c.id, 0, Nat.zero_lt_one, rfl, fun j hj => by omega⟩
  have hpushEx : Game.pushExtraApplied (applied.push c.id) #[] = applied.push c.id := rfl
  have hcont : (applied.push c.id).contains c.id = true := by
    rw [Array.contains_eq_any_beq, ← Array.any_toList, Array.toList_push, List.any_append]
    simp
  simp only [hstep0, hmap, selectNextReplacementStep_singleton_unapplied_bt g c applied hnotApp hnotPrompt,
    hfind, hpushEx, Bool.false_eq_true, ↓reduceIte]
  unfold Game.runReplacementLoopGo
  simp only [hstep1, hmap, selectNextReplacementStep_singleton_applied_bt g c (applied.push c.id) #[] hcont]

/-- CR 122.6 / CR 702.54a–b: `replaceCountersPutChoice` returns `0` with no pause when `n = 0`. -/
theorem replaceCountersPutChoice_bloodthirst_zero (g : Game) (target : GameObject)
    (putter : Option PlayerId) (entering : Option GameObject)
    (applied : Array ReplacementId) (cause : Option EventCause)
    (order : Array ReplacementId) (preBattlefield : Option (Array GameObject))
    (originStackId? : Option ObjectId) :
    g.replaceCountersPutChoice target .plusOnePlusOne 0
      (putter := putter) (entersWith := true) (entering := entering)
      (applied := applied) (cause := cause) (order := order)
      (preBattlefield := preBattlefield) (originStackId? := originStackId?) =
      (0, applied, cause, none, order) := by
  unfold Game.replaceCountersPutChoice
  simp

/-- CR 101.2 / CR 616.1g / CR 702.54a–c: When `+1/+1` counters can't be put on the entering
permanent (*Solemnity*, `cantHaveCountersPutOn target .plusOnePlusOne = true`),
`replaceCountersPutChoice` returns `0` counters with no pause. -/
theorem replaceCountersPutChoice_bloodthirst_cantHave (g : Game) (target : GameObject) (n : Nat)
    (putter : Option PlayerId) (entering : Option GameObject)
    (applied : Array ReplacementId) (cause : Option EventCause)
    (order : Array ReplacementId) (preBattlefield : Option (Array GameObject))
    (originStackId? : Option ObjectId)
    (hcant : g.cantHaveCountersPutOn target .plusOnePlusOne = true) :
    g.replaceCountersPutChoice target .plusOnePlusOne n
      (putter := putter) (entersWith := true) (entering := entering)
      (applied := applied) (cause := cause) (order := order)
      (preBattlefield := preBattlefield) (originStackId? := originStackId?) =
      (0, applied, cause, none, order) := by
  unfold Game.replaceCountersPutChoice
  simp [hcant]

/-- CR 616.1g / CR 702.54a–c: On a clean board with no battlefield counter-putting static
replacements and no active continuous effects (`g.activeEffects = #[]`), `replaceCountersPutChoice`
preserves the exact Bloodthirst counter count `n` with no interactive choice. -/
theorem replaceCountersPutChoice_bloodthirst_clean (g : Game) (target : GameObject) (n : Nat)
    (putter : Option PlayerId) (entering : Option GameObject)
    (applied : Array ReplacementId) (cause : Option EventCause)
    (order : Array ReplacementId) (preBattlefield : Option (Array GameObject))
    (originStackId? : Option ObjectId)
    (hn : n > 0)
    (hcan : g.cantHaveCountersPutOn target .plusOnePlusOne = false)
    (hnoLim : g.maxCountersLimit target .plusOnePlusOne entering = none)
    (hnoBf : g.battlefield = #[])
    (hnoCmd : g.zoneObjects .command = #[])
    (hnoEff : g.activeEffects = #[]) :
    g.replaceCountersPutChoice target .plusOnePlusOne n
      (putter := putter) (entersWith := true) (entering := entering)
      (applied := applied) (cause := cause) (order := order)
      (preBattlefield := preBattlefield) (originStackId? := originStackId?) =
      (n, applied, cause, none, order) := by
  unfold Game.replaceCountersPutChoice
  have hne0 : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  have hnotLoy : (CounterKind.plusOnePlusOne == CounterKind.loyalty) = false := rfl
  have hhr : g.maxCountersHeadroom target .plusOnePlusOne entering = none := by
    simp [Game.maxCountersHeadroom, hnoLim]
  have hnone0 : ((none : Option Nat) == some 0) = false := rfl
  simp only [hne0, hcan, hhr, hnone0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ite_self]
  rw [runReplacementLoopPure_empty_bt g (n, cause) _ _ applied order 31]
  cases entering with
  | none =>
    simp [hne0, hnotLoy, hnoBf, hnoCmd, hnoEff]
  | some ent =>
    cases hfd : ent.status.faceDown with
    | true => simp [hne0, hnotLoy, hnoBf, hnoCmd, hnoEff, hfd]
    | false => simp [hne0, hnotLoy, hnoBf, hnoCmd, hnoEff, hfd]

/-- CR 616.1g / CR 702.54a–c: When a single active unapplied non-prompt `.modifyCountersPut`
replacement effect applies to `target`'s entering `.plusOnePlusOne` counters (e.g. *Hardened
Scales* / *Doc Samson* with `add = 1, mult = 1` or *Doubling Season* with `add = 0, mult = 2`),
`replaceCountersPutChoice` applies it **exactly once** to the combined Bloodthirst counter count
`n`, producing `n * mult + add` counters (`n + 1` for *Hardened Scales*, `2 * n` for
*Doubling Season*) with no interactive choice. -/
theorem replaceCountersPutChoice_bloodthirst_single_active_modifier (g : Game)
    (target : GameObject) (n : Nat) (eid : EffectId) (spec : ReplacementSpec)
    (dur : EffectDuration) (add mult : Nat) (effOnly : Bool)
    (putter : Option PlayerId) (entering : Option GameObject)
    (applied : Array ReplacementId) (cause : Option EventCause)
    (preBattlefield : Option (Array GameObject)) (originStackId? : Option ObjectId)
    (hn : n > 0) (hposRes : n * mult + add > 0)
    (hcan : g.cantHaveCountersPutOn target .plusOnePlusOne = false)
    (hnoLim : g.maxCountersLimit target .plusOnePlusOne entering = none)
    (hnoBf : g.battlefield = #[])
    (hnoCmd : g.zoneObjects .command = #[])
    (hdur : g.durationActive dur = true)
    (hnotApp : applied.contains spec.id = false)
    (hnotPrompt : (spec.id.kind == .asEntersChooseCreatureTypePrompt ||
      spec.id.kind == .asEntersChoosePlaneswalkerTypePrompt ||
      spec.id.kind == .asEntersChooseCardNamePrompt ||
      spec.id.kind == .asEntersChooseAnyCardNamePrompt ||
      spec.id.kind == .asEntersPayLifePrompt) = false)
    (hspecKind : spec.kind =
      .modifyCountersPut (some target.id) (some .plusOnePlusOne) add mult none none effOnly)
    (heffs : g.activeEffects = #[(eid, .replacement spec dur)]) :
    let expectedCause := g.wrapReplacedCause spec.id cause (g.controllerOf target)
    let (cnt, app', cause', choice?, ord') :=
      g.replaceCountersPutChoice target .plusOnePlusOne n
        (putter := putter) (entersWith := true) (entering := entering)
        (applied := applied) (cause := cause) (order := #[])
        (preBattlefield := preBattlefield) (originStackId? := originStackId?)
    cnt = n * mult + add ∧
    app' = applied.push spec.id ∧
    cause' = expectedCause ∧
    choice? = none ∧
    ord' = #[] := by
  unfold Game.replaceCountersPutChoice
  have hne0 : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  have hneRes : (n * mult + add == 0) = false := beq_false_of_ne (Nat.ne_of_gt hposRes)
  have hbt : (g.controllerOf target).orElse (fun _ => g.controllerOf target) = g.controllerOf target := by
    cases g.controllerOf target <;> rfl
  have hhr : g.maxCountersHeadroom target .plusOnePlusOne entering = none := by
    simp [Game.maxCountersHeadroom, hnoLim]
  have hnone0 : ((none : Option Nat) == some 0) = false := rfl
  simp only [hne0, hcan, hhr, hnone0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ite_self, hbt]
  let affected := (g.controllerOf target).getD target.owner
  let spec' : ReplacementSpec := { spec with affectedPlayer := affected }
  let cand : ReplacementCandidate := (ReplacementOrPrevention.replacement spec').toCandidate
  have hcandId : cand.id = spec.id := rfl
  have hnotLoy : (CounterKind.plusOnePlusOne == CounterKind.loyalty) = false := rfl
  have hmulEq : Int.ofNat n * Int.ofNat mult + Int.ofNat add = Int.ofNat (n * mult + add) := rfl
  have hvalPos : Int.ofNat (n * mult + add) > 0 := Int.ofNat_lt.mpr hposRes
  have htoNat : (Int.ofNat (n * mult + add)).toNat = n * mult + add := rfl
  rw [runReplacementLoopPure_singleton_bt g (n, cause) _ _ applied 30 cand (Int.ofNat add, mult)
    hnotApp hnotPrompt]
  · dsimp only
    rw [hmulEq]
    simp only [hvalPos, ↓reduceIte, htoNat, hcandId]
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  · cases entering with
    | none => simp [hne0, hnotLoy, hnoBf, hnoCmd, heffs, hdur, hspecKind, cand, spec', affected]
    | some ent =>
      cases hfd : ent.status.faceDown <;>
        simp [hne0, hnotLoy, hnoBf, hnoCmd, heffs, hdur, hspecKind, hfd, cand, spec', affected]
  · dsimp only
    rw [hmulEq]
    simp only [hvalPos, ↓reduceIte, htoNat]
    cases entering with
    | none => simp [hneRes, hnotLoy, hnoBf, hnoCmd, heffs, hdur, hspecKind, cand, spec', affected]
    | some ent =>
      cases hfd : ent.status.faceDown <;>
        simp [hneRes, hnotLoy, hnoBf, hnoCmd, heffs, hdur, hspecKind, hfd, cand, spec', affected]

/-! ### 6. CR 613.4c–d / CR 704.5f / CR 514.2 — Layer 7c–7d P/T, `0/0` Survival, & Cleanup Persistence -/

/-- CR 702.54a–c / CR 122.1a / CR 613.4c–d: `+1/+1` counters placed by Bloodthirst contribute
`+1/+1` each in Layer 7c BEFORE any Layer 7d P/T-switching effect (`snapshotPT`, `power`,
`toughness`). -/
theorem snapshotPT_bloodthirst_layer7c_7d (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hnoOffBfPt : o.isOnBattlefield = true ∨ o.printed.staticAbilities = #[])
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0) ∧ src.printed.isRoomCard = false)
    (honly : ∀ p ∈ g.activeEffects, TriggerCombatShared.isEotObjectPtOrSwitchEffect p.2 = true) :
    let baseP := o.printed.powerValue.getD 0
    let baseT := o.printed.toughnessValue.getD 0
    let cN : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
    let m01 : Int := (o.status.counters.count .minusZeroMinusOne : Int)
    let preP := baseP + (g.pumpOf o).1 + cN
    let preT := baseT + (g.pumpOf o).2 + (cN - m01)
    let switchCnt :=
      g.activeEffects.foldl (fun cnt (_, s) =>
        match s with
        | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
          if ids.contains o.id then cnt + 1 else cnt
        | _ => cnt) 0
    g.snapshotPT o = (if switchCnt % 2 == 1 then (preT, preP) else (preP, preT)) ∧
    g.power o = (if switchCnt % 2 == 1 then preT else preP) ∧
    g.toughness o = (if switchCnt % 2 == 1 then preP else preT) :=
  TriggerCombatShared.snapshotPT_eotObjectPtOrSwitch_layer7c_7d g o hnotLki hfaceUp hnoCopy
    hnoPtSet hnoGrantStat hnoCda hnotRoom hnoOffBfPt hnoBfStatic honly

/-- CR 702.54a–c / CR 704.5f / CR 613.4c: A `0/0` creature entering with `n ≥ 1` `+1/+1` counters
from Bloodthirst (e.g., a `0/0` creature granted Bloodthirst, or a `0/0` Clone entering as a copy
of a `0/0` permanent with Bloodthirst) and no `-1 / -1` / `-0 / -1` counters or continuous effects
has `power = n ≥ 1` and `toughness = n ≥ 1`, surviving the CR 704.5f zero-toughness state-based
action. -/
theorem toughness_pos_of_bloodthirst_zero_zero (g : Game) (o : GameObject) (n : Nat)
    (hn : n ≥ 1)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hbaseP : o.printed.powerValue = some 0)
    (hbaseT : o.printed.toughnessValue = some 0)
    (hplus : o.status.plusOnePlusOne = n)
    (hminus : o.status.minusOneMinusOne = 0)
    (hm01 : o.status.counters.count .minusZeroMinusOne = 0)
    (hnoEff : g.activeEffects = #[])
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hnoOffBfPt : o.isOnBattlefield = true ∨ o.printed.staticAbilities = #[])
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0) ∧ src.printed.isRoomCard = false) :
    g.power o = Int.ofNat n ∧ g.toughness o = Int.ofNat n ∧ g.toughness o ≥ 1 := by
  have honly : ∀ p ∈ g.activeEffects, TriggerCombatShared.isEotObjectPtOrSwitchEffect p.2 = true := by
    intro p hp
    rw [hnoEff] at hp
    exact absurd hp (by simp)
  have hpt := snapshotPT_bloodthirst_layer7c_7d g o hnotLki hfaceUp hnoCopy hnoPtSet
    hnoGrantStat hnoCda hnotRoom hnoOffBfPt hnoBfStatic honly
  have hpump : g.pumpOf o = (0, 0) := by
    unfold Game.pumpOf
    simp [hnoEff]
  simp only [hbaseP, hbaseT, Option.getD_some, hplus, hminus, hm01, hpump, hnoEff,
    Array.foldl_empty] at hpt
  rcases hpt with ⟨_, hp, ht⟩
  have hp' : g.power o = Int.ofNat n := by simpa using hp
  have ht' : g.toughness o = Int.ofNat n := by simpa using ht
  exact ⟨hp', ht', by omega⟩

/-- CR 514.2 / CR 702.54a–c: Expiring continuous effects at cleanup does not modify `g.objects`,
so Bloodthirst `+1/+1` counters persist across turns. -/
theorem applyContinuousEffectEvent_expired_preserves_bloodthirst_counters (g : Game)
    (eid : EffectId) :
    (g.applyContinuousEffectEvent (.expired eid)).objects = g.objects := by
  unfold applyContinuousEffectEvent
  dsimp only
  split <;> rfl

/-- CR 514.2 / CR 702.54a–c: Clearing end-of-turn permanent designations (such as `.saddled`) at
cleanup preserves `status.plusOnePlusOne` on every object. -/
theorem applyPermanentEvent_clearSaddled_preserves_bloodthirst_counters (g : Game)
    (eo : EventObject) (evIdx? : Option Nat) (j : Nat) (hj : j < g.objects.size) :
    let g' := applyPermanentEvent g (.designation eo .saddled false) evIdx?
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.plusOnePlusOne = (g.objects[j]'hj).status.plusOnePlusOne := by
  unfold applyPermanentEvent applyPermanentDesignationEvent
  dsimp only
  split
  next i h =>
    have hi : i < g.objects.size := by
      unfold Game.findEventObjectIdx? at h
      cases hid : eo.id with
      | none => simp [hid] at h
      | some oid =>
        simp only [hid] at h
        exact g.findObjectIdx?_lt oid i h
    let o := g.objects[i]'hi
    let o' : GameObject := { o with status := { o.status with saddled := false } }
    have hj' : j < (g.setObjectAt i o' hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hj]
    refine ⟨hj', ?_⟩
    by_cases hji : j = i
    · subst hji
      change ((g.setObjectAt j o' hi rfl rfl).objects[j]'hj').status.plusOnePlusOne =
        (g.objects[j]'hj).status.plusOnePlusOne
      simp only [Game.setObjectAt, Array.getElem_set_self]
      rfl
    · change ((g.setObjectAt i o' hi rfl rfl).objects[j]'hj').status.plusOnePlusOne =
        (g.objects[j]'hj).status.plusOnePlusOne
      simp only [Game.setObjectAt]
      rw [Array.getElem_set_ne hi hj (Ne.symm hji)]
  next =>
    exact ⟨hj, rfl⟩

end Game

end Mtg.Engine
