import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Entering

/-!
# CR 701.39 Bolster Contracts (`Mtg.Engine.Proofs.RulesBolster`)

Non-precompiled Tier-B kernel-checked theorem suite covering CR 701.39a (Bolster),
CR 101.4 (APNAP simultaneous multi-player resolution), CR 107.1b (signed toughness
comparison), CR 122.6 / 614.1 (`N = 0` no-op counter guard), and CR 612.2 / 613.1c
(Layer-3 text-change functoriality):

- **AST, `AstTransform`, & Layer-3 `HasTextChange`**:
  - `bolster_applyTextChanges`: `HasTextChange.applyTextChanges` maps functorially
    into `who` and `amount`.
  - `bolster_applyTextChanges_empty`: empty text changes leave `PlayerOp.bolster` unchanged.
  - `mapPlayerOp_bolster`, `substX_mapPlayerOp_bolster`: `AstTransform.mapPlayerOp`
    maps `who` and `amount` functorially and substitutes `ValueExpr.chosenX`.
- **CR 701.39a `Game.leastToughnessCreatures` soundness, completeness, & scope**:
  - `leastToughnessCreatures_mem_iff`: exact biconditional — `o ∈ g.leastToughnessCreatures p`
    iff `o ∈ g.creaturesControlledBy p` and `∀ c ∈ g.creaturesControlledBy p, g.toughness o ≤ g.toughness c`.
  - `leastToughnessCreatures_isEmpty_iff`: non-empty iff `p` controls at least one creature.
  - `leastToughnessCreatures_eq_toughness`: any two tied creatures have equal Layer-7 toughness.
  - `not_mem_leastToughnessCreatures_of_lt`: strictly higher-toughness creatures are excluded.
  - `leastToughnessCreatures_mem_bounds`: every member is on `.battlefield`, phased in
    (CR 702.26b), controlled by `p`, and a creature after Layer 4.
- **CR 701.39a / CR 101.4 `stepBolsterPut` & `stepBolsterChoose` contracts**:
  - `stepBolsterPut_empty`, `stepBolsterPut_zero_state`,
    `stepBolsterPut_keeps_battlefield_of_departed_chooser`, `stepBolsterChoose_empty`,
    `stepBolsterChoose_not_stillInGame`, `stepBolsterChoose_no_creatures`,
    `stepBolsterChoose_unique_auto`, `stepBolsterChoose_tie_prompts`.
-/

namespace Mtg.Engine

/-! ### AST, `AstTransform`, & Layer-3 `HasTextChange` Contracts -/

theorem bolster_applyTextChanges (tcs : Array TextChange) (who : PlayerExpr) (amt : ValueExpr) :
    HasTextChange.applyTextChanges tcs (PlayerOp.bolster who amt) =
      PlayerOp.bolster (HasTextChange.applyTextChanges tcs who)
        (HasTextChange.applyTextChanges tcs amt) := by
  change (if tcs.isEmpty then PlayerOp.bolster who amt
          else PlayerOp.bolster (HasTextChange.applyTextChanges tcs who)
            (HasTextChange.applyTextChanges tcs amt)) = _
  split
  · rename_i hemp
    simp [HasTextChange.applyTextChanges, hemp]
  · rfl

theorem bolster_applyTextChanges_empty (who : PlayerExpr) (amt : ValueExpr) :
    HasTextChange.applyTextChanges #[] (PlayerOp.bolster who amt) =
      PlayerOp.bolster who amt := rfl

theorem mapPlayerOp_bolster (tr : AstTransform) (who : PlayerExpr) (amt : ValueExpr) :
    tr.mapPlayerOp (.bolster who amt) =
      .bolster (tr.expr.mapPlayerExpr who) (tr.expr.mapValueExpr amt) := rfl

theorem substX_mapPlayerOp_bolster (xVal : ValueExpr) :
    ({ expr := { onValueExpr := fun | .chosenX => xVal | v => v } } : AstTransform).mapPlayerOp
        (.bolster .you .chosenX) =
      .bolster .you xVal := by
  simp [AstTransform.mapPlayerOp, ExprTransform.mapPlayerExpr, ExprTransform.mapValueExpr,
    ExprTransform.mapPlayerExprLeaf, ExprTransform.mapValueExprLeaf, ExprFold.valueExprSingleObj?]

namespace Game

/-! ### CR 701.39a `leastToughnessCreatures` Soundness, Completeness, & Scope -/

private theorem foldl_min_le_init {α : Type} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => min acc (f x)) init ≤ init := by
  induction l generalizing init with
  | nil => exact Int.le_refl _
  | cons a rest ih =>
    exact Int.le_trans (ih (min init (f a))) (Int.min_le_left init (f a))

private theorem foldl_min_le_mem {α : Type} (f : α → Int) (l : List α) (init : Int)
    {x : α} (hx : x ∈ l) :
    l.foldl (fun acc y => min acc (f y)) init ≤ f x := by
  induction l generalizing init with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Int.le_trans (foldl_min_le_init f rest (min init (f x))) (Int.min_le_right init (f x))
    · exact ih (min init (f a)) hrest

private theorem le_foldl_min {α : Type} (f : α → Int) (l : List α) (init b : Int)
    (hinit : b ≤ init) (hall : ∀ x ∈ l, b ≤ f x) :
    b ≤ l.foldl (fun acc y => min acc (f y)) init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    apply ih (min init (f a))
    · exact Int.le_min.mpr ⟨hinit, hall a List.mem_cons_self⟩
    · intro x hx
      exact hall x (List.mem_cons_of_mem a hx)

private theorem foldl_min_eq_exists {α : Type} (f : α → Int) (l : List α) (a0 : α) (ha0 : a0 ∈ l) :
    ∃ m ∈ l, f m = l.foldl (fun acc y => min acc (f y)) (f a0) := by
  suffices ∀ (xs : List α) (cur : α) (hcur : cur ∈ l),
      (∀ x ∈ xs, x ∈ l) →
      ∃ m ∈ l, f m = xs.foldl (fun acc y => min acc (f y)) (f cur) from
    this l a0 ha0 (fun _ hx => hx)
  intro xs
  induction xs with
  | nil =>
    intro cur hcur _
    exact ⟨cur, hcur, rfl⟩
  | cons a rest ih =>
    intro cur hcur hsub
    simp only [List.foldl_cons]
    have ha : a ∈ l := hsub a List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ l := fun x hx => hsub x (List.mem_cons_of_mem a hx)
    by_cases hle : f cur ≤ f a
    · have hmin : min (f cur) (f a) = f cur := Int.min_eq_left hle
      rw [hmin]
      exact ih cur hcur hrest
    · have hmin : min (f cur) (f a) = f a := Int.min_eq_right (Int.le_of_lt (Int.lt_of_not_ge hle))
      rw [hmin]
      exact ih a ha hrest

/-- CR 701.39a exact characterization: `o` belongs to `g.leastToughnessCreatures p` iff
`o` is a creature controlled by `p` on the battlefield whose Layer-7 signed toughness is
`≤` the Layer-7 signed toughness of every creature controlled by `p`. -/
theorem leastToughnessCreatures_mem_iff (g : Game) (p : PlayerId) (o : GameObject) :
    o ∈ g.leastToughnessCreatures p ↔
      o ∈ g.creaturesControlledBy p ∧
        ∀ c ∈ g.creaturesControlledBy p, g.toughness o ≤ g.toughness c := by
  unfold leastToughnessCreatures
  dsimp only
  generalize hcs : g.creaturesControlledBy p = cs
  cases h0 : cs[0]? with
  | none =>
    have hempty : cs.size = 0 := by
      cases hsz : cs.size with
      | zero => rfl
      | succ k =>
        have hlt : 0 < cs.size := by omega
        have hsome : cs[0]? = some cs[0] := Array.getElem?_eq_getElem hlt
        rw [hsome] at h0
        cases h0
    have hno : ∀ x, x ∉ cs := by
      intro x hx
      have hnil := Array.eq_empty_of_size_eq_zero hempty
      subst hnil
      simp at hx
    simp [hno]
  | some first =>
    dsimp only
    have hfirst_mem : first ∈ cs := by
      have hlt : 0 < cs.size := by
        cases hsz : cs.size with
        | zero =>
          have : cs[0]? = none := Array.getElem?_eq_none (by omega)
          rw [this] at h0
          cases h0
        | succ _ => omega
      have hsome : cs[0]? = some cs[0] := Array.getElem?_eq_getElem hlt
      rw [hsome] at h0
      cases h0
      exact Array.getElem_mem hlt
    have hfold_eq :
        cs.foldl (fun acc x => min acc (g.toughness x)) (g.toughness first) =
          cs.toList.foldl (fun acc x => min acc (g.toughness x)) (g.toughness first) :=
      (Array.foldl_toList (f := fun acc x => min acc (g.toughness x)) (init := g.toughness first) (xs := cs)).symm
    constructor
    · intro hmem
      have hf := Array.mem_filter.mp hmem
      have hmem_cs : o ∈ cs := hf.1
      have heq : g.toughness o = cs.foldl (fun acc x => min acc (g.toughness x)) (g.toughness first) := by
        simpa using hf.2
      refine ⟨hmem_cs, fun c hc => ?_⟩
      rw [heq, hfold_eq]
      exact foldl_min_le_mem g.toughness cs.toList (g.toughness first) (Array.mem_toList_iff.mpr hc)
    · rintro ⟨hmem_cs, hmin_all⟩
      apply Array.mem_filter.mpr
      refine ⟨hmem_cs, ?_⟩
      have hle1 : cs.foldl (fun acc x => min acc (g.toughness x)) (g.toughness first) ≤ g.toughness o := by
        rw [hfold_eq]
        exact foldl_min_le_mem g.toughness cs.toList (g.toughness first) (Array.mem_toList_iff.mpr hmem_cs)
      have hle2 : g.toughness o ≤ cs.foldl (fun acc x => min acc (g.toughness x)) (g.toughness first) := by
        rw [hfold_eq]
        exact le_foldl_min g.toughness cs.toList (g.toughness first) (g.toughness o)
          (hmin_all first hfirst_mem)
          (fun x hx => hmin_all x (Array.mem_toList_iff.mp hx))
      have heq : g.toughness o = cs.foldl (fun acc x => min acc (g.toughness x)) (g.toughness first) :=
        Int.le_antisymm hle2 hle1
      simp [heq]

/-- CR 701.39a: `g.leastToughnessCreatures p` is empty iff `p` controls no creatures. -/
theorem leastToughnessCreatures_isEmpty_iff (g : Game) (p : PlayerId) :
    (g.leastToughnessCreatures p).isEmpty = (g.creaturesControlledBy p).isEmpty := by
  unfold leastToughnessCreatures
  dsimp only
  generalize hcs : g.creaturesControlledBy p = cs
  cases h0 : cs[0]? with
  | none =>
    have hsz : cs.size = 0 := by
      cases hs : cs.size with
      | zero => rfl
      | succ k =>
        have hsome : cs[0]? = some cs[0] := Array.getElem?_eq_getElem (by omega)
        rw [hsome] at h0
        cases h0
    simp [Array.isEmpty, hsz]
  | some first =>
    dsimp only
    have hlt : 0 < cs.size := by
      cases hs : cs.size with
      | zero =>
        have : cs[0]? = none := Array.getElem?_eq_none (by omega)
        rw [this] at h0
        cases h0
      | succ _ => omega
    have hfirst_mem : first ∈ cs.toList := by
      have hsome : cs[0]? = some cs[0] := Array.getElem?_eq_getElem hlt
      rw [hsome] at h0
      cases h0
      exact Array.mem_toList_iff.mpr (Array.getElem_mem hlt)
    rcases foldl_min_eq_exists g.toughness cs.toList first hfirst_mem with ⟨m, hm_list, hm_eq⟩
    have hm_cs : m ∈ cs := Array.mem_toList_iff.mp hm_list
    have hfold_eq :
        cs.foldl (fun acc x => min acc (g.toughness x)) (g.toughness first) =
          cs.toList.foldl (fun acc x => min acc (g.toughness x)) (g.toughness first) :=
      (Array.foldl_toList (f := fun acc x => min acc (g.toughness x)) (init := g.toughness first) (xs := cs)).symm
    have hm_in : m ∈ cs.filter (fun o => g.toughness o ==
        cs.foldl (fun acc x => min acc (g.toughness x)) (g.toughness first)) := by
      apply Array.mem_filter.mpr
      refine ⟨hm_cs, ?_⟩
      rw [hfold_eq, hm_eq]
      simp
    have hne_flt : (cs.filter (fun o => g.toughness o ==
        cs.foldl (fun acc x => min acc (g.toughness x)) (g.toughness first))).isEmpty = false := by
      cases hsz : (cs.filter (fun o => g.toughness o ==
          cs.foldl (fun acc x => min acc (g.toughness x)) (g.toughness first))).size with
      | zero =>
        have he := Array.eq_empty_of_size_eq_zero hsz
        rw [he] at hm_in
        simp at hm_in
      | succ _ => simp [Array.isEmpty, hsz]
    have hne_cs : cs.isEmpty = false := by
      cases hsz : cs.size with
      | zero => omega
      | succ _ => simp [Array.isEmpty, hsz]
    rw [hne_flt, hne_cs]

/-- CR 701.39a: any two creatures in `g.leastToughnessCreatures p` are tied with identical
Layer-7 toughness. -/
theorem leastToughnessCreatures_eq_toughness (g : Game) (p : PlayerId) {a b : GameObject}
    (ha : a ∈ g.leastToughnessCreatures p) (hb : b ∈ g.leastToughnessCreatures p) :
    g.toughness a = g.toughness b := by
  have ⟨ha_cs, ha_min⟩ := (leastToughnessCreatures_mem_iff g p a).mp ha
  have ⟨hb_cs, hb_min⟩ := (leastToughnessCreatures_mem_iff g p b).mp hb
  exact Int.le_antisymm (ha_min b hb_cs) (hb_min a ha_cs)

/-- CR 701.39a: a creature whose Layer-7 toughness strictly exceeds another creature
controlled by `p` is excluded from `g.leastToughnessCreatures p`. -/
theorem not_mem_leastToughnessCreatures_of_lt (g : Game) (p : PlayerId) {a b : GameObject}
    (ha : a ∈ g.creaturesControlledBy p) (hlt : g.toughness a < g.toughness b) :
    b ∉ g.leastToughnessCreatures p := by
  intro hb
  have ⟨_, hb_min⟩ := (leastToughnessCreatures_mem_iff g p b).mp hb
  have hle := hb_min a ha
  omega

private theorem zoneKind_eq_of_beq {a b : ZoneKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem mem_zoneObjects_kind (g : Game) (zk : ZoneKind) {o : GameObject}
    (ho : o ∈ g.zoneObjects zk) : o.zone.kind = zk := by
  unfold zoneObjects at ho
  dsimp only at ho
  split at ho
  · split at ho
    · rcases Array.mem_filterMap.mp ho with ⟨id, _, hid⟩
      cases hfind : g.findObject? id with
      | none => simp [hfind] at hid
      | some obj =>
        simp only [hfind] at hid
        split at hid
        · rename_i hzk
          cases hid
          exact zoneKind_eq_of_beq hzk
        · cases hid
    · have hf := Array.mem_filter.mp ho
      exact zoneKind_eq_of_beq hf.2
  · have hf := Array.mem_filter.mp ho
    exact zoneKind_eq_of_beq hf.2

/-- CR 701.39a / CR 102.3 / CR 702.26b / CR 810.5: every creature in
`g.leastToughnessCreatures p` is on the battlefield, phased in, controlled by `p`,
and a creature after Layer 4. -/
theorem leastToughnessCreatures_mem_bounds (g : Game) (p : PlayerId) {o : GameObject}
    (ho : o ∈ g.leastToughnessCreatures p) :
    o.zone = .battlefield ∧ o.status.phasedOut = false ∧
      g.controlledBy o p = true ∧ g.isCreature o = true := by
  have hcs : o ∈ g.creaturesControlledBy p :=
    ((leastToughnessCreatures_mem_iff g p o).mp ho).1
  unfold creaturesControlledBy at hcs
  have h1 := Array.mem_filter.mp hcs
  have hperm : o ∈ g.permanentsOf p := h1.1
  have hcrea : g.isCreature o = true := h1.2
  unfold permanentsOf at hperm
  have h2 := Array.mem_filter.mp hperm
  have hbf : o ∈ g.battlefield := h2.1
  have hctrl : g.controlledBy o p = true := h2.2
  unfold battlefield at hbf
  have h3 := Array.mem_filter.mp hbf
  have hzk : o.zone.kind = .battlefield := mem_zoneObjects_kind g .battlefield h3.1
  have hzone : o.zone = .battlefield := by
    cases hz : o.zone <;> simp [Zone.kind, hz] at hzk
    rfl
  have hphased : o.status.phasedOut = false := by
    have := h3.2
    cases hp : o.status.phasedOut <;> simp [hp] at this
    rfl
  exact ⟨hzone, hphased, hctrl, hcrea⟩

/-! ### CR 701.39a / CR 101.4 `stepBolsterPut` & `stepBolsterChoose` Contracts -/

/-- `stepBolsterPut` with no chosen creatures leaves `g` unchanged and returns
`succeeded := false`. -/
theorem stepBolsterPut_empty (g : Game) (n : Nat) (cause : EventCause) :
    g.stepBolsterPut #[] n cause = (g, { objects := #[], succeeded := false }) := by
  simp [stepBolsterPut]

/-- CR 122.6 / CR 614.1: `stepBolsterPut` with `n = 0` emits no counter events and leaves
`g` completely unchanged while still delivering live chosen creature IDs. -/
theorem stepBolsterPut_zero_state (g : Game) (chosen : Array (PlayerId × ObjectId))
    (cause : EventCause) :
    (g.stepBolsterPut chosen 0 cause).1 = g := by
  simp [stepBolsterPut]

/-- CR 701.39a / CR 608.2c / CR 609.3 / CR 800.4a: `stepBolsterPut` retains every chosen
creature still on the battlefield in `StepOutcome.objects` (and marks `succeeded = true`)
even when the player `p` who chose it has subsequently left the game (e.g., a stolen
creature that returned to its owner when `p`'s control effect ended). -/
theorem stepBolsterPut_keeps_battlefield_of_departed_chooser
    (g : Game) (p : PlayerId) (cid : ObjectId) (o : GameObject)
    (n : Nat) (cause : EventCause)
    (_hdeparted : g.stillInGame p = false)
    (hfind : g.findObject? cid = some o)
    (hbf : o.isOnBattlefield = true) :
    (g.stepBolsterPut #[(p, cid)] n cause).2 = { objects := #[cid], succeeded := true } := by
  unfold stepBolsterPut
  dsimp only
  have hflt : (#[(p, cid)].filter fun (_, id) => (g.findObject? id).any (·.isOnBattlefield)) = #[(p, cid)] := by
    simp [hfind, hbf]
  simp only [hflt]
  split <;> simp

/-- `stepBolsterChoose` with no remaining players and no prior choices leaves `g` unchanged
and returns `some { objects := #[], succeeded := false }`. -/
theorem stepBolsterChoose_empty (g : Game) (n : Nat) (cause : EventCause) :
    g.stepBolsterChoose #[] n cause #[] =
      (g, some { objects := #[], succeeded := false }) := by
  simp [stepBolsterChoose, stepBolsterPut, Std.Legacy.Range.forIn_eq_forIn_range']

/-- CR 800.4a: `stepBolsterChoose` for a single departed player leaves `g` unchanged. -/
theorem stepBolsterChoose_not_stillInGame (g : Game) (p : PlayerId) (n : Nat)
    (cause : EventCause) (hdead : g.stillInGame p = false) :
    g.stepBolsterChoose #[p] n cause #[] =
      (g, some { objects := #[], succeeded := false }) := by
  simp [stepBolsterChoose, stepBolsterPut, hdead, Std.Legacy.Range.forIn_eq_forIn_range']

/-- CR 701.39a: if `p` controls no creatures, `stepBolsterChoose #[p] n cause #[]` does
nothing (no prompt, no counters, `succeeded := false`). -/
theorem stepBolsterChoose_no_creatures (g : Game) (p : PlayerId) (n : Nat)
    (cause : EventCause) (hnone : (g.creaturesControlledBy p).isEmpty = true) :
    g.stepBolsterChoose #[p] n cause #[] =
      (g, some { objects := #[], succeeded := false }) := by
  have htied : (g.leastToughnessCreatures p).isEmpty = true := by
    rw [leastToughnessCreatures_isEmpty_iff, hnone]
  have hnil : g.leastToughnessCreatures p = #[] :=
    Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty] using htied)
  cases hlive : g.stillInGame p
  · exact stepBolsterChoose_not_stillInGame g p n cause hlive
  · simp [stepBolsterChoose, stepBolsterPut, hlive, hnil, Std.Legacy.Range.forIn_eq_forIn_range']

/-- CR 701.39a: if `p` is still in the game and has a unique least-toughness creature `o`,
`stepBolsterChoose #[p] n cause #[]` auto-selects `o.id` without opening a prompt and
delegates directly to `stepBolsterPut #[(p, o.id)] n cause`. -/
theorem stepBolsterChoose_unique_auto (g : Game) (p : PlayerId) (n : Nat)
    (cause : EventCause) (o : GameObject)
    (hlive : g.stillInGame p = true)
    (huniq : g.leastToughnessCreatures p = #[o]) :
    g.stepBolsterChoose #[p] n cause #[] =
      let (g', ov) := g.stepBolsterPut #[(p, o.id)] n cause
      (g', some ov) := by
  simp [stepBolsterChoose, hlive, huniq, Std.Legacy.Range.forIn_eq_forIn_range']

/-- CR 701.39a: if `p` is still in the game and controls two or more creatures tied for
least toughness, `stepBolsterChoose #[p] n cause #[]` opens an interactive
`.chooseBolsterTarget` prompt over all tied creatures and returns `none` for `StepOutcome`. -/
theorem stepBolsterChoose_tie_prompts (g : Game) (p : PlayerId) (n : Nat)
    (cause : EventCause)
    (hlive : g.stillInGame p = true)
    (htie : (g.leastToughnessCreatures p).size ≥ 2) :
    g.stepBolsterChoose #[p] n cause #[] =
      (g.beginResolutionChoice p
        (.chooseObjects {
          candidates := (g.leastToughnessCreatures p).map (·.id)
          prompt := s!"choose a creature you control with the least toughness to bolster {n}"
          policy := .range 1 1 false
          defaultPick := .first 1
          action := .chooseBolsterTarget p n cause #[] #[]
          liveZone? := some .battlefield
        })
        s!"{g.playerName p} chooses a creature with the least toughness to bolster {n}",
       none) := by
  have hne : g.leastToughnessCreatures p ≠ #[] := by
    intro h
    rw [h] at htie
    simp at htie
  have hne1 : (g.leastToughnessCreatures p).size ≠ 1 := by omega
  simp [stepBolsterChoose, hlive, hne, hne1, Std.Legacy.Range.forIn_eq_forIn_range']

end Game
end Mtg.Engine
