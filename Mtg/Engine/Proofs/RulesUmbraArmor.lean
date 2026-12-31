import Mtg.Engine.Game.ResolutionHelpers
import Mtg.Engine.Proofs.RulesUmbraArmorLayer6

/-!
# CR 702.89 Umbra Armor Rule Proofs (`Mtg.Engine.Proofs.RulesUmbraArmor`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 702.89
(Umbra armor)** (subrule **CR 702.89a** on the 6 November 2026 Comprehensive
Rules, with canonical Oracle name `"umbra armor"` per **CR 702.89b**) and its
interactions with CR 101.2, CR 113.6, CR 113.7a, CR 122.1b–c,
CR 612.2 / 613.1a,c,d,f, CR 614.1 / 614.6, CR 616.1, CR 701.8a,
CR 701.19a, CR 702.12b, CR 702.26b, CR 702.178b, and CR 708.2a:

- Re-exports `Mtg.Engine.Proofs.RulesUmbraArmorLayer6` (AST, canonical name
  `"umbra armor"`, parsing, tag matching, `KeywordAbility.expand`, Layer-3
  text-change invariance, CR 702.89a / 616.1 / 614.6 single-instance
  deduplication, CR 122.1b counter absence, CR 702.178b battlefield-only scope,
  face-down masking, Layer-6 grants/removals/`cantHaveKeywords`, and
  `Game.snapshot` consistency).
- **Aura qualification (`Game.isUmbraArmorAuraFor`, `Game.umbraArmorAurasFor`)**:
  exact biconditional verifying battlefield/phased-in presence (CR 113.6 / 702.26b),
  Layer-4 Aura status (CR 702.89a / 613.1d, excluding Equipment and non-Auras),
  attachment to the target permanent (`a.attachedTo = some hostId`, excluding
  unattached, player-attached, and other-host Auras), and equivalence between
  `Keyword.umbraArmor` and explicit CR 702.89a `.replacement none .umbraArmor`
  static wording.
- **CR 616.1 replacement candidates & non-commutativity (`Game.destroyReplacementSpecs`,
  `Game.classifyReplKind`, `Game.replacementPairCommutes`)**: exact `.umbraArmorDestroy`
  spec construction with `affectedPlayer = affected` (the enchanted permanent's
  controller), single-spec-per-Aura emission (CR 702.89a / 616.1 / 614.6), and strict
  non-commutativity between distinct Umbra armor Auras as well as between Umbra
  armor and regeneration shields (CR 701.19a), shield counters (CR 122.1c), and
  counter-removal destroy saves.
- **CR 702.89a / 702.12b / 616.1 `Game.destroyPermanent` & `Game.destroyPermanentReplace`
  contracts**: indestructible host immunity (never consumes or destroys an attached
  Umbra armor Aura), marked-damage clearing (`applyDamageEvent_markedCleared_sets_damage_zero`),
  single Umbra armor Aura replacement (both indestructible-Aura survival and full
  non-indestructible Aura destruction via `moveToOwnerGraveyard` with `verb := some .destroy`),
  and dual Umbra armor Aura CR 616.1 interactive prompt targeting the enchanted
  permanent's controller.
- **CR 701.8a / 702.89a simultaneous batch ordering & deduplication
  (`Game.orderDestroyIdsForUmbra`, `Game.eventCauseHasUmbraAura`,
  `Game.auraDestroyedByUmbraInOpenBatch`)**: empty/singleton preservation,
  host-before-attached-Aura ordering for simultaneous destruction (e.g., *Planar
  Cleansing*), nested `EventCause.replaced` matching, and open-batch guard.
-/

namespace Mtg.Engine
namespace Game

private local instance instLawfulBEqObjectIdUa : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdUa : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private theorem umbraReplId_beq_self (id : ObjectId) :
    (({ kind := .umbraArmorDestroy, object := some id } : ReplacementId) ==
     { kind := .umbraArmorDestroy, object := some id }) = true := by
  unfold BEq.beq instBEqReplacementId
  simp only [instBEqReplacementId.beq, Bool.and_eq_true]
  refine ⟨by decide, ?_, rfl, rfl, rfl, rfl, rfl⟩
  change (id == id) = true
  exact beq_self_eq_true id

private theorem umbraReplId_beq_ne (id1 id2 : ObjectId) (hne : id1 ≠ id2) :
    (({ kind := .umbraArmorDestroy, object := some id1 } : ReplacementId) ==
     { kind := .umbraArmorDestroy, object := some id2 }) = false := by
  have hobj : (id1 == id2) = false := by
    cases h : (id1 == id2) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp h) hne
  unfold BEq.beq instBEqReplacementId
  simp [instBEqReplacementId.beq, hobj]

/-! ### 1. CR 702.89a / 113.6 / 702.26b — Aura Qualification (`isUmbraArmorAuraFor` & `umbraArmorAurasFor`) -/

/-- CR 702.89a: Exact biconditional for `Game.isUmbraArmorAuraFor`: `a` qualifies for
`hostId` iff `a` is a phased-in battlefield permanent, is an Aura in Layer 4, is attached
to `hostId`, and has either `Keyword.umbraArmor` in Layer 6 or an active explicit
CR 702.89a `.replacement cond? .umbraArmor` static ability. -/
theorem isUmbraArmorAuraFor_iff (g : Game) (hostId : ObjectId) (a : GameObject) :
    g.isUmbraArmorAuraFor hostId a = true ↔
      a.isOnBattlefield = true ∧
      g.isAura a = true ∧
      a.attachedTo = some hostId ∧
      (g.hasUmbraArmor a = true ∨ g.hasActiveUmbraArmorStatic a = true) := by
  unfold isUmbraArmorAuraFor
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc]

/-- CR 113.6 / 702.26b / 702.89a: Any object not phased-in on the battlefield (including
cards in hand, graveyard, stack, exile, library, command zone, or phased-out Auras) never
qualifies as an Umbra armor Aura. -/
theorem isUmbraArmorAuraFor_false_of_not_onBattlefield (g : Game) (hostId : ObjectId)
    (a : GameObject) (hnot : a.isOnBattlefield = false) :
    g.isUmbraArmorAuraFor hostId a = false := by
  unfold isUmbraArmorAuraFor
  simp [hnot]

/-- CR 702.89a / 613.1d: Non-Aura permanents (such as Equipment attached to a creature)
never provide Umbra armor even if granted `Keyword.umbraArmor`. -/
theorem isUmbraArmorAuraFor_false_of_not_aura (g : Game) (hostId : ObjectId)
    (a : GameObject) (hnot : g.isAura a = false) :
    g.isUmbraArmorAuraFor hostId a = false := by
  unfold isUmbraArmorAuraFor
  simp [hnot]

/-- CR 702.89a: An unattached or player-attached Aura (`a.attachedTo = none`) never
qualifies as an Umbra armor Aura for any permanent. -/
theorem isUmbraArmorAuraFor_false_of_unattached (g : Game) (hostId : ObjectId)
    (a : GameObject) (hun : a.attachedTo = none) :
    g.isUmbraArmorAuraFor hostId a = false := by
  unfold isUmbraArmorAuraFor
  simp [hun]

/-- CR 702.89a: An Aura attached to a different permanent (`otherId ≠ hostId`) never
qualifies as an Umbra armor Aura for `hostId`. -/
theorem isUmbraArmorAuraFor_false_of_other_host (g : Game) (hostId otherId : ObjectId)
    (a : GameObject) (hatt : a.attachedTo = some otherId) (hne : otherId ≠ hostId) :
    g.isUmbraArmorAuraFor hostId a = false := by
  unfold isUmbraArmorAuraFor
  have hbeq : (some otherId == some hostId) = false := by
    cases h : (some otherId == some hostId) with
    | false => rfl
    | true =>
      have heq : some otherId = some hostId := beq_iff_eq.mp h
      exact absurd (Option.some.inj heq) hne
  simp [hatt, hbeq]

/-- CR 702.89a: Any phased-in battlefield Aura attached to `hostId` with `Keyword.umbraArmor`
in Layer 6 qualifies for `hostId`. -/
theorem isUmbraArmorAuraFor_of_hasUmbraArmor (g : Game) (hostId : ObjectId) (a : GameObject)
    (hbf : a.isOnBattlefield = true) (haura : g.isAura a = true)
    (hatt : a.attachedTo = some hostId) (hkw : g.hasUmbraArmor a = true) :
    g.isUmbraArmorAuraFor hostId a = true :=
  (isUmbraArmorAuraFor_iff g hostId a).mpr ⟨hbf, haura, hatt, Or.inl hkw⟩

/-- CR 702.89a: Any phased-in battlefield Aura attached to `hostId` with an active explicit
`.replacement cond? .umbraArmor` static ability qualifies for `hostId` (keyword ↔ explicit
CR 702.89a wording equivalence). -/
theorem isUmbraArmorAuraFor_of_explicit_static (g : Game) (hostId : ObjectId) (a : GameObject)
    (hbf : a.isOnBattlefield = true) (haura : g.isAura a = true)
    (hatt : a.attachedTo = some hostId) (hst : g.hasActiveUmbraArmorStatic a = true) :
    g.isUmbraArmorAuraFor hostId a = true :=
  (isUmbraArmorAuraFor_iff g hostId a).mpr ⟨hbf, haura, hatt, Or.inr hst⟩

/-- CR 702.89a: An unconditional explicit `.replacement none .umbraArmor` static ability in
`g.staticAbilities a` makes `g.hasActiveUmbraArmorStatic a = true`. -/
theorem hasActiveUmbraArmorStatic_of_mem (g : Game) (a : GameObject)
    (hmem : StaticAbility.replacement none .umbraArmor ∈ g.staticAbilities a) :
    g.hasActiveUmbraArmorStatic a = true := by
  unfold hasActiveUmbraArmorStatic
  rw [Array.any_eq_true]
  rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, hget⟩
  refine ⟨i, hi, ?_⟩
  rw [hget]
  simp [StaticReplacementSpec.flatten]

/-- CR 702.89a / 702.26b: Exact membership characterization of `Game.umbraArmorAurasFor`:
`a ∈ g.umbraArmorAurasFor hostId` iff `a` is a phased-in battlefield permanent qualifying
for `hostId`. -/
theorem umbraArmorAurasFor_mem_iff (g : Game) (hostId : ObjectId) (a : GameObject) :
    a ∈ g.umbraArmorAurasFor hostId ↔
      a ∈ g.battlefield ∧ g.isUmbraArmorAuraFor hostId a = true := by
  unfold umbraArmorAurasFor
  exact Array.mem_filter

/-! ### 2. CR 616.1 — Non-Commutativity & Replacement Candidate Contracts -/

/-- CR 616.1 / 702.89a: `ReplacementKind.umbraArmorDestroy` classifies as `.other`
(non-commuting with every other destruction replacement). -/
theorem classifyReplKind_umbraArmorDestroy (oid aid : ObjectId) :
    classifyReplKind (.umbraArmorDestroy oid aid) = .other := rfl

/-- CR 616.1 / 702.89a: Two Umbra armor replacement effects (from two Auras enchanting the
same permanent) never commute, so the affected permanent's controller chooses which Aura
is destroyed. -/
theorem replacementPairCommutes_umbraArmor_pair
    (s1 s2 : ReplacementSpec) (oid aid1 aid2 : ObjectId)
    (hk1 : s1.kind = .umbraArmorDestroy oid aid1)
    (hk2 : s2.kind = .umbraArmorDestroy oid aid2) :
    replacementPairCommutes (.replacement s1) (.replacement s2) = false := by
  unfold replacementPairCommutes
  dsimp only
  rw [hk1, hk2]
  rfl

/-- CR 616.1 / 701.19a / 702.89a: Umbra armor and a regeneration shield on the same
permanent do not commute, so the affected permanent's controller chooses which applies. -/
theorem replacementPairCommutes_umbraArmor_regenerate
    (s1 s2 : ReplacementSpec) (oid aid : ObjectId)
    (hk1 : s1.kind = .umbraArmorDestroy oid aid)
    (hk2 : s2.kind = .regenerateDestroy oid) :
    replacementPairCommutes (.replacement s1) (.replacement s2) = false := by
  unfold replacementPairCommutes
  dsimp only
  rw [hk1, hk2]
  rfl

/-- CR 616.1 / 122.1c / 702.89a: Umbra armor and a shield counter on the same permanent do
not commute, so the affected permanent's controller chooses which applies. -/
theorem replacementPairCommutes_umbraArmor_shieldCounter
    (s1 s2 : ReplacementSpec) (oid aid : ObjectId)
    (hk1 : s1.kind = .umbraArmorDestroy oid aid)
    (hk2 : s2.kind = .shieldCounterDestroy oid) :
    replacementPairCommutes (.replacement s1) (.replacement s2) = false := by
  unfold replacementPairCommutes
  dsimp only
  rw [hk1, hk2]
  rfl

/-- CR 616.1 / 702.89a: Umbra armor and a counter-removal destroy save on the same
permanent do not commute. -/
theorem replacementPairCommutes_umbraArmor_saveFromDestroy
    (s1 s2 : ReplacementSpec) (oid aid : ObjectId) (k : CounterKind)
    (hk1 : s1.kind = .umbraArmorDestroy oid aid)
    (hk2 : s2.kind = .saveFromDestroyRemoveCounters oid k) :
    replacementPairCommutes (.replacement s1) (.replacement s2) = false := by
  unfold replacementPairCommutes
  dsimp only
  rw [hk1, hk2]
  rfl

private theorem forIn_list_push_map {α β : Type} (xs : List α) (init : Array β) (f : α → β) :
    (forIn (m := Id) xs init (fun a acc => pure (ForInStep.yield (acc.push (f a))))) =
      init ++ (xs.map f).toArray := by
  induction xs generalizing init with
  | nil => simp; rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, pure_bind, List.map_cons]
    rw [ih (init.push (f a))]
    apply Array.ext'
    simp

private theorem forIn_array_push_map {α β : Type} (xs : Array α) (init : Array β) (f : α → β) :
    (forIn (m := Id) xs init (fun a acc => pure (ForInStep.yield (acc.push (f a))))) =
      init ++ xs.map f := by
  rcases xs with ⟨ls⟩
  simpa using forIn_list_push_map ls init f

/-- CR 616.1 / 702.89a: When `o` has no regeneration shield, shield counter, counter-save
replacement, or active destruction replacement effects, `Game.destroyReplacementSpecs`
produces exactly one `.umbraArmorDestroy` replacement spec per Aura in
`checkG.umbraArmorAurasFor o.id`, with `affectedPlayer := affected` (the enchanted
permanent's controller) and `id := { kind := .umbraArmorDestroy, object := some aura.id }`. -/
theorem destroyReplacementSpecs_eq_umbraAuras (g checkG : Game) (checkO o : GameObject)
    (ctrl : Option PlayerId) (affected : PlayerId) (cantBeRegenerated : Bool)
    (hregen : o.status.regenerationShields = 0)
    (hshield : o.status.shield = 0)
    (hsave : g.saveFromDestroyCounterKind? o = none)
    (heffs : g.activeEffects = #[]) :
    g.destroyReplacementSpecs checkG checkO o ctrl affected cantBeRegenerated =
      (checkG.umbraArmorAurasFor o.id).map (fun aura =>
        ({ id := { kind := .umbraArmorDestroy, object := some aura.id }
           source := some aura.id
           controller := checkG.controllerOf aura
           affectedPlayer := affected
           kind := .umbraArmorDestroy o.id aura.id } : ReplacementSpec)) := by
  unfold destroyReplacementSpecs
  simp only [hregen, hshield, hsave, heffs, Nat.lt_irrefl, decide_false, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  have h1 := forIn_array_push_map (checkG.umbraArmorAurasFor o.id) #[] (fun aura =>
    ({ id := { kind := .umbraArmorDestroy, object := some aura.id }
       source := some aura.id
       controller := checkG.controllerOf aura
       affectedPlayer := affected
       kind := .umbraArmorDestroy o.id aura.id } : ReplacementSpec))
  have hempty :
      ∀ (s : Array ReplacementSpec)
        (body : EffectId × ContinuousEffectSpec → Array ReplacementSpec → Id (ForInStep (Array ReplacementSpec))),
        (forIn (m := Id) (#[] : Array (EffectId × ContinuousEffectSpec)) s body) = s := by
    intro s body
    simp; rfl
  simp only [Id.run, Bind.bind, Pure.pure]
  change (forIn (m := Id) (#[] : Array (EffectId × ContinuousEffectSpec))
      (forIn (m := Id) (checkG.umbraArmorAurasFor o.id) #[]
        (fun aura acc => pure (ForInStep.yield (acc.push ({
          id := { kind := .umbraArmorDestroy, object := some aura.id }
          source := some aura.id
          controller := checkG.controllerOf aura
          affectedPlayer := affected
          kind := .umbraArmorDestroy o.id aura.id } : ReplacementSpec)))))
      _) = _
  rw [hempty, h1, Array.empty_append]

private theorem foldl_min_const (xs : List ReplacementCandidate) (init : Nat)
    (hinit : 5 ≤ init) (hrank : ∀ c ∈ xs, c.tier.rank = 5) :
    xs ≠ [] → xs.foldl (fun m (c : ReplacementCandidate) => min m c.tier.rank) init = 5 := by
  induction xs generalizing init with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _
    have ha : a.tier.rank = 5 := hrank a (List.Mem.head _)
    simp only [List.foldl_cons, ha, Nat.min_eq_right hinit]
    cases rest with
    | nil => rfl
    | cons b rest' =>
      exact ih 5 (Nat.le_refl 5) (fun c hc => hrank c (List.Mem.tail _ hc)) (by simp)

private theorem list_filter_of_all_true {α : Type} (xs : List α) (p : α → Bool)
    (hall : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, hall a (List.Mem.head _), ↓reduceIte]
    exact congrArg (a :: ·) (ih fun x hx => hall x (List.Mem.tail _ hx))

private theorem selectNextReplacementStep_of_rank_five (g : Game)
    (xs : Array ReplacementCandidate) (hpos : 0 < xs.size)
    (hrank : ∀ c ∈ xs, c.tier.rank = 5)
    (horder : g.replacementOrder = #[]) :
    let effectivePlayer (c : ReplacementCandidate) : PlayerId :=
      if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer
    let chooser? := g.apnapPlayers.find? (fun p => xs.any (fun c => effectivePlayer c == p))
    let chooser := chooser?.getD (effectivePlayer (xs[0]'hpos))
    let pool :=
      match chooser? with
      | some p => xs.filter (fun c => effectivePlayer c == p)
      | none => xs
    g.selectNextReplacementStep xs #[] g.replacementOrder =
      selectReplacementFromPool pool chooser #[] := by
  have h1 : xs.filter (fun (c : ReplacementCandidate) => !(#[] : Array ReplacementId).contains c.id) = xs := by
    simp
  have hmin : xs.foldl (fun m (c : ReplacementCandidate) => min m c.tier.rank) 100 = 5 := by
    rw [← Array.foldl_toList]
    apply foldl_min_const xs.toList 100 (by decide)
    · intro c hc; exact hrank c (Array.mem_toList_iff.mp hc)
    · intro hnil
      have : xs.size = 0 := by rw [← Array.length_toList, hnil]; rfl
      omega
  have h2 : xs.filter (fun (c : ReplacementCandidate) => c.tier.rank == 5) = xs := by
    apply Array.ext'
    rw [Array.toList_filter]
    exact list_filter_of_all_true xs.toList (fun c => c.tier.rank == 5) fun c hc =>
      beq_iff_eq.mpr (hrank c (Array.mem_toList_iff.mp hc))
  have hinTierEq :
      xs.filter (fun (c : ReplacementCandidate) =>
        c.tier.rank == xs.foldl (fun m (c : ReplacementCandidate) => min m c.tier.rank) 100) = xs := by
    rw [hmin]
    exact h2
  unfold selectNextReplacementStep
  rw [horder]
  generalize hu : xs.filter (fun (c : ReplacementCandidate) => !(#[] : Array ReplacementId).contains c.id) = u
  rw [h1] at hu
  subst hu
  simp only [hpos, ↓reduceDIte]
  let effectivePlayer (c : ReplacementCandidate) : PlayerId :=
    if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer
  have hcongr : ∀ (t : Array ReplacementCandidate) (ht : 0 < t.size), t = xs →
      selectReplacementFromPool
        (match g.apnapPlayers.find? (fun p => t.any (fun c => effectivePlayer c == p)) with
         | some p => t.filter (fun c => effectivePlayer c == p)
         | none => t)
        ((g.apnapPlayers.find? (fun p => t.any (fun c => effectivePlayer c == p))).getD
          (effectivePlayer (t[0]'ht)))
        #[] =
      selectReplacementFromPool
        (match g.apnapPlayers.find? (fun p => xs.any (fun c => effectivePlayer c == p)) with
         | some p => xs.filter (fun c => effectivePlayer c == p)
         | none => xs)
        ((g.apnapPlayers.find? (fun p => xs.any (fun c => effectivePlayer c == p))).getD
          (effectivePlayer (xs[0]'hpos)))
        #[] := by
    intro t ht hteq
    subst hteq
    rfl
  exact hcongr _ _ hinTierEq

private theorem selectNextReplacementStep_singleton_umbra (g : Game) (o aura : GameObject)
    (horder : g.replacementOrder = #[]) :
    let spec : ReplacementSpec :=
      { id := { kind := .umbraArmorDestroy, object := some aura.id }
        source := some aura.id
        controller := g.controllerOf aura
        affectedPlayer := (g.controllerOf o).getD o.owner
        kind := .umbraArmorDestroy o.id aura.id }
    g.selectNextReplacementStep #[(ReplacementOrPrevention.replacement spec).toCandidate] #[]
        g.replacementOrder =
      .chosen (ReplacementOrPrevention.replacement spec).toCandidate #[] := by
  dsimp only
  let affected := (g.controllerOf o).getD o.owner
  let spec : ReplacementSpec :=
    { id := { kind := .umbraArmorDestroy, object := some aura.id }
      source := some aura.id
      controller := g.controllerOf aura
      affectedPlayer := affected
      kind := .umbraArmorDestroy o.id aura.id }
  let cand := (ReplacementOrPrevention.replacement spec).toCandidate
  have hself : (cand.id == cand.id) = true := umbraReplId_beq_self aura.id
  have hnotPrompt1 : (cand.id.kind == .asEntersChooseCreatureTypePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersChooseCreatureTypePrompt) = false by decide
  have hnotPrompt1p : (cand.id.kind == .asEntersChoosePlaneswalkerTypePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersChoosePlaneswalkerTypePrompt) = false by decide
  have hnotPrompt2 : (cand.id.kind == .asEntersChooseCardNamePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersChooseCardNamePrompt) = false by decide
  have hnotPrompt3 : (cand.id.kind == .asEntersChooseAnyCardNamePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersChooseAnyCardNamePrompt) = false by decide
  have hnotPrompt4 : (cand.id.kind == .asEntersPayLifePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersPayLifePrompt) = false by decide
  have hselPool : ∀ ch : PlayerId, selectReplacementFromPool #[cand] ch #[] = .chosen cand #[] := by
    intro ch
    unfold selectReplacementFromPool
    simp [hself, hnotPrompt1, hnotPrompt1p, hnotPrompt2, hnotPrompt3, hnotPrompt4]
  have hrank : ∀ c ∈ (#[cand] : Array ReplacementCandidate), c.tier.rank = 5 := by
    intro c hc
    simp only [Array.mem_singleton] at hc
    subst hc
    rfl
  rw [selectNextReplacementStep_of_rank_five g #[cand] (by simp) hrank horder]
  dsimp only
  have hpool :
      (match g.apnapPlayers.find? (fun p =>
          #[cand].any (fun c =>
            (if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer) == p)) with
       | some p =>
         #[cand].filter (fun c =>
           (if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer) == p)
       | none => #[cand]) = #[cand] := by
    cases hfind : g.apnapPlayers.find? (fun p =>
        #[cand].any (fun c =>
          (if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer) == p)) with
    | none => rfl
    | some p =>
      have hp := Array.find?_some hfind
      simp at hp
      simp [hp]
  rw [hpool]
  exact hselPool _

private theorem runReplacementLoopPure_singleton_umbra (g : Game) (o aura : GameObject)
    (horder : g.replacementOrder = #[]) :
    let spec : ReplacementSpec :=
      { id := { kind := .umbraArmorDestroy, object := some aura.id }
        source := some aura.id
        controller := g.controllerOf aura
        affectedPlayer := (g.controllerOf o).getD o.owner
        kind := .umbraArmorDestroy o.id aura.id }
    g.runReplacementLoopPure (none : Option ReplacementId)
      (fun _ => (#[spec].map fun s => ((ReplacementOrPrevention.replacement s).toCandidate, ())))
      (fun _ chosen _ => some chosen.id) (maxSteps := 1) =
    { state := some { kind := .umbraArmorDestroy, object := some aura.id }
      applied := #[{ kind := .umbraArmorDestroy, object := some aura.id }]
      choice? := none
      remainingOrder := #[] } := by
  dsimp only
  unfold runReplacementLoopPure runReplacementLoop runReplacementLoopGo
  dsimp only
  have hmap :
      ((#[({ id := { kind := .umbraArmorDestroy, object := some aura.id }
             source := some aura.id
             controller := g.controllerOf aura
             affectedPlayer := (g.controllerOf o).getD o.owner
             kind := .umbraArmorDestroy o.id aura.id } : ReplacementSpec)].map
        fun s => ((ReplacementOrPrevention.replacement s).toCandidate, ())).map Prod.fst) =
      #[(ReplacementOrPrevention.replacement ({
          id := { kind := .umbraArmorDestroy, object := some aura.id }
          source := some aura.id
          controller := g.controllerOf aura
          affectedPlayer := (g.controllerOf o).getD o.owner
          kind := .umbraArmorDestroy o.id aura.id } : ReplacementSpec)).toCandidate] := by
    simp
  rw [hmap, selectNextReplacementStep_singleton_umbra g o aura horder]
  have hself :
      (({ kind := .umbraArmorDestroy, object := some aura.id } : ReplacementId) ==
        { kind := .umbraArmorDestroy, object := some aura.id }) = true :=
    umbraReplId_beq_self aura.id
  simp [ReplacementOrPrevention.toCandidate, hself, pushExtraApplied, runReplacementLoopGo]

/-! ### 3. CR 702.89a / 702.12b / 616.1 — `destroyPermanent` & `destroyPermanentReplace` Contracts -/

private theorem logMsg_eq_struct_ua (g : Game) (msg : String) :
    g.logMsg msg =
      { g.pushEvent (GameEvent.engine g.turnNumber (.logMsg msg)) with
        log := g.log.push msg } := by
  unfold logMsg change applyEngineEvent applyChange
  rfl

private theorem logMsg_objects_ua (g : Game) (msg : String) :
    (g.logMsg msg).objects = g.objects := by
  rw [logMsg_eq_struct_ua]; rfl

private theorem recordEvent_battlefieldIds_ua (ix : StateIndex) (e : GameEvent) (evIdx : Nat) :
    (ix.recordEvent e evIdx).battlefieldIds = ix.battlefieldIds := by
  have hflags : (ix.recordEventFlags e).battlefieldIds = ix.battlefieldIds := by
    unfold StateIndex.recordEventFlags
    split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))
  have hstep : ∀ ix0 : StateIndex,
      (match e.change with
        | .rules (.continuousEffect (.created eid _)) =>
          if eid.raw < stateIndexSlotCap then
            { ix0 with effectCreatedSlots := StateIndex.setSlot ix0.effectCreatedSlots eid.raw (evIdx + 1) }
          else
            { ix0 with effectCreatedOverflow := ix0.effectCreatedOverflow.insert eid evIdx }
        | _ => ix0).battlefieldIds = ix0.battlefieldIds := by
    intro ix0
    cases e.change with
    | rules re =>
      cases re with
      | continuousEffect ce =>
        cases ce with
        | created eid _ =>
          dsimp only
          split <;> rfl
        | _ => rfl
      | _ => rfl
    | engine _ => rfl
  unfold StateIndex.recordEvent
  dsimp only
  split
  · exact (hstep _).trans hflags
  · split
    · split
      · exact (hstep _).trans hflags
      · exact (hstep _).trans hflags
    · exact (hstep _).trans hflags

private theorem rebuildEventsLoop_battlefieldIds_ua (ix : StateIndex) (evs : Array GameEvent)
    (i : Nat) :
    (StateIndex.rebuildEventsLoop ix evs i).battlefieldIds = ix.battlefieldIds := by
  unfold StateIndex.rebuildEventsLoop
  split
  · rename_i hlt
    have hstep := recordEvent_battlefieldIds_ua ix evs[i] i
    have ih := rebuildEventsLoop_battlefieldIds_ua (ix.recordEvent evs[i] i) evs (i + 1)
    exact ih.trans hstep
  · rfl
termination_by evs.size - i

private theorem rebuildEvents_battlefieldIds_ua (ix : StateIndex) (evs : Array GameEvent) :
    (ix.rebuildEvents evs).battlefieldIds = ix.battlefieldIds :=
  rebuildEventsLoop_battlefieldIds_ua ix.clearEventCaches evs 0

private theorem logMsg_stateIndex_objFields_ua (g : Game) (msg : String) :
    (g.logMsg msg).stateIndex.objCount = g.stateIndex.objCount ∧
    (g.logMsg msg).stateIndex.objSlots = g.stateIndex.objSlots ∧
    (g.logMsg msg).stateIndex.objOverflow = g.stateIndex.objOverflow ∧
    (g.logMsg msg).stateIndex.battlefieldIds = g.stateIndex.battlefieldIds := by
  rw [logMsg_eq_struct_ua]
  dsimp only
  unfold pushEvent
  dsimp only
  split
  · have h := StateIndex.recordEvent_objFields g.stateIndex
      (GameEvent.engine g.turnNumber (.logMsg msg)) g.events.size
    exact ⟨h.1, h.2.1, h.2.2,
      recordEvent_battlefieldIds_ua g.stateIndex
        (GameEvent.engine g.turnNumber (.logMsg msg)) g.events.size⟩
  · have h := StateIndex.rebuildEvents_objFields g.stateIndex
      (g.events.push (GameEvent.engine g.turnNumber (.logMsg msg)))
    exact ⟨h.1, h.2.1, h.2.2,
      rebuildEvents_battlefieldIds_ua g.stateIndex
        (g.events.push (GameEvent.engine g.turnNumber (.logMsg msg)))⟩

private theorem logMsg_findObject?_ua (g : Game) (msg : String) (id : ObjectId) :
    (g.logMsg msg).findObject? id = g.findObject? id := by
  have hix := logMsg_stateIndex_objFields_ua g msg
  have hobjs := logMsg_objects_ua g msg
  unfold findObject? findObjectIdx? StateIndex.findObjIdx?
  dsimp only
  rw [hobjs, hix.1, hix.2.1, hix.2.2.1]

private theorem logMsg_battlefield_ua (g : Game) (msg : String) :
    (g.logMsg msg).battlefield = g.battlefield := by
  have hix := logMsg_stateIndex_objFields_ua g msg
  have hobjs := logMsg_objects_ua g msg
  unfold battlefield zoneObjects StateIndex.zoneIds?
  dsimp only
  rw [hobjs, hix.1, hix.2.2.2]
  simp only [logMsg_findObject?_ua]

private theorem logMsg_pending_ua (g : Game) (msg : String) :
    (g.logMsg msg).pending = g.pending := by
  rw [logMsg_eq_struct_ua]; rfl

private theorem logMsg_sbaPaused_ua (g : Game) (msg : String) :
    (g.logMsg msg).sbaPaused = g.sbaPaused := by
  rw [logMsg_eq_struct_ua]; rfl

private theorem logMsg_currentBatch_ua (g : Game) (msg : String) :
    (g.logMsg msg).currentBatch = g.currentBatch := by
  rw [logMsg_eq_struct_ua]; rfl

private theorem logMsg_activeEffects_ua (g : Game) (msg : String) :
    (g.logMsg msg).activeEffects = g.activeEffects := by
  rw [logMsg_eq_struct_ua]; rfl

private theorem logMsg_replacementOrder_ua (g : Game) (msg : String) :
    (g.logMsg msg).replacementOrder = g.replacementOrder := by
  rw [logMsg_eq_struct_ua]; rfl

/-- CR 702.89a: Applying `DamageEvent.markedCleared #[o.id]` zeroes `o`'s marked damage
in place while preserving `objects.size`, `currentBatch`, `activeEffects`, and
`sbaPaused`. -/
theorem applyDamageEvent_markedCleared_sets_damage_zero (g : Game) (o : GameObject) (i : Nat)
    (hidx : g.findObjectIdx? o.id = some i) :
    let g' := g.applyDamageEvent (.markedCleared #[o.id])
    ∃ (hi' : i < g'.objects.size),
      (g'.objects[i]'hi').status.damage = 0 ∧
      g'.objects.size = g.objects.size ∧
      g'.currentBatch = g.currentBatch ∧
      g'.activeEffects = g.activeEffects ∧
      g'.sbaPaused = g.sbaPaused := by
  dsimp only
  have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hidx
  have hstep :
      g.applyDamageEvent (.markedCleared #[o.id]) =
        let obj := g.objects[i]'hi
        g.setObjectAt i { obj with status := { obj.status with damage := 0 } } hi rfl rfl := by
    unfold applyDamageEvent
    change (match h : g.findObjectIdx? o.id with
      | some j =>
        let hj : j < g.objects.size := g.findObjectIdx?_lt o.id j h
        let obj := g.objects[j]'hj
        g.setObjectAt j { obj with status := { obj.status with damage := 0 } } hj rfl rfl
      | none => g) = _
    split
    · rename_i j hj
      have hji : j = i := Option.some.inj (hj.symm.trans hidx)
      subst hji
      rfl
    · rename_i hnone
      exact absurd (hnone.symm.trans hidx) (by simp)
  rw [hstep]
  dsimp only
  refine ⟨by simp [setObjectAt, hi], ?_, ?_, ?_, ?_, ?_⟩
  · simp [setObjectAt]
  · simp [setObjectAt]
  · simp [setObjectAt]
  · simp [setObjectAt]
  · unfold setObjectAt sbaPaused; rfl

/-- CR 702.12b / 614.1 / 702.89a: When the enchanted permanent `o` is indestructible
(outside an open batch and not SBA-paused), `Game.destroyPermanent` does NOT apply Umbra
armor—`o` and every Aura enchanting `o` remain completely untouched in `objects`. -/
theorem destroyPermanent_indestructible_preserves_umbra_aura (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hind : g.hasIndestructible o = true) :
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).objects = g.objects ∧
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).battlefield = g.battlefield := by
  have hdest :
      g.destroyPermanent o cause preBattlefield reason cantBeRegenerated =
        g.logMsg s!"{g.name o} is indestructible and isn't destroyed" := by
    unfold destroyPermanent
    simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte]
    change (let (checkG, checkO) :=
        if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then _ else (g, o)
      if checkG.hasIndestructible checkO then
        g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
      else _) = _
    simp only [hnoBatch, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hind]
  rw [hdest]
  exact ⟨logMsg_objects_ua g _, logMsg_battlefield_ua g _⟩

/-- CR 702.89a: When a non-indestructible permanent `o` has no other destruction
replacements and is enchanted by a unique Umbra armor Aura `aura` (with `aura` on the
battlefield and `o` having no marked damage, and `aura` itself indestructible),
`Game.destroyPermanent` replaces destroying `o` with attempting to destroy `aura`—saving
both `o` and the indestructible `aura` while leaving `objects`, `battlefield`, and
`pending` unchanged. -/
theorem destroyPermanent_unique_indestructible_umbra_saves_both (g : Game)
    (o aura : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hnotInd : g.hasIndestructible o = false)
    (hregen : o.status.regenerationShields = 0)
    (hshield : o.status.shield = 0)
    (hsave : g.saveFromDestroyCounterKind? o = none)
    (heffs : g.activeEffects = #[])
    (horder : g.replacementOrder = #[])
    (humbra : g.umbraArmorAurasFor o.id = #[aura])
    (hfindO : g.findObject? o.id = some o)
    (hdmg : o.status.damage = 0)
    (hfindA : g.findObject? aura.id = some aura)
    (hbfA : aura.isOnBattlefield = true)
    (hindA : ∀ (g1 : Game), g1.objects = g.objects → g1.battlefield = g.battlefield →
      g1.activeEffects = #[] → g1.hasIndestructible aura = true) :
    let g' := g.destroyPermanent o cause preBattlefield reason cantBeRegenerated
    g'.objects = g.objects ∧ g'.battlefield = g.battlefield ∧ g'.pending = g.pending := by
  dsimp only
  have hspecs :
      g.destroyReplacementSpecs g o o (g.controllerOf o) ((g.controllerOf o).getD o.owner)
          cantBeRegenerated =
        #[({ id := { kind := .umbraArmorDestroy, object := some aura.id }
             source := some aura.id
             controller := g.controllerOf aura
             affectedPlayer := (g.controllerOf o).getD o.owner
             kind := .umbraArmorDestroy o.id aura.id } : ReplacementSpec)] := by
    rw [destroyReplacementSpecs_eq_umbraAuras g g o o _ _ cantBeRegenerated hregen hshield hsave heffs,
      humbra]
    simp
  have hstep :
      g.destroyPermanent o cause preBattlefield reason cantBeRegenerated =
        let g1 := g.logMsg s!"Umbra armor saves {g.name o}; destroying {g.name aura} instead"
        g1.logMsg s!"{g1.name aura} is indestructible and isn't destroyed" := by
    unfold destroyPermanent
    simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte]
    change (let (checkG, checkO) :=
        if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then _ else (g, o)
      if checkG.hasIndestructible checkO then
        g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
      else
        g.destroyPermanentReplace (g.battlefield.size + 1) checkG checkO o
          cause preBattlefield reason cantBeRegenerated) = _
    simp only [hnoBatch, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotInd]
    unfold destroyPermanentReplace
    dsimp only
    rw [hspecs, runReplacementLoopPure_singleton_umbra g o aura horder]
    dsimp only
    have hcons : g.consumeReplacementOrder #[{ kind := .umbraArmorDestroy, object := some aura.id }] = g := by
      unfold consumeReplacementOrder
      simp [horder]
    rw [hcons]
    simp only [hfindO, Option.getD_some, hdmg, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hfindA, hbfA]
    let g1 := g.logMsg s!"Umbra armor saves {g.name o}; destroying {g.name aura} instead"
    have hlogPaused : g1.sbaPaused = false := by
      rw [logMsg_sbaPaused_ua, hnotPaused]
    have hlogBatch : g1.currentBatch = none := by
      rw [logMsg_currentBatch_ua, hnoBatch]
    have hlogIndA : g1.hasIndestructible aura = true :=
      hindA g1 (logMsg_objects_ua g _) (logMsg_battlefield_ua g _)
        (by rw [logMsg_activeEffects_ua, heffs])
    change (if g1.sbaPaused then _ else
      let (checkG', checkAura) :=
        if g1.currentBatch.isSome && !g1.openBatch.objects.isEmpty then _ else (g1, aura)
      if checkG'.hasIndestructible checkAura then
        g1.logMsg s!"{g1.name aura} is indestructible and isn't destroyed"
      else _) = _
    simp only [hlogPaused, hlogBatch, Option.isSome_none, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, hlogIndA]
    rfl
  rw [hstep]
  dsimp only
  exact ⟨by rw [logMsg_objects_ua, logMsg_objects_ua],
         by rw [logMsg_battlefield_ua, logMsg_battlefield_ua],
         by rw [logMsg_pending_ua, logMsg_pending_ua]⟩

/-- CR 702.89a: End-to-end replacement contract when a non-indestructible permanent `o` is
enchanted by a unique non-indestructible Umbra armor Aura `aura` (with no replacements on
`aura` itself): `Game.destroyPermanent` logs that Umbra armor saves `o` and destroys `aura`
via `moveToOwnerGraveyard` with `verb := some .destroy` instead of destroying `o`. -/
theorem destroyPermanent_unique_umbra_destroys_aura (g : Game)
    (o aura : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hnotInd : g.hasIndestructible o = false)
    (hregen : o.status.regenerationShields = 0)
    (hshield : o.status.shield = 0)
    (hsave : g.saveFromDestroyCounterKind? o = none)
    (heffs : g.activeEffects = #[])
    (horder : g.replacementOrder = #[])
    (humbra : g.umbraArmorAurasFor o.id = #[aura])
    (hfindO : g.findObject? o.id = some o)
    (hfindA : g.findObject? aura.id = some aura)
    (hdmg : o.status.damage = 0)
    (hbfA : aura.isOnBattlefield = true)
    (hnotIndA : ∀ (g1 : Game), g1.objects = g.objects → g1.battlefield = g.battlefield →
      g1.activeEffects = #[] → g1.hasIndestructible aura = false)
    (hregenA : aura.status.regenerationShields = 0)
    (hshieldA : aura.status.shield = 0)
    (hsaveA : ∀ (g1 : Game), g1.objects = g.objects → g1.activeEffects = #[] →
      g1.saveFromDestroyCounterKind? aura = none)
    (humbraA : ∀ (g1 : Game), g1.objects = g.objects → g1.activeEffects = #[] →
      g1.umbraArmorAurasFor aura.id = #[]) :
    let rid : ReplacementId := { kind := .umbraArmorDestroy, object := some aura.id }
    let ctrl := g.controllerOf o
    let auraCtrl? := (g.findObject? aura.id).bind g.controllerOf
    let cause' := g.wrapReplacedCause rid cause (auraCtrl?.orElse fun _ => ctrl)
    let finalCause := g.resolveOptionalCause cause' (fallbackCtrl := ctrl)
    let g1 := g.logMsg s!"Umbra armor saves {g.name o}; destroying {g.name aura} instead"
    g.destroyPermanent o cause preBattlefield reason cantBeRegenerated =
      g1.moveToOwnerGraveyard aura
        (s!"{g.name aura} is destroyed by umbra armor")
        (verb := some .destroy) (preBattlefield := preBattlefield)
        (cause := some finalCause) := by
  dsimp only
  have hspecsO :
      g.destroyReplacementSpecs g o o (g.controllerOf o) ((g.controllerOf o).getD o.owner)
          cantBeRegenerated =
        #[({ id := { kind := .umbraArmorDestroy, object := some aura.id }
             source := some aura.id
             controller := g.controllerOf aura
             affectedPlayer := (g.controllerOf o).getD o.owner
             kind := .umbraArmorDestroy o.id aura.id } : ReplacementSpec)] := by
    rw [destroyReplacementSpecs_eq_umbraAuras g g o o _ _ cantBeRegenerated hregen hshield hsave heffs,
      humbra]
    simp
  unfold destroyPermanent
  simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte]
  change (let (checkG, checkO) :=
      if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then _ else (g, o)
    if checkG.hasIndestructible checkO then
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
    else
      g.destroyPermanentReplace (g.battlefield.size + 1) checkG checkO o
        cause preBattlefield reason cantBeRegenerated) = _
  simp only [hnoBatch, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotInd]
  unfold destroyPermanentReplace
  dsimp only
  rw [hspecsO, runReplacementLoopPure_singleton_umbra g o aura horder]
  dsimp only
  have hcons : g.consumeReplacementOrder #[{ kind := .umbraArmorDestroy, object := some aura.id }] = g := by
    unfold consumeReplacementOrder
    simp [horder]
  rw [hcons]
  simp only [hfindO, Option.getD_some, hdmg, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hfindA, hbfA]
  let g1 := g.logMsg s!"Umbra armor saves {g.name o}; destroying {g.name aura} instead"
  have hlogPaused : g1.sbaPaused = false := by rw [logMsg_sbaPaused_ua, hnotPaused]
  have hlogBatch : g1.currentBatch = none := by rw [logMsg_currentBatch_ua, hnoBatch]
  have hlogEffs : g1.activeEffects = #[] := by rw [logMsg_activeEffects_ua, heffs]
  have hlogIndA : g1.hasIndestructible aura = false :=
    hnotIndA g1 (logMsg_objects_ua g _) (logMsg_battlefield_ua g _) hlogEffs
  have hlogOrder : g1.replacementOrder = #[] := by rw [logMsg_replacementOrder_ua, horder]
  have hlogSaveA : g1.saveFromDestroyCounterKind? aura = none :=
    hsaveA g1 (logMsg_objects_ua g _) hlogEffs
  have hlogUmbraA : g1.umbraArmorAurasFor aura.id = #[] :=
    humbraA g1 (logMsg_objects_ua g _) hlogEffs
  have hbeq : (ReplacementEffectKind.umbraArmorDestroy == ReplacementEffectKind.umbraArmorDestroy) = true := by
    decide
  change (if g1.sbaPaused then _ else
    let (checkG', checkAura) :=
      if g1.currentBatch.isSome && !g1.openBatch.objects.isEmpty then _ else (g1, aura)
    if checkG'.hasIndestructible checkAura then _ else
      g1.destroyPermanentReplace g.battlefield.size checkG' checkAura aura _ preBattlefield _ _) = _
  simp only [hlogPaused, hlogBatch, Option.isSome_none, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hlogIndA, hbeq]
  unfold destroyPermanentReplace
  dsimp only
  have hspecsA :
      ∀ noRegen,
        g1.destroyReplacementSpecs g1 aura aura (g1.controllerOf aura)
          ((g1.controllerOf aura).getD aura.owner) noRegen = #[] := by
    intro noRegen
    rw [destroyReplacementSpecs_eq_umbraAuras g1 g1 aura aura _ _ noRegen
      hregenA hshieldA hlogSaveA hlogEffs, hlogUmbraA]
    simp
  rw [hspecsA]
  have hloopA :
      g1.runReplacementLoopPure (none : Option ReplacementId)
        (fun _ => ((#[] : Array ReplacementSpec).map
          fun s => ((ReplacementOrPrevention.replacement s).toCandidate, ())))
        (fun _ chosen _ => some chosen.id) (maxSteps := 1) =
      { state := none
        applied := #[]
        choice? := none
        remainingOrder := #[] } := by
    unfold runReplacementLoopPure runReplacementLoop runReplacementLoopGo
      selectNextReplacementStep
    simp [hlogOrder]
  rw [hloopA]
  simp [hfindA]
  rfl

/-- CR 616.1 / 702.89a: When a non-indestructible permanent `o` has no other destruction
replacements and is enchanted by two distinct Umbra armor Auras `a1` and `a2` (`a1.id ≠ a2.id`)
with no pre-set `replacementOrder` in an interactive non-over game, `Game.destroyPermanent`
pauses in `Pending.chooseReplacement` for the enchanted permanent's controller (or `nextLiving`
if departed) with the two Aura replacement IDs. -/
theorem destroyPermanent_two_umbra_auras_prompts (g : Game) (o a1 a2 : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (hnotPaused : g.sbaPaused = false)
    (hnoBatch : g.currentBatch = none)
    (hnotOver : g.over = false)
    (hnotSupp : g.openBatchSuppressInteractive = false)
    (hnotReplay : g.suppressInteractiveReplay = false)
    (hnotInd : g.hasIndestructible o = false)
    (hregen : o.status.regenerationShields = 0)
    (hshield : o.status.shield = 0)
    (hsave : g.saveFromDestroyCounterKind? o = none)
    (heffs : g.activeEffects = #[])
    (horder : g.replacementOrder = #[])
    (humbra : g.umbraArmorAurasFor o.id = #[a1, a2])
    (hne : a1.id ≠ a2.id) :
    let affected := (g.controllerOf o).getD o.owner
    let chooser := if g.stillInGame affected then affected else g.nextLiving affected
    let rid1 : ReplacementId := { kind := .umbraArmorDestroy, object := some a1.id }
    let rid2 : ReplacementId := { kind := .umbraArmorDestroy, object := some a2.id }
    (g.destroyPermanent o cause preBattlefield reason cantBeRegenerated).pending =
      .chooseReplacement chooser #[rid1, rid2] := by
  dsimp only
  let affected := (g.controllerOf o).getD o.owner
  let chooser := if g.stillInGame affected then affected else g.nextLiving affected
  let rid1 : ReplacementId := { kind := .umbraArmorDestroy, object := some a1.id }
  let rid2 : ReplacementId := { kind := .umbraArmorDestroy, object := some a2.id }
  let s1 : ReplacementSpec :=
    { id := rid1, source := some a1.id, controller := g.controllerOf a1,
      affectedPlayer := affected, kind := .umbraArmorDestroy o.id a1.id }
  let s2 : ReplacementSpec :=
    { id := rid2, source := some a2.id, controller := g.controllerOf a2,
      affectedPlayer := affected, kind := .umbraArmorDestroy o.id a2.id }
  let c1 := (ReplacementOrPrevention.replacement s1).toCandidate
  let c2 := (ReplacementOrPrevention.replacement s2).toCandidate
  have hspecs :
      g.destroyReplacementSpecs g o o (g.controllerOf o) affected cantBeRegenerated = #[s1, s2] := by
    rw [destroyReplacementSpecs_eq_umbraAuras g g o o _ _ cantBeRegenerated hregen hshield hsave heffs,
      humbra]
    simp [s1, s2, rid1, rid2]
  have hridNe12 : (rid1 == rid2) = false := umbraReplId_beq_ne a1.id a2.id hne
  have hridNe21 : (rid2 == rid1) = false := umbraReplId_beq_ne a2.id a1.id (Ne.symm hne)
  have hridSelf1 : (rid1 == rid1) = true := umbraReplId_beq_self a1.id
  have hridSelf2 : (rid2 == rid2) = true := umbraReplId_beq_self a2.id
  have hcomm12 : replacementPairCommutes c1.spec c2.spec = false :=
    replacementPairCommutes_umbraArmor_pair s1 s2 o.id a1.id a2.id rfl rfl
  have hcomm21 : replacementPairCommutes c2.spec c1.spec = false :=
    replacementPairCommutes_umbraArmor_pair s2 s1 o.id a2.id a1.id rfl rfl
  have hnotP1a : (rid1.kind == .asEntersChooseCreatureTypePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersChooseCreatureTypePrompt) = false by decide
  have hnotP1ap : (rid1.kind == .asEntersChoosePlaneswalkerTypePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersChoosePlaneswalkerTypePrompt) = false by decide
  have hnotP1b : (rid1.kind == .asEntersChooseCardNamePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersChooseCardNamePrompt) = false by decide
  have hnotP1c : (rid1.kind == .asEntersChooseAnyCardNamePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersChooseAnyCardNamePrompt) = false by decide
  have hnotP1d : (rid1.kind == .asEntersPayLifePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersPayLifePrompt) = false by decide
  have hnotP2a : (rid2.kind == .asEntersChooseCreatureTypePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersChooseCreatureTypePrompt) = false by decide
  have hnotP2ap : (rid2.kind == .asEntersChoosePlaneswalkerTypePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersChoosePlaneswalkerTypePrompt) = false by decide
  have hnotP2b : (rid2.kind == .asEntersChooseCardNamePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersChooseCardNamePrompt) = false by decide
  have hnotP2c : (rid2.kind == .asEntersChooseAnyCardNamePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersChooseAnyCardNamePrompt) = false by decide
  have hnotP2d : (rid2.kind == .asEntersPayLifePrompt) = false :=
    show (ReplacementEffectKind.umbraArmorDestroy == .asEntersPayLifePrompt) = false by decide
  have hselPool :
      selectReplacementFromPool #[c1, c2] chooser #[] =
        .needChoice chooser #[rid1, rid2] #[] := by
    unfold selectReplacementFromPool
    have hpoolComm :
        (Id.run do
          for hi : i in [0:(#[c1, c2] : Array ReplacementCandidate).size] do
            for hj : j in [i+1:(#[c1, c2] : Array ReplacementCandidate).size] do
              if !replacementPairCommutes ((#[c1, c2])[i]'hi.upper).spec ((#[c1, c2])[j]'hj.upper).spec then
                return false
          return true) = false := by
      simp
      dsimp only [List.range']
      simp [hcomm12]
    simp [c1, c2, s1, s2, ReplacementOrPrevention.toCandidate, hnotP1a, hnotP1ap, hnotP1b, hnotP1c, hnotP1d, hnotP2a, hnotP2ap, hnotP2b, hnotP2c, hnotP2d,
      List.find?_cons, List.find?_nil, hridSelf1, hridSelf2, hridNe12, hridNe21,
      show replacementPairCommutes (.replacement s1) (.replacement s2) = false from hcomm12,
      show replacementPairCommutes (.replacement s2) (.replacement s1) = false from hcomm21]
    exact hpoolComm
  have hsel :
      g.selectNextReplacementStep #[c1, c2] #[] g.replacementOrder =
        .needChoice chooser #[rid1, rid2] #[] := by
    have hrank : ∀ c ∈ (#[c1, c2] : Array ReplacementCandidate), c.tier.rank = 5 := by
      intro c hc
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> rfl
    rw [selectNextReplacementStep_of_rank_five g #[c1, c2] (by simp) hrank horder]
    dsimp only
    have hchoos :
        (g.apnapPlayers.find? (fun p =>
          #[c1, c2].any (fun c =>
            (if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer) == p))) =
        g.apnapPlayers.find? (fun p => chooser == p) := by
      congr 1; funext p
      simp [c1, c2, s1, s2, ReplacementOrPrevention.toCandidate, chooser]
    rw [hchoos]
    cases hfind : g.apnapPlayers.find? (fun p => chooser == p) with
    | none =>
      simpa [c1, s1, ReplacementOrPrevention.toCandidate, chooser] using hselPool
    | some q =>
      have hq : chooser = q := beq_iff_eq.mp (Array.find?_some hfind)
      subst hq
      have hpoolEq :
          (#[c1, c2].filter (fun c =>
            (if g.stillInGame c.affectedPlayer then c.affectedPlayer else g.nextLiving c.affectedPlayer) == chooser)) =
          #[c1, c2] := by
        simp [c1, c2, s1, s2, ReplacementOrPrevention.toCandidate, chooser]
      dsimp only
      rw [hpoolEq]
      exact hselPool
  have hloop :
      g.runReplacementLoopPure (none : Option ReplacementId)
        (fun _ => (#[s1, s2].map fun s => ((ReplacementOrPrevention.replacement s).toCandidate, ())))
        (fun _ chosen _ => some chosen.id) (maxSteps := 1) =
      { state := none
        applied := #[]
        choice? := some (chooser, #[rid1, rid2])
        remainingOrder := #[] } := by
    unfold runReplacementLoopPure runReplacementLoop runReplacementLoopGo
    dsimp only
    have hmap :
        ((#[s1, s2].map fun s => ((ReplacementOrPrevention.replacement s).toCandidate, ())).map Prod.fst) =
          #[c1, c2] := by
      simp [c1, c2]
    rw [hmap, hsel]
  unfold destroyPermanent
  simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte]
  change (let (checkG, checkO) :=
      if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then _ else (g, o)
    if checkG.hasIndestructible checkO then
      g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
    else
      g.destroyPermanentReplace (g.battlefield.size + 1) checkG checkO o
        cause preBattlefield reason cantBeRegenerated).pending = _
  simp only [hnoBatch, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotInd]
  unfold destroyPermanentReplace
  dsimp only
  rw [hspecs, hloop]
  dsimp only
  unfold promptChooseReplacement
  simp only [hnotOver, hnotSupp, hnotReplay, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have hcw : ∀ (g0 : Game) (step : WorkStep), (g0.chainWork step).pending = g0.pending := by
    intro g0 step
    unfold chainWork chainTask
    dsimp only
    split <;> (split <;> rfl)
  rw [hcw]
  rfl

/-! ### 4. CR 701.8a / 702.89a — Simultaneous Batch Ordering & Deduplication Contracts -/

/-- `orderDestroyIdsForUmbra` leaves an empty target list unchanged. -/
theorem orderDestroyIdsForUmbra_empty (preBf : Array GameObject) :
    orderDestroyIdsForUmbra preBf #[] = #[] := rfl

/-- `orderDestroyIdsForUmbra` leaves any singleton target list unchanged (preserving
`destroyPermanentsLoop_singleton_of_indestructible`). -/
theorem orderDestroyIdsForUmbra_singleton (preBf : Array GameObject) (id : ObjectId) :
    orderDestroyIdsForUmbra preBf #[id] = #[id] := rfl

/-- CR 701.8a / 702.89a: When a simultaneous destruction batch contains an Aura `aura`
attached to `host` (`aura.attachedTo = some host.id`) before `host`,
`orderDestroyIdsForUmbra` orders `host.id` before `aura.id`. -/
theorem orderDestroyIdsForUmbra_pair_attached_first (aura host : GameObject)
    (hne : aura.id ≠ host.id)
    (hattA : aura.attachedTo = some host.id)
    (hattH : host.attachedTo = none) :
    orderDestroyIdsForUmbra #[aura, host] #[aura.id, host.id] = #[host.id, aura.id] := by
  have hne1 : (aura.id == host.id) = false := by
    cases h : (aura.id == host.id) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp h) hne
  have hne2 : (host.id == aura.id) = false := by
    cases h : (host.id == aura.id) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp h).symm hne
  have hneSym : host.id ≠ aura.id := Ne.symm hne
  unfold orderDestroyIdsForUmbra
  simp only [show (#[aura.id, host.id] : Array ObjectId).size = 2 from rfl,
    show ¬(2 ≤ 1) by decide, ↓reduceIte]
  simp
  rw [show List.range' 0 2 = [0, 1] by rfl]
  simp [hattA, hattH, hne1, hneSym]

/-- CR 702.89a: `eventCauseHasUmbraAura` recognizes a direct `.umbraArmorDestroy`
replacement wrapper for `auraId`. -/
theorem eventCauseHasUmbraAura_replaced_self (auraId : ObjectId) (inner : EventCause) :
    eventCauseHasUmbraAura auraId
      (.replaced { kind := .umbraArmorDestroy, object := some auraId } inner) = true := by
  unfold eventCauseHasUmbraAura
  simp [show (ReplacementEffectKind.umbraArmorDestroy == ReplacementEffectKind.umbraArmorDestroy) = true by decide]

/-- CR 702.89a: `eventCauseHasUmbraAura` propagates through arbitrary outer `.replaced`
wrappers (e.g., a shield counter or regeneration shield replacing the Aura's own
destruction inside a simultaneous mass-destroy batch). -/
theorem eventCauseHasUmbraAura_replaced_nested (auraId : ObjectId) (outer : ReplacementId)
    (inner : EventCause) (h : eventCauseHasUmbraAura auraId inner = true) :
    eventCauseHasUmbraAura auraId (.replaced outer inner) = true := by
  unfold eventCauseHasUmbraAura
  simp [h]

/-- CR 701.8a / 702.89a: `auraDestroyedByUmbraInOpenBatch` returns `false` whenever no
simultaneous event batch is open (`g.currentBatch = none`). -/
theorem auraDestroyedByUmbraInOpenBatch_none_batch (g : Game) (auraId : ObjectId)
    (hnoBatch : g.currentBatch = none) :
    g.auraDestroyedByUmbraInOpenBatch auraId = false := by
  unfold auraDestroyedByUmbraInOpenBatch
  simp [hnoBatch]

end Game
end Mtg.Engine
