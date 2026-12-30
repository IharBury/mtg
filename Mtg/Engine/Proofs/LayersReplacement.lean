import Mtg.Engine.Game.Layers.ReplacementLoop

/-!
# CR 614–616 Replacement-Loop & Player/Attack Proofs (`Mtg.Engine.Proofs.LayersReplacement`)

Non-precompiled Tier-B kernel-checked post-condition theorem suite for
`Layers/ReplacementLoop.lean`:
- `replacementPairCommutes_symm`
- `selectNextReplacementStep_chosen_mem`, `selectNextReplacementStep_chosen_not_applied`,
  `selectNextReplacementStep_chosen_min_tier`, `selectNextReplacementStep_needChoice_nonempty`
- `runReplacementLoop_applied_subset`, `runReplacementLoop_applied_size_le_of_no_extra`,
  `runReplacementLoopPure_applied_size_le`, `runReplacementLoop_choice?_nonempty`
- `nextLiving_hasPlayer`, `nextLiving_stillInGame`, `apnapPlayers_nodup`,
  `apnapPlayers_valid`, `resolveAttackDestination_ok_livingOpponent`.
-/

namespace Mtg.Engine

/-! ### Local Lawful / Reflexive `BEq` Instances -/

private local instance instLawfulBEqPlayerIdR : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

private local instance instReflBEqObjectIdR : ReflBEq ObjectId where
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instReflBEqEffectIdR : ReflBEq EffectId where
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instReflBEqCounterKindR : ReflBEq CounterKind where
  rfl {a} := by
    change (a.ctorIdx == a.ctorIdx) = true
    exact Nat.beq_refl a.ctorIdx

private local instance instReflBEqColorR : ReflBEq Color where
  rfl {a} := by cases a <;> rfl

private local instance instReflBEqCardTypeR : ReflBEq CardType where
  rfl {a} := Nat.beq_refl a.ctorIdx

private local instance instReflBEqCardSubtypeR : ReflBEq CardSubtype where
  rfl {a} := by cases a with | mk i => exact beq_self_eq_true i

private local instance instReflBEqAttackTargetR : ReflBEq AttackTarget where
  rfl {a} := by
    change instBEqAttackTarget.beq a a = true
    cases a <;> unfold instBEqAttackTarget.beq <;> simp

private local instance instReflBEqReplacementEffectKindR : ReflBEq ReplacementEffectKind where
  rfl {a} := by
    change instBEqReplacementEffectKind.beq a a = true
    cases a <;> first | rfl | (unfold instBEqReplacementEffectKind.beq; dsimp only [ReplacementEffectKind.ctorIdx]; simp)

private local instance instReflBEqReplacementIdR : ReflBEq ReplacementId where
  rfl {a} := by
    change instBEqReplacementId.beq a a = true
    cases a
    unfold instBEqReplacementId.beq
    simp

namespace Game

/-! ### CR 614–616 Replacement Loop & Player/Attack Helpers (`Layers/ReplacementLoop.lean`) -/

private theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · have h1 : (a == b) = false := beq_false_of_ne h
    have h2 : (b == a) = false := beq_false_of_ne (Ne.symm h)
    rw [h1, h2]

private theorem bool_beq_comm (a b : Bool) : (a == b) = (b == a) := by
  cases a <;> cases b <;> rfl

private theorem manaType_beq_comm (a b : ManaType) : (a == b) = (b == a) := by
  cases a <;> cases b <;> try rfl
  rename_i ca cb
  cases ca <;> cases cb <;> rfl

private theorem counterKind_beq_comm (a b : CounterKind) : (a == b) = (b == a) :=
  nat_beq_comm a.ctorIdx b.ctorIdx

private theorem counterKind_bne_comm (a b : CounterKind) : (a != b) = (b != a) := by
  show (!(a == b)) = (!(b == a))
  rw [counterKind_beq_comm]

private theorem option_counterKind_bne_comm (a b : Option CounterKind) :
    (a != b) = (b != a) := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · rename_i ka kb
    show (!(ka == kb)) = (!(kb == ka))
    rw [counterKind_beq_comm]

private theorem replClassCommutes_symm (x y : ReplCommClass) :
    replClassCommutes x y = replClassCommutes y x := by
  cases x <;> cases y <;> try rfl
  · exact counterKind_bne_comm _ _
  · change (_ != _ || _ == _) = (_ != _ || _ == _)
    rw [counterKind_bne_comm, nat_beq_comm]
  · change ((Option.isSome _ && Option.isSome _ && _ != _) || (_ == 1 && _ == 1) || (_ == 0 && _ == 0)) =
      ((Option.isSome _ && Option.isSome _ && _ != _) || (_ == 1 && _ == 1) || (_ == 0 && _ == 0))
    rw [Bool.and_comm (Option.isSome _), option_counterKind_bne_comm,
      Bool.and_comm (_ == 1), Bool.and_comm (_ == 0)]
  · change ((_ == 1 && _ == 1) || (_ == 0 && _ == 0)) =
      ((_ == 1 && _ == 1) || (_ == 0 && _ == 0))
    rw [Bool.and_comm (_ == 1), Bool.and_comm (_ == 0)]
  · change ((_ == 1 && _ == 1) || (_ == 0 && _ == 0)) =
      ((_ == 1 && _ == 1) || (_ == 0 && _ == 0))
    rw [Bool.and_comm (_ == 1), Bool.and_comm (_ == 0)]
  · change (_ == _ && _ == _) = (_ == _ && _ == _)
    rw [nat_beq_comm, bool_beq_comm]
  · exact Bool.and_comm _ _
  · exact Bool.and_comm _ _
  · exact counterKind_beq_comm _ _
  · change (_ == _ && _ == _) = (_ == _ && _ == _)
    rw [manaType_beq_comm, nat_beq_comm]

theorem replacementPairCommutes_symm (a b : ReplacementOrPrevention) :
    replacementPairCommutes a b = replacementPairCommutes b a := by
  cases a with
  | replacement sa =>
    cases b with
    | replacement sb =>
      exact replClassCommutes_symm (classifyReplKind sa.kind) (classifyReplKind sb.kind)
    | prevention pb =>
      rfl
  | prevention pa =>
    cases b with
    | replacement sb =>
      rfl
    | prevention pb =>
      unfold replacementPairCommutes
      dsimp only
      rw [Bool.and_comm]
      congr 2
      exact Bool.or_comm _ _

/-- CR 702.64c / 615.10 / 616.1: Two static partial damage preventions (such as multiple Absorb
instances) commute with each other. -/
theorem replacementPairCommutes_staticPartial_pair
    (pa pb : PreventionSpec) (tid1 tid2 : ObjectId) (n1 n2 : Nat)
    (h1 : pa.kind = .preventStaticDamageToPermanent tid1 n1)
    (h2 : pb.kind = .preventStaticDamageToPermanent tid2 n2) :
    replacementPairCommutes (.prevention pa) (.prevention pb) = true := by
  simp [replacementPairCommutes, h1, h2]

/-- CR 702.64 / 615.10 / 616.1: Static partial damage prevention (Absorb) does NOT commute with
damage multipliers, damage adders, damage redirection, shield counters, finite prevention shields,
prevent-all-but-N, or damage-to-counters preventions, so the affected permanent's controller chooses
their application order. -/
theorem replacementPairCommutes_staticPartial_noncommuting
    (pa : PreventionSpec) (tid : ObjectId) (n : Nat)
    (h1 : pa.kind = .preventStaticDamageToPermanent tid n)
    (rm : ReplacementSpec) (src? : Option ObjectId) (mult add : Nat) (rf : RecipientFilter)
    (redirTo : ObjectId) (ctrl : PlayerId)
    (pb : PreventionSpec) (k : CounterKind) :
    replacementPairCommutes (.prevention pa) (.replacement { rm with kind := .multiplyDamage src? mult }) = false ∧
    replacementPairCommutes (.prevention pa) (.replacement { rm with kind := .addNoncombatDamage src? add }) = false ∧
    replacementPairCommutes (.prevention pa) (.replacement { rm with kind := .redirectDamageToPermanent rf redirTo ctrl }) = false ∧
    replacementPairCommutes (.prevention pa) (.prevention { pb with kind := .shieldCounterPreventDamage tid }) = false ∧
    replacementPairCommutes (.prevention pa) (.prevention { pb with kind := .preventNextDamageToPermanent tid n }) = false ∧
    replacementPairCommutes (.prevention pa) (.prevention { pb with kind := .preventAllButDamageToPermanent tid n }) = false ∧
    replacementPairCommutes (.prevention pa) (.prevention { pb with kind := .preventDamagePutCounters tid k }) = false := by
  simp [replacementPairCommutes, h1]

/-- CR 615 / 616.1 (rulings 15347, 15348): `preventDamageToPermanentReflexive` (Phyrexian
Vindicator) and `preventDamageToPlayerCreateTokens` (Ria Ivor, Inkshield) do NOT commute with
damage multipliers, damage adders, or pure full damage prevention, and two `divideCountersPut`
halvers (CR 614.1a / 616.1, Vorinclex) commute with each other while NOT commuting with
`modifyCountersPut` or `capPlayerCountersOncePerTurn`. -/
theorem replacementPairCommutes_one_preventions_and_dividers
    (pv pr pfull : PreventionSpec) (rm ra rd1 rd2 rcap : ReplacementSpec)
    (tid : ObjectId) (ctrl pid : PlayerId) (reflEff : Effect) (tok : CardDef)
    (src? : Option ObjectId) (mult add : Nat) (k : CounterKind) :
    replacementPairCommutes
      (.prevention { pv with kind := .preventDamageToPermanentReflexive tid ctrl reflEff })
      (.replacement { rm with kind := .multiplyDamage src? mult }) = false ∧
    replacementPairCommutes
      (.prevention { pv with kind := .preventDamageToPermanentReflexive tid ctrl reflEff })
      (.replacement { ra with kind := .addNoncombatDamage src? add }) = false ∧
    replacementPairCommutes
      (.prevention { pv with kind := .preventDamageToPermanentReflexive tid ctrl reflEff })
      (.prevention { pfull with kind := .preventAllDamageToPermanent tid false }) = false ∧
    replacementPairCommutes
      (.prevention { pr with kind := .preventDamageToPlayerCreateTokens (some pid) true ctrl tok src? true })
      (.replacement { rm with kind := .multiplyDamage src? mult }) = false ∧
    replacementPairCommutes
      (.prevention { pr with kind := .preventDamageToPlayerCreateTokens (some pid) true ctrl tok src? true })
      (.replacement { ra with kind := .addNoncombatDamage src? add }) = false ∧
    replacementPairCommutes
      (.prevention { pr with kind := .preventDamageToPlayerCreateTokens (some pid) true ctrl tok src? true })
      (.prevention { pfull with kind := .preventAllCombatDamage none none }) = false ∧
    replacementPairCommutes
      (.replacement { rd1 with kind := .divideCountersPut (some k) 2 })
      (.replacement { rd2 with kind := .divideCountersPut (some k) 2 }) = true ∧
    replacementPairCommutes
      (.replacement { rd1 with kind := .divideCountersPut (some k) 2 })
      (.replacement { rm with kind := .modifyCountersPut none (some k) 0 2 none none false true }) = false ∧
    replacementPairCommutes
      (.replacement { rd1 with kind := .divideCountersPut (some k) 2 })
      (.replacement { rcap with kind := .capPlayerCountersOncePerTurn k 1 }) = false := by
  simp [replacementPairCommutes, classifyReplKind, replClassCommutes]

/-- CR 614.1a / 616.1 (DMR ruling 15552, *Damping Sphere* + *Nyxbloom Ancient*):
`replaceTappedMana` and `multiplyTappedMana` do NOT commute with each other (forcing an
explicit CR 616.1 order choice when both apply to a land tapped for mana), while two
`multiplyTappedMana` replacements commute with each other and two identical
`replaceTappedMana` replacements commute with each other. -/
theorem replacementPairCommutes_tappedMana
    (rm1 rm2 rr1 rr2 : ReplacementSpec) (f1 f2 minAmt : Nat) (mt : ManaType) :
    replacementPairCommutes
      (.replacement { rr1 with kind := .replaceTappedMana mt minAmt })
      (.replacement { rm1 with kind := .multiplyTappedMana f1 }) = false ∧
    replacementPairCommutes
      (.replacement { rm1 with kind := .multiplyTappedMana f1 })
      (.replacement { rm2 with kind := .multiplyTappedMana f2 }) = true ∧
    replacementPairCommutes
      (.replacement { rr1 with kind := .replaceTappedMana mt minAmt })
      (.replacement { rr2 with kind := .replaceTappedMana mt minAmt }) = true := by
  refine ⟨rfl, rfl, ?_⟩
  simp [replacementPairCommutes, classifyReplKind, replClassCommutes]
  cases mt with
  | colorless => rfl
  | colored c => cases c <;> rfl

/-- CR 702.98a / 616.1: The two mutually exclusive Unleash ETB choices (`unleashPlusOneCounter`
and `unleashDecline`) do NOT commute with each other, so the entering permanent's controller
always receives an explicit replacement choice when +1/+1 counters are permitted. -/
theorem replacementPairCommutes_unleash_noncommuting
    (ra rb : ReplacementSpec) (oid : ObjectId) (instIdx : Nat) :
    replacementPairCommutes
      (.replacement { ra with kind := .unleashPlusOneCounter oid instIdx })
      (.replacement { rb with kind := .unleashDecline oid instIdx }) = false := rfl

/-- CR 702.98a / 616.1e: Unleash ETB choices commute with non-interactive enters-tapped,
as-enters choice, printed enters-with-counters, and extra-counter ETB replacements so those
replacements auto-apply cleanly without polluting the Unleash replacement prompt. -/
theorem replacementPairCommutes_unleash_commutes_with_etb
    (ru ro : ReplacementSpec) (oid : ObjectId) (instIdx n : Nat) (k : CounterKind) (col : Color) :
    replacementPairCommutes
      (.replacement { ru with kind := .unleashPlusOneCounter oid instIdx })
      (.replacement { ro with kind := .entersTappedSelf oid }) = true ∧
    replacementPairCommutes
      (.replacement { ru with kind := .unleashDecline oid instIdx })
      (.replacement { ro with kind := .entersTappedSelf oid }) = true ∧
    replacementPairCommutes
      (.replacement { ru with kind := .unleashPlusOneCounter oid instIdx })
      (.replacement { ro with kind := .entersWithCountersSelf oid k n }) = true ∧
    replacementPairCommutes
      (.replacement { ru with kind := .unleashDecline oid instIdx })
      (.replacement { ro with kind := .entersWithCountersSelf oid k n }) = true ∧
    replacementPairCommutes
      (.replacement { ru with kind := .unleashPlusOneCounter oid instIdx })
      (.replacement { ro with kind := .entersWithExtraCounters (some oid) k n }) = true ∧
    replacementPairCommutes
      (.replacement { ru with kind := .unleashPlusOneCounter oid instIdx })
      (.replacement { ro with kind := .asEntersChooseColor oid col }) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem foldl_min_rank_le_init (xs : List ReplacementCandidate) (m : Nat) :
    xs.foldl (fun acc (c : ReplacementCandidate) => min acc c.tier.rank) m ≤ m := by
  induction xs generalizing m with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih (min m a.tier.rank)) (Nat.min_le_left _ _)

private theorem foldl_min_rank_le_mem (xs : List ReplacementCandidate) (m : Nat)
    {c : ReplacementCandidate} (hc : c ∈ xs) :
    xs.foldl (fun acc (x : ReplacementCandidate) => min acc x.tier.rank) m ≤ c.tier.rank := by
  induction xs generalizing m with
  | nil => cases hc
  | cons hd rest ih =>
    simp only [List.foldl_cons]
    cases hc with
    | head =>
      exact Nat.le_trans (foldl_min_rank_le_init rest (min m c.tier.rank)) (Nat.min_le_right _ _)
    | tail _ htl =>
      exact ih (min m hd.tier.rank) htl

private theorem selectReplacementFromPool_chosen_mem
    (pool : Array ReplacementCandidate) (chooser : PlayerId)
    (order : Array ReplacementId)
    {c : ReplacementCandidate} {rem : Array ReplacementId}
    (h : selectReplacementFromPool pool chooser order = .chosen c rem) :
    c ∈ pool := by
  unfold selectReplacementFromPool at h
  dsimp only at h
  split at h
  · rename_i c0 hfs
    cases h
    rcases Array.findSome?_eq_some_iff.mp hfs with ⟨_, _, _, _, hfind, _⟩
    exact Array.mem_of_find?_eq_some hfind
  · split at h
    · rename_i d hnp
      split at h
      · cases h
        exact (Array.mem_filter.mp (Array.mem_of_find?_eq_some hnp)).1
      · cases h
    · split at h
      · split at h
        · rename_i c0 hget
          cases h
          exact Array.mem_of_getElem? hget
        · cases h
      · cases h

private theorem selectReplacementFromPool_needChoice_eq
    (pool : Array ReplacementCandidate) (chooser0 : PlayerId)
    (order : Array ReplacementId)
    {chooser : PlayerId} {choices rem : Array ReplacementId}
    (h : selectReplacementFromPool pool chooser0 order = .needChoice chooser choices rem) :
    choices = pool.map (·.id) := by
  unfold selectReplacementFromPool at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h; rfl
    · split at h
      · split at h <;> cases h
      · cases h; rfl

private theorem selectNextReplacementStep_chosen_in_inTier
    (g : Game) (candidates : Array ReplacementCandidate)
    (applied order : Array ReplacementId)
    {c : ReplacementCandidate} {rem : Array ReplacementId}
    (h : g.selectNextReplacementStep candidates applied order = .chosen c rem) :
    let unapplied := candidates.filter (fun (x : ReplacementCandidate) => !applied.contains x.id)
    let minRank := unapplied.foldl (fun m (x : ReplacementCandidate) => min m x.tier.rank) 100
    c ∈ unapplied ∧ c.tier.rank = minRank := by
  unfold selectNextReplacementStep at h
  dsimp only at h
  split at h
  · let unapplied := candidates.filter (fun (x : ReplacementCandidate) => !applied.contains x.id)
    let minRank := unapplied.foldl (fun m (x : ReplacementCandidate) => min m x.tier.rank) 100
    let inTier := unapplied.filter (fun (x : ReplacementCandidate) => x.tier.rank == minRank)
    let effectivePlayer : ReplacementCandidate → PlayerId := fun x =>
      if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer
    let chooser? := g.apnapPlayers.find? (fun p => inTier.any (fun x => effectivePlayer x == p))
    let pool := match chooser? with
      | some p => inTier.filter (fun x => effectivePlayer x == p)
      | none => inTier
    have hpool_sub : ∀ x ∈ pool, x ∈ inTier := by
      intro x hx
      dsimp only [pool, chooser?] at hx
      split at hx
      · exact (Array.mem_filter.mp hx).1
      · exact hx
    have hc_in_pool : c ∈ pool := selectReplacementFromPool_chosen_mem pool _ order h
    have hc_inTier : c ∈ inTier := hpool_sub c hc_in_pool
    rcases Array.mem_filter.mp hc_inTier with ⟨hc_unapp, hc_rank⟩
    exact ⟨hc_unapp, beq_iff_eq.mp hc_rank⟩
  · cases h

theorem selectNextReplacementStep_chosen_mem
    (g : Game) (candidates : Array ReplacementCandidate)
    (applied order : Array ReplacementId)
    {c : ReplacementCandidate} {rem : Array ReplacementId}
    (h : g.selectNextReplacementStep candidates applied order = .chosen c rem) :
    c ∈ candidates := by
  have ⟨hc_unapp, _⟩ := selectNextReplacementStep_chosen_in_inTier g candidates applied order h
  exact (Array.mem_filter.mp hc_unapp).1

theorem selectNextReplacementStep_chosen_not_applied
    (g : Game) (candidates : Array ReplacementCandidate)
    (applied order : Array ReplacementId)
    {c : ReplacementCandidate} {rem : Array ReplacementId}
    (h : g.selectNextReplacementStep candidates applied order = .chosen c rem) :
    applied.contains c.id = false ∧ c.id ∉ applied := by
  have ⟨hc_unapp, _⟩ := selectNextReplacementStep_chosen_in_inTier g candidates applied order h
  have hnotB : applied.contains c.id = false := by
    have hcond := (Array.mem_filter.mp hc_unapp).2
    cases hcon : applied.contains c.id
    · rfl
    · simp [hcon] at hcond
  refine ⟨hnotB, ?_⟩
  intro hmem
  have htrue : applied.contains c.id = true := by
    rw [Array.contains_iff_exists_mem_beq]
    exact ⟨c.id, hmem, beq_self_eq_true c.id⟩
  rw [hnotB] at htrue
  cases htrue

theorem selectNextReplacementStep_chosen_min_tier
    (g : Game) (candidates : Array ReplacementCandidate)
    (applied order : Array ReplacementId)
    {c : ReplacementCandidate} {rem : Array ReplacementId}
    (h : g.selectNextReplacementStep candidates applied order = .chosen c rem) :
    ∀ c' ∈ candidates, applied.contains c'.id = false → c.tier.rank ≤ c'.tier.rank := by
  have ⟨_, hrank⟩ := selectNextReplacementStep_chosen_in_inTier g candidates applied order h
  intro c' hc' hnotApp
  have hc'Unapp : c' ∈ candidates.filter (fun (x : ReplacementCandidate) => !applied.contains x.id) :=
    Array.mem_filter.mpr ⟨hc', by simp only [hnotApp, Bool.not_false]⟩
  rw [hrank, ← Array.foldl_toList]
  exact foldl_min_rank_le_mem _ 100 (Array.mem_toList_iff.mpr hc'Unapp)

theorem selectNextReplacementStep_needChoice_nonempty
    (g : Game) (candidates : Array ReplacementCandidate)
    (applied order : Array ReplacementId)
    {chooser : PlayerId} {choices rem : Array ReplacementId}
    (h : g.selectNextReplacementStep candidates applied order = .needChoice chooser choices rem) :
    1 ≤ choices.size := by
  unfold selectNextReplacementStep at h
  dsimp only at h
  split at h
  · rename_i hne
    let unapplied := candidates.filter (fun (x : ReplacementCandidate) => !applied.contains x.id)
    let minRank := unapplied.foldl (fun m (x : ReplacementCandidate) => min m x.tier.rank) 100
    let inTier := unapplied.filter (fun (x : ReplacementCandidate) => x.tier.rank == minRank)
    have hinTier : 0 < inTier.size := replacement_inTier_nonempty unapplied hne
    let effectivePlayer : ReplacementCandidate → PlayerId := fun x =>
      if g.stillInGame x.affectedPlayer then x.affectedPlayer else g.nextLiving x.affectedPlayer
    let chooser? := g.apnapPlayers.find? (fun p => inTier.any (fun x => effectivePlayer x == p))
    let pool := match chooser? with
      | some p => inTier.filter (fun x => effectivePlayer x == p)
      | none => inTier
    have hpool_pos : 0 < pool.size := by
      dsimp only [pool, chooser?]
      cases hch : g.apnapPlayers.find? (fun p => inTier.any (fun x => effectivePlayer x == p)) with
      | none => exact hinTier
      | some p =>
        dsimp only
        have hany : inTier.any (fun x => effectivePlayer x == p) = true :=
          Array.find?_some (p := fun q => inTier.any (fun x => effectivePlayer x == q)) hch
        rcases Array.any_eq_true.mp hany with ⟨i, hi, heq⟩
        have hmem : inTier[i]'hi ∈ inTier.filter (fun x => effectivePlayer x == p) :=
          Array.mem_filter.mpr ⟨Array.getElem_mem hi, heq⟩
        exact Nat.pos_of_ne_zero fun h0 => by
          have hemp := Array.eq_empty_of_size_eq_zero h0
          rw [hemp] at hmem
          simp at hmem
    have hchoices : choices = pool.map (·.id) := selectReplacementFromPool_needChoice_eq pool _ order h
    rw [hchoices, Array.size_map]
    omega
  · cases h

private theorem pushExtraApplied_subset (cur extra : Array ReplacementId) :
    ∀ id ∈ cur, id ∈ pushExtraApplied cur extra := by
  unfold pushExtraApplied
  rw [← Array.foldl_toList]
  have hfold : ∀ (l : List ReplacementId) (acc : Array ReplacementId),
      ∀ id ∈ acc, id ∈ l.foldl (fun a eid => if a.contains eid then a else a.push eid) acc := by
    intro l
    induction l with
    | nil => intro acc id hid; exact hid
    | cons x xs ih =>
      intro acc id hid
      simp only [List.foldl_cons]
      apply ih
      split
      · exact hid
      · exact Array.mem_push.mpr (Or.inl hid)
  exact hfold extra.toList cur

private theorem runReplacementLoopGo_applied_subset {α β : Type} (g : Game)
    (collectCandidates : α → Array ReplacementId → Array ReplacementId → α × Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α × Array ReplacementId × Bool)
    (fuel : Nat) (st : α) (curApplied curOrder : Array ReplacementId) :
    ∀ id ∈ curApplied,
      id ∈ (runReplacementLoopGo g collectCandidates applyChosen fuel st curApplied curOrder).applied := by
  induction fuel generalizing st curApplied curOrder with
  | zero =>
    intro id hid; exact hid
  | succ fuel' ih =>
    unfold runReplacementLoopGo
    dsimp only
    cases hsel : g.selectNextReplacementStep
        ((collectCandidates st curApplied curOrder).2.map Prod.fst) curApplied curOrder with
    | none => intro id hid; exact hid
    | needChoice chooser choices ord' => intro id hid; exact hid
    | chosen chosen ord' =>
      dsimp only
      cases hfind : (collectCandidates st curApplied curOrder).2.find?
          (fun x => x.1.id == chosen.id) with
      | none => intro id hid; exact hid
      | some pair =>
        rcases pair with ⟨_, payload⟩
        dsimp only
        let extra := (applyChosen (collectCandidates st curApplied curOrder).1 chosen payload).2.1
        have hstep : ∀ id ∈ curApplied,
            id ∈ pushExtraApplied (curApplied.push chosen.id) extra := fun id hid =>
          pushExtraApplied_subset (curApplied.push chosen.id) extra id
            (Array.mem_push.mpr (Or.inl hid))
        split
        · exact hstep
        · intro id hid
          exact ih _ _ _ id (hstep id hid)

theorem runReplacementLoop_applied_subset {α β : Type} (g : Game) (init : α)
    (collectCandidates : α → Array ReplacementId → Array ReplacementId → α × Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α × Array ReplacementId × Bool)
    (applied order : Array ReplacementId) (maxSteps : Nat) :
    ∀ id ∈ applied,
      id ∈ (g.runReplacementLoop init collectCandidates applyChosen applied order maxSteps).applied :=
  runReplacementLoopGo_applied_subset g collectCandidates applyChosen maxSteps init applied order

private theorem runReplacementLoopGo_applied_size_le_of_no_extra {α β : Type} (g : Game)
    (collectCandidates : α → Array ReplacementId → Array ReplacementId → α × Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α × Array ReplacementId × Bool)
    (hnoExtra : ∀ st c b, (applyChosen st c b).2.1 = #[])
    (fuel : Nat) (st : α) (curApplied curOrder : Array ReplacementId) :
    (runReplacementLoopGo g collectCandidates applyChosen fuel st curApplied curOrder).applied.size ≤
      curApplied.size + fuel := by
  induction fuel generalizing st curApplied curOrder with
  | zero =>
    unfold runReplacementLoopGo
    simp
  | succ fuel' ih =>
    unfold runReplacementLoopGo
    dsimp only
    cases hsel : g.selectNextReplacementStep
        ((collectCandidates st curApplied curOrder).2.map Prod.fst) curApplied curOrder with
    | none => simp
    | needChoice chooser choices ord' => simp
    | chosen chosen ord' =>
      dsimp only
      cases hfind : (collectCandidates st curApplied curOrder).2.find?
          (fun x => x.1.id == chosen.id) with
      | none => simp
      | some pair =>
        rcases pair with ⟨_, payload⟩
        dsimp only
        have he : (applyChosen (collectCandidates st curApplied curOrder).1 chosen payload).2.1 = #[] :=
          hnoExtra _ _ _
        have hpush : pushExtraApplied (curApplied.push chosen.id)
            (applyChosen (collectCandidates st curApplied curOrder).1 chosen payload).2.1 =
            curApplied.push chosen.id := by
          rw [he]; rfl
        split
        · dsimp only
          rw [hpush, Array.size_push]
          omega
        · rw [hpush]
          have hrec := ih (applyChosen (collectCandidates st curApplied curOrder).1 chosen payload).1
            (curApplied.push chosen.id) ord'
          rw [Array.size_push] at hrec
          omega

theorem runReplacementLoop_applied_size_le_of_no_extra {α β : Type} (g : Game) (init : α)
    (collectCandidates : α → Array ReplacementId → Array ReplacementId → α × Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α × Array ReplacementId × Bool)
    (hnoExtra : ∀ st c b, (applyChosen st c b).2.1 = #[])
    (applied order : Array ReplacementId) (maxSteps : Nat) :
    (g.runReplacementLoop init collectCandidates applyChosen applied order maxSteps).applied.size ≤
      applied.size + maxSteps :=
  runReplacementLoopGo_applied_size_le_of_no_extra g collectCandidates applyChosen hnoExtra
    maxSteps init applied order

theorem runReplacementLoopPure_applied_size_le {α β : Type} (g : Game) (init : α)
    (collectCandidates : α → Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α)
    (applied order : Array ReplacementId) (maxSteps : Nat) :
    (g.runReplacementLoopPure init collectCandidates applyChosen applied order maxSteps).applied.size ≤
      applied.size + maxSteps :=
  g.runReplacementLoop_applied_size_le_of_no_extra init _ _ (fun _ _ _ => rfl) applied order maxSteps

private theorem runReplacementLoopGo_choice?_nonempty {α β : Type} (g : Game)
    (collectCandidates : α → Array ReplacementId → Array ReplacementId → α × Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α × Array ReplacementId × Bool)
    (fuel : Nat) (st : α) (curApplied curOrder : Array ReplacementId)
    {chooser : PlayerId} {choices : Array ReplacementId}
    (h : (runReplacementLoopGo g collectCandidates applyChosen fuel st curApplied curOrder).choice? =
      some (chooser, choices)) :
    1 ≤ choices.size := by
  induction fuel generalizing st curApplied curOrder with
  | zero =>
    unfold runReplacementLoopGo at h
    cases h
  | succ fuel' ih =>
    unfold runReplacementLoopGo at h
    dsimp only at h
    cases hsel : g.selectNextReplacementStep
        ((collectCandidates st curApplied curOrder).2.map Prod.fst) curApplied curOrder with
    | none =>
      rw [hsel] at h; cases h
    | needChoice ch chs ord' =>
      rw [hsel] at h
      cases h
      exact selectNextReplacementStep_needChoice_nonempty g _ curApplied curOrder hsel
    | chosen c ord' =>
      rw [hsel] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · exact ih _ _ _ h

theorem runReplacementLoop_choice?_nonempty {α β : Type} (g : Game) (init : α)
    (collectCandidates : α → Array ReplacementId → Array ReplacementId → α × Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α × Array ReplacementId × Bool)
    (applied order : Array ReplacementId) (maxSteps : Nat)
    {chooser : PlayerId} {choices : Array ReplacementId}
    (h : (g.runReplacementLoop init collectCandidates applyChosen applied order maxSteps).choice? =
      some (chooser, choices)) :
    1 ≤ choices.size :=
  runReplacementLoopGo_choice?_nonempty g collectCandidates applyChosen maxSteps init applied order h

private theorem nextLivingGo_hasPlayer (g : Game) (p : PlayerId) (hp : g.HasPlayer p) (k : Nat) :
    g.HasPlayer (nextLivingGo g p k) := by
  unfold nextLivingGo
  split
  · split
    · rename_i hle hpos
      have hn : 0 < g.players.size := Nat.lt_of_lt_of_le hpos hle
      dsimp only
      split
      · exact Nat.mod_lt (p.idx + k) hn
      · exact nextLivingGo_hasPlayer g p hp (k + 1)
    · exact nextLivingGo_hasPlayer g p hp (k + 1)
  · exact hp
termination_by g.players.size + 1 - k

theorem nextLiving_hasPlayer (g : Game) (p : PlayerId) (hp : g.HasPlayer p) :
    g.HasPlayer (g.nextLiving p) :=
  nextLivingGo_hasPlayer g p hp 1

private theorem nextLivingGo_stillInGame (g : Game) (p : PlayerId) (k : Nat)
    (hk : 1 ≤ k)
    (hex : ∃ k', k ≤ k' ∧ k' ≤ g.players.size ∧
      g.stillInGame ⟨(p.idx + k') % g.players.size⟩ = true) :
    g.HasPlayer (nextLivingGo g p k) ∧ g.stillInGame (nextLivingGo g p k) = true := by
  rcases hex with ⟨k', hkk', hk'le, hlive'⟩
  have hle : k ≤ g.players.size := Nat.le_trans hkk' hk'le
  have hpos : 0 < k := by omega
  have hn : 0 < g.players.size := Nat.lt_of_lt_of_le hpos hle
  unfold nextLivingGo
  split
  · let q : PlayerId := ⟨(p.idx + k) % g.players.size⟩
    have hq : g.HasPlayer q := Nat.mod_lt (p.idx + k) hn
    dsimp only
    split
    · rename_i hqAlive
      exact ⟨hq, by rw [stillInGame_eq_of_hasPlayer g q hq]; exact hqAlive⟩
    · rename_i hqDead
      have hklt : k < k' := by
        by_cases heq : k = k'
        · subst heq
          rw [stillInGame_eq_of_hasPlayer g q hq] at hlive'
          exact absurd hlive' hqDead
        · omega
      exact nextLivingGo_stillInGame g p (k + 1) (by omega) ⟨k', by omega, hk'le, hlive'⟩
  · omega
termination_by g.players.size + 1 - k

theorem nextLiving_stillInGame (g : Game) (p : PlayerId)
    (hex : ∃ q, g.HasPlayer q ∧ g.stillInGame q = true) :
    g.HasPlayer (g.nextLiving p) ∧ g.stillInGame (g.nextLiving p) = true := by
  rcases hex with ⟨q, hq, hqlive⟩
  have hn : 0 < g.players.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  let rem := (q.idx + g.players.size - p.idx % g.players.size) % g.players.size
  let k' := if rem == 0 then g.players.size else rem
  have hk'1 : 1 ≤ k' := by
    dsimp only [k']
    split
    · omega
    · rename_i hne
      have h0 : rem ≠ 0 := by simpa using hne
      omega
  have hk'le : k' ≤ g.players.size := by
    dsimp only [k']
    split
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (Nat.mod_lt _ hn)
  have hmod : (p.idx + k') % g.players.size = q.idx := by
    have hpm : p.idx % g.players.size < g.players.size := Nat.mod_lt _ hn
    have hqlt : q.idx < g.players.size := hq
    have hadd : (p.idx + k') % g.players.size = (p.idx % g.players.size + k' % g.players.size) % g.players.size :=
      Nat.add_mod _ _ _
    have hk'mod : k' % g.players.size = rem := by
      dsimp only [k']
      split
      · rename_i h0
        rw [Nat.mod_self]; exact (beq_iff_eq.mp h0).symm
      · exact Nat.mod_eq_of_lt (Nat.mod_lt _ hn)
    rw [hadd, hk'mod]
    dsimp only [rem]
    rw [Nat.add_mod_mod]
    have hsum : p.idx % g.players.size + (q.idx + g.players.size - p.idx % g.players.size) =
        q.idx + g.players.size := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hqlt]
  have hqEq : (⟨(p.idx + k') % g.players.size⟩ : PlayerId) = q := by
    cases q; exact congrArg PlayerId.mk hmod
  exact nextLivingGo_stillInGame g p 1 (Nat.le_refl 1) ⟨k', hk'1, hk'le, by rw [hqEq]; exact hqlive⟩

private theorem apnapAddTeam_inv (g : Game) (members seen out : Array PlayerId)
    (hsub : ∀ x ∈ out, x ∈ seen)
    (hnodup : out.toList.Nodup)
    (hvalid : ∀ p ∈ out, g.HasPlayer p ∧ g.stillInGame p = true) :
    let res := apnapAddTeam g members seen out
    (∀ x ∈ res.2, x ∈ res.1) ∧
    res.2.toList.Nodup ∧
    (∀ p ∈ res.2, g.HasPlayer p ∧ g.stillInGame p = true) := by
  unfold apnapAddTeam
  rw [← Array.foldl_toList]
  have hfold : ∀ (l : List PlayerId) (s o : Array PlayerId),
      (∀ x ∈ o, x ∈ s) → o.toList.Nodup → (∀ p ∈ o, g.HasPlayer p ∧ g.stillInGame p = true) →
      let res := l.foldl (fun (seen, out) m =>
        if seen.contains m then (seen, out)
        else
          let seen' := seen.push m
          if hm : m.idx < g.players.size then
            let pl := g.playerOf m hm
            if !pl.lost && !pl.leftTheGame then (seen', out.push m)
            else (seen', out)
          else (seen', out)) (s, o)
      (∀ x ∈ res.2, x ∈ res.1) ∧
      res.2.toList.Nodup ∧
      (∀ p ∈ res.2, g.HasPlayer p ∧ g.stillInGame p = true) := by
    intro l
    induction l with
    | nil =>
      intro s o h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons m ms ih =>
      intro s o h1 h2 h3
      simp only [List.foldl_cons]
      by_cases hcon : s.contains m = true
      · simp only [hcon, ↓reduceIte]
        exact ih s o h1 h2 h3
      · have hconF : s.contains m = false := Bool.eq_false_iff.mpr hcon
        simp only [hconF, Bool.false_eq_true, ↓reduceIte]
        have hmNotSeen : m ∉ s := fun hm => hcon (Array.contains_iff_mem.mpr hm)
        have hmNotOut : m ∉ o := fun hm => hmNotSeen (h1 m hm)
        by_cases hm : m.idx < g.players.size
        · simp only [hm, ↓reduceDIte]
          by_cases halive : (!(g.playerOf m hm).lost && !(g.playerOf m hm).leftTheGame) = true
          · simp only [halive, ↓reduceIte]
            apply ih
            · intro x hx
              rcases Array.mem_push.mp hx with hx | rfl
              · exact Array.mem_push.mpr (Or.inl (h1 x hx))
              · exact Array.mem_push.mpr (Or.inr rfl)
            · rw [Array.toList_push, List.nodup_append]
              refine ⟨h2, List.pairwise_singleton _ _, ?_⟩
              intro a ha b hb heq
              simp only [List.mem_singleton] at hb
              subst hb; subst heq
              exact hmNotOut (Array.mem_toList_iff.mp ha)
            · intro p hp
              rcases Array.mem_push.mp hp with hp | rfl
              · exact h3 p hp
              · exact ⟨hm, by rw [stillInGame_eq_of_hasPlayer g p hm]; exact halive⟩
          · have haliveF : (!(g.playerOf m hm).lost && !(g.playerOf m hm).leftTheGame) = false :=
              Bool.eq_false_iff.mpr halive
            simp only [haliveF, Bool.false_eq_true, ↓reduceIte]
            apply ih
            · intro x hx; exact Array.mem_push.mpr (Or.inl (h1 x hx))
            · exact h2
            · exact h3
        · simp only [hm, ↓reduceDIte]
          apply ih
          · intro x hx; exact Array.mem_push.mpr (Or.inl (h1 x hx))
          · exact h2
          · exact h3
  exact hfold members.toList seen out hsub hnodup hvalid

private theorem apnapPlayersLoop_inv (g : Game) (start : Nat) (hpos : 0 < g.players.size)
    (offset : Nat) (seen out : Array PlayerId)
    (hsub : ∀ x ∈ out, x ∈ seen)
    (hnodup : out.toList.Nodup)
    (hvalid : ∀ p ∈ out, g.HasPlayer p ∧ g.stillInGame p = true) :
    (apnapPlayersLoop g start hpos offset seen out).toList.Nodup ∧
    (∀ p ∈ apnapPlayersLoop g start hpos offset seen out,
      g.HasPlayer p ∧ g.stillInGame p = true) := by
  unfold apnapPlayersLoop
  split
  · dsimp only
    split
    · exact apnapPlayersLoop_inv g start hpos (offset + 1) seen out hsub hnodup hvalid
    · have hadd := apnapAddTeam_inv g (g.teamMembers ⟨(start + offset) % g.players.size⟩)
        seen out hsub hnodup hvalid
      exact apnapPlayersLoop_inv g start hpos (offset + 1) _ _ hadd.1 hadd.2.1 hadd.2.2
  · exact ⟨hnodup, hvalid⟩
termination_by g.players.size - offset

theorem apnapPlayers_nodup (g : Game) : g.apnapPlayers.toList.Nodup := by
  unfold apnapPlayers
  split
  · rename_i hpos
    exact (apnapPlayersLoop_inv g _ hpos 0 #[] #[]
      (fun _ h => by simp at h) List.nodup_nil (fun _ h => by simp at h)).1
  · exact List.nodup_nil

theorem apnapPlayers_valid (g : Game) :
    ∀ p ∈ g.apnapPlayers, g.HasPlayer p ∧ g.stillInGame p = true := by
  unfold apnapPlayers
  split
  · rename_i hpos
    exact (apnapPlayersLoop_inv g _ hpos 0 #[] #[]
      (fun _ h => by simp at h) List.nodup_nil (fun _ h => by simp at h)).2
  · intro _ h; simp at h

private theorem bool_eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

theorem resolveAttackDestination_ok_livingOpponent (g : Game) (p : PlayerId)
    (defender : Option PlayerId) {d : PlayerId}
    (h : g.resolveAttackDestination p defender = .ok d) :
    d ≠ p ∧ g.stillInGame d = true ∧
    ∃ pl ∈ g.livingOpponents p, pl.id = d ∧ !pl.lost = true ∧ !pl.leftTheGame = true ∧
      pl.id ≠ p ∧ !g.areTeammates p pl.id = true := by
  have extract : ∀ (cand : PlayerId),
      cand ≠ p → g.stillInGame cand = true →
      (g.livingOpponents p).any (fun pl => pl.id == cand) = true →
      cand ≠ p ∧ g.stillInGame cand = true ∧
      ∃ pl ∈ g.livingOpponents p, pl.id = cand ∧ !pl.lost = true ∧ !pl.leftTheGame = true ∧
        pl.id ≠ p ∧ !g.areTeammates p pl.id = true := by
    intro cand hne hlive hany
    rcases Array.any_eq_true.mp hany with ⟨i, hi, hid⟩
    let pl := (g.livingOpponents p)[i]'hi
    have hmem : pl ∈ g.livingOpponents p := Array.getElem_mem hi
    have hmem2 : pl ∈ g.livingPlayers ∧ (pl.id != p && !g.areTeammates p pl.id) = true :=
      Array.mem_filter.mp hmem
    have hmem3 : pl ∈ g.players ∧ (!pl.lost && !pl.leftTheGame) = true :=
      Array.mem_filter.mp hmem2.1
    rcases Bool.and_eq_true _ _ |>.mp hmem2.2 with ⟨hplNe, hnotTeam⟩
    rcases Bool.and_eq_true _ _ |>.mp hmem3.2 with ⟨hnotLost, hnotLeft⟩
    exact ⟨hne, hlive, pl, hmem, eq_of_beq hid, hnotLost, hnotLeft,
      bne_iff_ne.mp hplNe, hnotTeam⟩
  unfold resolveAttackDestination at h
  cases defender with
  | none =>
    dsimp only at h
    split at h
    · cases h
    · rename_i hnot
      cases h
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hnot
      exact extract _ (by intro heq; exact hnot.1.1 (by simp [heq]))
        (bool_eq_true_of_ne_false hnot.1.2)
        (bool_eq_true_of_ne_false hnot.2)
  | some cand =>
    dsimp only at h
    split at h
    · cases h
    · rename_i hne
      split at h
      · cases h
      · rename_i hlive
        split at h
        · cases h
        · rename_i hany
          cases h
          exact extract d (by intro heq; exact hne (by simp [heq]))
            (bool_eq_true_of_ne_false (by simpa using hlive))
            (bool_eq_true_of_ne_false (by simpa using hany))

end Game
end Mtg.Engine
