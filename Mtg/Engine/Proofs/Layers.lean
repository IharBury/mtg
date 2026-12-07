import Mtg.Engine.Game.Layers.Snapshot

/-!
# CR 613 Layers, LKI Snapshots & CR 614–616 Replacement-Loop Proofs (`Mtg.Engine.Proofs.Layers`)

Non-precompiled Tier-B kernel-checked post-condition theorem suite for Phase 5:
- CR 613.7 timestamp combinator `maxTs` (`maxTs_comm`, `maxTs_assoc`, `maxTs_le_left`,
  `maxTs_le_right`, `maxTs_idem`)
- Layer 1 & 3 copiable values (`copiableValues_faceDown`, `unmaskedCopiableValues_lki`,
  `unmaskedCopiableValuesWithTs_fst`, `copiableValuesWithTs_fst`, `baseCardWithTs_fst`)
- Layer 4 CR 305.7 `Layer4Result.strippedRulesTextByBasicLandSet` semantics
  (`stepLayer4Stripped_nonLand_false`, `stepLayer4Stripped_imp_land`,
  `stepLayer4Stripped_basicLandSet_true`, `stepLayer4Stripped_nonBasicLandSet_false`,
  `stepLayer4Stripped_apply_imp_basicLandSubtype`, `evalLayer4Loop_stripped_inv`,
  `evalLayer4Full_stripped_lki_false`, `evalLayer4Full_stripped_nonBattlefield_false`,
  `evalLayer4Full_stripped_sound`)
- Layer 6 fast-vs-full agreement (`Layer6State.EqUpToStaticTs`, `evalLayer6Aux_eqUpToStaticTs`,
  `evalLayer6Fast_eqUpToStaticTs_evalLayer6`, and individual field projections including
  `evalLayer6Fast_kw`, `evalLayer6Fast_retainsBase`, `evalLayer6Fast_retainsLandMana`,
  `evalLayer6Fast_triggers`, `evalLayer6Fast_triggerEnvs`, `evalLayer6Fast_activated`,
  `evalLayer6Fast_wards`, `evalLayer6Fast_prowessCount`, `evalLayer6Fast_ironFistCount`,
  `evalLayer6Fast_manaGrants`, `evalLayer6Fast_lanternGrant`, `evalLayer6Fast_colorlessGrant`,
  `evalLayer6Fast_enchantRestrictionOverride?`, `evalLayer6Fast_statics_fst`)
- LKI snapshots (`snapshot_id_eq`, `snapshot_owner_eq`)
- CR 614–616 replacement loop & player/attack helpers (`replacementPairCommutes_symm`,
  `selectNextReplacementStep_chosen_mem`, `selectNextReplacementStep_chosen_not_applied`,
  `selectNextReplacementStep_chosen_min_tier`, `selectNextReplacementStep_needChoice_nonempty`,
  `runReplacementLoop_applied_subset`, `runReplacementLoop_applied_size_le_of_no_extra`,
  `runReplacementLoopPure_applied_size_le`, `runReplacementLoop_choice?_nonempty`,
  `nextLiving_hasPlayer`, `nextLiving_stillInGame`, `apnapPlayers_nodup`,
  `apnapPlayers_valid`, `resolveAttackDestination_ok_livingOpponent`).
-/

namespace Mtg.Engine

/-! ### Local Lawful / Reflexive `BEq` Instances -/

private local instance instLawfulBEqPlayerIdL : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

private local instance instReflBEqObjectIdL : ReflBEq ObjectId where
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instReflBEqEffectIdL : ReflBEq EffectId where
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instReflBEqCounterKindL : ReflBEq CounterKind where
  rfl {a} := by
    change (a.ctorIdx == a.ctorIdx) = true
    exact Nat.beq_refl a.ctorIdx

private local instance instReflBEqColorL : ReflBEq Color where
  rfl {a} := by cases a <;> rfl

private local instance instReflBEqCardTypeL : ReflBEq CardType where
  rfl {a} := Nat.beq_refl a.ctorIdx

private local instance instReflBEqCardSubtypeL : ReflBEq CardSubtype where
  rfl {a} := by cases a with | mk i => exact beq_self_eq_true i

private local instance instReflBEqAttackTargetL : ReflBEq AttackTarget where
  rfl {a} := by
    change instBEqAttackTarget.beq a a = true
    cases a <;> unfold instBEqAttackTarget.beq <;> simp

private local instance instReflBEqReplacementEffectKindL : ReflBEq ReplacementEffectKind where
  rfl {a} := by
    change instBEqReplacementEffectKind.beq a a = true
    cases a <;> first | rfl | (unfold instBEqReplacementEffectKind.beq; dsimp only [ReplacementEffectKind.ctorIdx]; simp)

private local instance instReflBEqReplacementIdL : ReflBEq ReplacementId where
  rfl {a} := by
    change instBEqReplacementId.beq a a = true
    cases a
    unfold instBEqReplacementId.beq
    simp

private local instance instLawfulBEqSetOrAddL : LawfulBEq SetOrAdd where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by
    cases a <;> rfl

namespace Game

/-! ### CR 613.7 Timestamps (`State/Queries.lean`) -/

/-- Lexicographic order `≤` on CR 613.7 `(tier, sub)` timestamps. -/
def TsLe (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

theorem maxTs_comm (a b : Nat × Nat) : maxTs a b = maxTs b a := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  unfold maxTs
  by_cases h1 : a1 = b1
  · subst h1
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ge_iff_le]
    by_cases h2 : a2 = b2
    · subst h2; simp
    · split <;> split <;> first | rfl | omega
  · have hne1 : (a1 != b1) = true := bne_iff_ne.mpr h1
    have hne2 : (b1 != a1) = true := bne_iff_ne.mpr (Ne.symm h1)
    simp only [hne1, hne2, ↓reduceIte, gt_iff_lt]
    split <;> split <;> first | rfl | omega

theorem maxTs_assoc (a b c : Nat × Nat) :
    maxTs (maxTs a b) c = maxTs a (maxTs b c) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  unfold maxTs
  simp only [bne_iff_ne, gt_iff_lt, ge_iff_le]
  repeat (first | rfl | split | (exfalso; omega) | (congr 1 <;> omega))

theorem maxTs_le_left (a b : Nat × Nat) : TsLe a (maxTs a b) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  unfold maxTs TsLe
  simp only [bne_iff_ne, gt_iff_lt, ge_iff_le]
  split
  · split
    · exact Or.inr ⟨rfl, Nat.le_refl _⟩
    · exact Or.inl (by omega)
  · split
    · exact Or.inr ⟨rfl, Nat.le_refl _⟩
    · exact Or.inr ⟨by omega, by omega⟩

theorem maxTs_le_right (a b : Nat × Nat) : TsLe b (maxTs a b) := by
  rw [maxTs_comm]
  exact maxTs_le_left b a

theorem maxTs_idem (a : Nat × Nat) : maxTs a a = a := by
  cases a with | mk a1 a2 =>
  unfold maxTs
  simp

/-! ### Layer 1 & 3 Copiable Values (`Layers/Layer13.lean`) -/

theorem copiableValues_faceDown (g : Game) (o : GameObject)
    (hfd : o.status.faceDown = true)
    (hz : o.zone = .battlefield ∨ o.zone = .stack) :
    g.copiableValues o =
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) } := by
  unfold copiableValues isFaceDownMasked
  have hm : (o.status.faceDown && (o.zone == .battlefield || o.zone == .stack)) = true := by
    rcases hz with hz | hz <;> rw [hfd, hz] <;> decide
  simp [hm]

theorem unmaskedCopiableValues_lki (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.unmaskedCopiableValues o = o.printed := by
  unfold unmaskedCopiableValues
  simp [hlki]

private theorem foldl_copyChain_fst (xs : List (EffectId × CardDef × (Nat × Nat)))
    (init : CardDef) (ts0 : Nat × Nat) :
    (xs.foldl (fun (_, curTs) (_, card, ts) => (card, maxTs curTs ts)) (init, ts0)).1 =
      match xs.getLast? with
      | some (_, card, _) => card
      | none => init := by
  induction xs generalizing init ts0 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨eid, card, ts⟩
    simp only [List.foldl_cons, ih]
    cases tl with
    | nil => rfl
    | cons hd2 tl2 =>
      simp only [List.getLast?_cons_cons]
      cases hgl : (hd2 :: tl2).getLast? with
      | none =>
        have hne : (hd2 :: tl2).getLast? ≠ none := by simp
        exact absurd hgl hne
      | some x => rfl

private theorem array_back?_eq_toList_getLast? {α : Type} (xs : Array α) :
    xs.back? = xs.toList.getLast? := by
  cases xs with
  | mk l =>
    simp [Array.back?, List.getLast?_eq_getElem?]

theorem unmaskedCopiableValuesWithTs_fst (g : Game) (o : GameObject) :
    (g.unmaskedCopiableValuesWithTs o).1 = g.unmaskedCopiableValues o := by
  unfold unmaskedCopiableValuesWithTs unmaskedCopiableValues
  split
  · rfl
  · rw [← Array.foldl_toList, foldl_copyChain_fst, array_back?_eq_toList_getLast?]
    split <;> simp [*]

theorem copiableValuesWithTs_fst (g : Game) (o : GameObject) :
    (g.copiableValuesWithTs o).1 = g.copiableValues o := by
  unfold copiableValuesWithTs copiableValues
  split
  · rfl
  · split
    · rfl
    · exact g.unmaskedCopiableValuesWithTs_fst o

theorem baseCardWithTs_fst (g : Game) (o : GameObject) :
    (g.baseCardWithTs o).1 = g.baseCard o :=
  g.copiableValuesWithTs_fst o

/-! ### Layer 4 CR 305.7 Basic-Land-Type Stripping (`Layers/Layer4.lean`) -/

theorem stepLayer4Stripped_nonLand_false (mod : TypeSetMod)
    (next : Array CardType × Array CardSubtype × Array Supertype)
    (stripped : Bool) (hnl : next.1.contains .land = false) :
    stepLayer4Stripped mod next stripped = false := by
  unfold stepLayer4Stripped
  simp [hnl]

theorem stepLayer4Stripped_imp_land (mod : TypeSetMod)
    (next : Array CardType × Array CardSubtype × Array Supertype)
    (stripped : Bool) (h : stepLayer4Stripped mod next stripped = true) :
    next.1.contains .land = true := by
  cases hland : next.1.contains .land
  · rw [stepLayer4Stripped_nonLand_false mod next stripped hland] at h
    cases h
  · rfl

theorem stepLayer4Stripped_basicLandSet_true (mod : TypeSetMod)
    (next : Array CardType × Array CardSubtype × Array Supertype)
    (stripped : Bool)
    (hland : next.1.contains .land = true)
    (hmode : mod.mode = .set)
    (hsubs : (!mod.subtypes.isEmpty) = true)
    (hbasic :
      let setLandSubs :=
        mod.subtypes.filter (fun s => s.kind == .land && !mod.removeSubtypes.contains s)
      (!setLandSubs.isEmpty && setLandSubs.all CardSubtype.isBasicLandType) = true) :
    stepLayer4Stripped mod next stripped = true := by
  unfold stepLayer4Stripped
  simp only [hland, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmode, beq_self_eq_true,
    Bool.true_and, hsubs]
  exact hbasic

theorem stepLayer4Stripped_nonBasicLandSet_false (mod : TypeSetMod)
    (next : Array CardType × Array CardSubtype × Array Supertype)
    (stripped : Bool)
    (hmode : mod.mode = .set)
    (hsubs : (!mod.subtypes.isEmpty) = true)
    (hnotBasic :
      let setLandSubs :=
        mod.subtypes.filter (fun s => s.kind == .land && !mod.removeSubtypes.contains s)
      (!setLandSubs.isEmpty && setLandSubs.all CardSubtype.isBasicLandType) = false) :
    stepLayer4Stripped mod next stripped = false := by
  unfold stepLayer4Stripped
  cases hland : next.1.contains .land
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmode, beq_self_eq_true,
      Bool.true_and, hsubs]
    exact hnotBasic

theorem stepLayer4Stripped_apply_imp_basicLandSubtype (mod : TypeSetMod)
    (cur : Array CardType × Array CardSubtype × Array Supertype) (stripped : Bool)
    (h : stepLayer4Stripped mod (mod.apply cur.1 cur.2.1 cur.2.2) stripped = true) :
    (mod.apply cur.1 cur.2.1 cur.2.2).2.1.any CardSubtype.isBasicLandType = true := by
  unfold stepLayer4Stripped at h
  by_cases hland : (mod.apply cur.1 cur.2.1 cur.2.2).1.contains .land = true
  · simp only [hland, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hset : (mod.mode == .set && !mod.subtypes.isEmpty) = true
    · simp only [hset, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        Array.isEmpty_eq_false_iff, Array.all_eq_true] at h
      rcases h with ⟨hneArr, hall⟩
      have hpos : 0 < (mod.subtypes.filter (fun s => s.kind == .land && !mod.removeSubtypes.contains s)).size :=
        Nat.pos_of_ne_zero fun h0 => hneArr (Array.eq_empty_of_size_eq_zero h0)
      rcases Bool.and_eq_true _ _ |>.mp hset with ⟨hmodeB, hsubsNe⟩
      have hmode : mod.mode = .set := beq_iff_eq.mp hmodeB
      let setLandSubs :=
        mod.subtypes.filter (fun s => s.kind == .land && !mod.removeSubtypes.contains s)
      let s0 := setLandSubs[0]'hpos
      have hs0MemFilt : s0 ∈ setLandSubs := Array.getElem_mem hpos
      have hs0Basic : s0.isBasicLandType = true := hall 0 hpos
      rcases Array.mem_filter.mp hs0MemFilt with ⟨hs0InSubs, hs0Cond⟩
      rcases Bool.and_eq_true _ _ |>.mp hs0Cond with ⟨_, hs0NotRem⟩
      have hs0InRes : s0 ∈ (mod.apply cur.1 cur.2.1 cur.2.2).2.1 := by
        unfold TypeSetMod.apply
        rw [hmode]
        dsimp only
        simp only [hsubsNe, ↓reduceIte]
        have hs0InSubs1 : s0 ∈
            (if mod.types.isEmpty && mod.subtypes.all (·.kind == .land) then
              cur.2.1.filter (fun s => s.kind != .land && CardSubtype.isCorrelatedWith
                (if mod.removeTypes.isEmpty then (if mod.types.isEmpty then cur.1 else mod.types)
                 else (if mod.types.isEmpty then cur.1 else mod.types).filter (!mod.removeTypes.contains ·)) s) ++ mod.subtypes
            else mod.subtypes) := by
          split
          · exact Array.mem_append_right _ hs0InSubs
          · exact hs0InSubs
        split
        · exact hs0InSubs1
        · exact Array.mem_filter.mpr ⟨hs0InSubs1, hs0NotRem⟩
      exact Array.any_eq_true.mpr (by
        rcases Array.mem_iff_getElem.mp hs0InRes with ⟨i, hi, hget⟩
        exact ⟨i, hi, by rw [hget]; exact hs0Basic⟩)
    · have hsetF : (mod.mode == .set && !mod.subtypes.isEmpty) = false :=
        Bool.eq_false_iff.mpr hset
      simp only [hsetF, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i hnot
        simp only [h, Bool.true_and, Bool.not_eq_true'] at hnot
        cases hany : (mod.apply cur.1 cur.2.1 cur.2.2).2.1.any CardSubtype.isBasicLandType
        · exact absurd hany hnot
        · rfl
  · have hlandF : (mod.apply cur.1 cur.2.1 cur.2.2).1.contains .land = false :=
      Bool.eq_false_iff.mpr hland
    simp [hlandF] at h

theorem evalLayer4Loop_stripped_inv
    (scopeMatchesL4 : (Array CardType × Array CardSubtype × Array Supertype) → L4Scope → Bool)
    (fuel : Nat) (rem : Array Layer4Entry)
    (cur : Array CardType × Array CardSubtype × Array Supertype) (stripped : Bool)
    (hinv : stripped = true →
      cur.1.contains .land = true ∧ cur.2.1.any CardSubtype.isBasicLandType = true) :
    (evalLayer4Loop scopeMatchesL4 fuel rem cur stripped).2 = true →
      (evalLayer4Loop scopeMatchesL4 fuel rem cur stripped).1.1.contains .land = true ∧
      (evalLayer4Loop scopeMatchesL4 fuel rem cur stripped).1.2.1.any CardSubtype.isBasicLandType = true := by
  induction fuel generalizing rem cur stripped with
  | zero =>
    unfold evalLayer4Loop
    exact hinv
  | succ fuel' ih =>
    unfold evalLayer4Loop
    dsimp only
    split
    · apply ih
      intro hst
      exact ⟨stepLayer4Stripped_imp_land _ _ _ hst,
        stepLayer4Stripped_apply_imp_basicLandSubtype _ _ _ hst⟩
    · exact hinv

theorem evalLayer4Full_stripped_lki_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) (ls? : Option LayerSummary := none) :
    (g.evalLayer4Full o ls?).strippedRulesTextByBasicLandSet = false := by
  unfold evalLayer4Full
  simp only [hlki, ↓reduceIte]

theorem evalLayer4Full_stripped_nonBattlefield_false (g : Game) (o : GameObject)
    (hnb : o.isOnBattlefield = false) (ls? : Option LayerSummary := none) :
    (g.evalLayer4Full o ls?).strippedRulesTextByBasicLandSet = false := by
  unfold evalLayer4Full
  split
  · rfl
  · simp only [hnb, Bool.not_false, ↓reduceIte]
    unfold evalLayer4NonBattlefield
    rfl

private theorem evalLayer4Branch_stripped_sound
    (thenTypes : Array CardType) (thenSubs : Array CardSubtype) (thenSups : Array Supertype)
    (cond : Bool) (elseBranch : Layer4Result)
    (helse : elseBranch.strippedRulesTextByBasicLandSet = true → elseBranch.types.contains .land = true) :
    (if cond then
        { types := thenTypes, subtypes := thenSubs, supertypes := thenSups }
      else elseBranch).strippedRulesTextByBasicLandSet = true →
    (if cond then
        { types := thenTypes, subtypes := thenSubs, supertypes := thenSups }
      else elseBranch).types.contains .land = true := by
  cases cond
  · exact helse
  · intro h; cases h

theorem evalLayer4Full_stripped_sound (g : Game) (o : GameObject)
    (ls? : Option LayerSummary := none)
    (h : (g.evalLayer4Full o ls?).strippedRulesTextByBasicLandSet = true) :
    o.isLkiSnapshot = false ∧
    o.isOnBattlefield = true ∧
    (g.evalLayer4Full o ls?).types.contains .land = true := by
  cases hlki : o.isLkiSnapshot
  · cases hbf : o.isOnBattlefield
    · rw [g.evalLayer4Full_stripped_nonBattlefield_false o hbf ls?] at h
      cases h
    · refine ⟨rfl, rfl, ?_⟩
      unfold evalLayer4Full at h ⊢
      rw [ite_eq_right_of_eq_false _ _ (by simp [hlki]),
        ite_eq_right_of_eq_false _ _ (by simp [hbf])] at h ⊢
      dsimp only at h ⊢
      exact evalLayer4Branch_stripped_sound _ _ _ _ _
        (fun hst => (evalLayer4Loop_stripped_inv _ _ _ _ false (fun h0 => by cases h0) hst).1) h
  · rw [g.evalLayer4Full_stripped_lki_false o hlki ls?] at h
    cases h

/-! ### Layer 6 Fast-vs-Full Agreement (`Layers/Layer6.lean`) -/

/-- Two `Layer6State`s agree on every field except static-ability timestamps
(preserving the ordered list of `StaticAbility`s in `staticsWithTs`). -/
structure Layer6State.EqUpToStaticTs (a b : Layer6State) : Prop where
  retainsBase : a.retainsBase = b.retainsBase
  retainsLandMana : a.retainsLandMana = b.retainsLandMana
  activeGrantedIdx : a.activeGrantedIdx = b.activeGrantedIdx
  kw : a.kw = b.kw
  statics : a.staticsWithTs.map Prod.fst = b.staticsWithTs.map Prod.fst
  triggers : a.triggers = b.triggers
  triggerEnvs : a.triggerEnvs = b.triggerEnvs
  activated : a.activated = b.activated
  wards : a.wards = b.wards
  prowessCount : a.prowessCount = b.prowessCount
  ironFistCount : a.ironFistCount = b.ironFistCount
  manaGrants : a.manaGrants = b.manaGrants
  lanternGrant : a.lanternGrant = b.lanternGrant
  colorlessGrant : a.colorlessGrant = b.colorlessGrant
  enchantRestrictionOverride? : a.enchantRestrictionOverride? = b.enchantRestrictionOverride?

theorem Layer6State.EqUpToStaticTs.refl (s : Layer6State) : EqUpToStaticTs s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two `Layer6UnifiedEntry` records agree on every field except `ts`. -/
private def Layer6UnifiedEntry.EqUpToTs (e₁ e₂ : Layer6UnifiedEntry) : Prop :=
  ∃ t, e₂ = { e₁ with ts := t }

private theorem Layer6UnifiedEntry.EqUpToTs.refl (e : Layer6UnifiedEntry) :
    EqUpToTs e e :=
  ⟨e.ts, by cases e; rfl⟩

private theorem applyLayer6Removal_eqUpToStaticTs (trackKw isOnBf : Bool) (rem : AbilityRemoval)
    {s₁ s₂ : Layer6State} (hs : Layer6State.EqUpToStaticTs s₁ s₂) :
    Layer6State.EqUpToStaticTs
      (applyLayer6Removal trackKw isOnBf rem s₁)
      (applyLayer6Removal trackKw isOnBf rem s₂) := by
  cases rem with
  | none => exact hs
  | loseIndestructible =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact ⟨hs.retainsBase, hs.retainsLandMana, hs.activeGrantedIdx, by rw [hs.kw],
        hs.statics, hs.triggers, hs.triggerEnvs, hs.activated, hs.wards, hs.prowessCount,
        hs.ironFistCount, hs.manaGrants, hs.lanternGrant, hs.colorlessGrant,
        hs.enchantRestrictionOverride?⟩
    · exact hs
  | loseKeywords ks =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact ⟨hs.retainsBase, hs.retainsLandMana, hs.activeGrantedIdx, by rw [hs.kw],
        hs.statics, hs.triggers, hs.triggerEnvs, hs.activated, hs.wards, hs.prowessCount,
        hs.ironFistCount, hs.manaGrants, hs.lanternGrant, hs.colorlessGrant,
        hs.enchantRestrictionOverride?⟩
    · exact hs
  | all => exact Layer6State.EqUpToStaticTs.refl {}

theorem applyLayer6Entry_eqUpToStaticTs (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf₁ tsOf₂ : Layer6UnifiedEntry → Nat × Nat)
    {s₁ s₂ : Layer6State} (hs : Layer6State.EqUpToStaticTs s₁ s₂)
    {e₁ e₂ : Layer6UnifiedEntry} (he : Layer6UnifiedEntry.EqUpToTs e₁ e₂) :
    Layer6State.EqUpToStaticTs
      (applyLayer6Entry mode trackKw isOnBf tsOf₁ s₁ e₁)
      (applyLayer6Entry mode trackKw isOnBf tsOf₂ s₂ e₂) := by
  rcases he with ⟨t, rfl⟩
  unfold applyLayer6Entry
  have hbase : Layer6State.EqUpToStaticTs
      (applyLayer6Removal trackKw isOnBf e₁.rem s₁)
      (applyLayer6Removal trackKw isOnBf e₁.rem s₂) :=
    applyLayer6Removal_eqUpToStaticTs trackKw isOnBf e₁.rem hs
  have haddStatics :
      (if mode == .keywords || e₁.addStaticsRaw.isEmpty then (#[] : Array (StaticAbility × (Nat × Nat)))
       else e₁.addStaticsRaw.map (·, tsOf₁ e₁)).map Prod.fst =
      (if mode == .keywords || e₁.addStaticsRaw.isEmpty then (#[] : Array (StaticAbility × (Nat × Nat)))
       else e₁.addStaticsRaw.map (·, tsOf₂ { e₁ with ts := t })).map Prod.fst := by
    split
    · rfl
    · simp [Array.map_map]
  have hench :
      e₁.enchantRestrictionOverride?.orElse (fun _ => (applyLayer6Removal trackKw isOnBf e₁.rem s₁).enchantRestrictionOverride?) =
      e₁.enchantRestrictionOverride?.orElse (fun _ => (applyLayer6Removal trackKw isOnBf e₁.rem s₂).enchantRestrictionOverride?) := by
    cases e₁.enchantRestrictionOverride? with
    | some _ => rfl
    | none => exact hbase.enchantRestrictionOverride?
  dsimp only
  split
  · exact ⟨hbase.retainsBase, rfl, by rw [hbase.activeGrantedIdx], by rw [hbase.kw], rfl,
      rfl, rfl, by rw [hbase.activated], rfl, rfl, rfl, rfl, rfl, rfl, hench⟩
  · split
    · refine ⟨hbase.retainsBase, rfl, by rw [hbase.activeGrantedIdx], by rw [hbase.kw], ?_,
        rfl, rfl, by rw [hbase.activated], rfl, rfl, rfl, rfl, rfl, rfl, hench⟩
      dsimp only
      rw [Array.map_append, Array.map_append, hbase.statics, haddStatics]
    · refine ⟨hbase.retainsBase, hbase.retainsLandMana, by rw [hbase.activeGrantedIdx],
        by rw [hbase.kw], ?_,
        by rw [hbase.triggers],
        by rw [hbase.triggerEnvs, hbase.triggers],
        by rw [hbase.activated], rfl, rfl,
        by rw [hbase.ironFistCount], by rw [hbase.manaGrants],
        by rw [hbase.lanternGrant], by rw [hbase.colorlessGrant], hench⟩
      dsimp only
      rw [Array.map_append, Array.map_append, hbase.statics, haddStatics]

theorem finalizeLayer6State_eqUpToStaticTs (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    {s₁ s₂ : Layer6State} (hs : Layer6State.EqUpToStaticTs s₁ s₂) :
    Layer6State.EqUpToStaticTs
      (finalizeLayer6State mode trackKw o bc oTcs intrinsicLandMana s₁)
      (finalizeLayer6State mode trackKw o bc oTcs intrinsicLandMana s₂) := by
  unfold finalizeLayer6State
  split
  · exact hs
  · split
    · exact ⟨hs.retainsBase, hs.retainsLandMana, hs.activeGrantedIdx, hs.kw, hs.statics,
        hs.triggers, hs.triggerEnvs, by rw [hs.kw, hs.activated], by rw [hs.kw],
        hs.prowessCount, hs.ironFistCount, hs.manaGrants, hs.lanternGrant, hs.colorlessGrant,
        hs.enchantRestrictionOverride?⟩
    · exact ⟨hs.retainsBase, hs.retainsLandMana, hs.activeGrantedIdx, hs.kw, hs.statics,
        by rw [hs.retainsBase, hs.kw, hs.triggers],
        by rw [hs.retainsBase, hs.kw, hs.triggerEnvs],
        by rw [hs.retainsBase, hs.retainsLandMana, hs.kw, hs.activated],
        by rw [hs.kw], by rw [hs.kw],
        hs.ironFistCount, hs.manaGrants, hs.lanternGrant, hs.colorlessGrant,
        hs.enchantRestrictionOverride?⟩

theorem evalLayer6Loop_eqUpToStaticTs
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (applyStep₁ applyStep₂ : Layer6State → Layer6UnifiedEntry → Layer6State)
    (hAp : ∀ s₁ s₂ e, Layer6State.EqUpToStaticTs s₁ s₂ → entryApplies s₁ e = entryApplies s₂ e)
    (hStep : ∀ s₁ s₂ e, Layer6State.EqUpToStaticTs s₁ s₂ →
      Layer6State.EqUpToStaticTs (applyStep₁ s₁ e) (applyStep₂ s₂ e))
    (fuel : Nat) (rem : Array Layer6UnifiedEntry)
    {s₁ s₂ : Layer6State} (hs : Layer6State.EqUpToStaticTs s₁ s₂) :
    Layer6State.EqUpToStaticTs
      (evalLayer6Loop entryApplies applyStep₁ fuel rem s₁)
      (evalLayer6Loop entryApplies applyStep₂ fuel rem s₂) := by
  induction fuel generalizing rem s₁ s₂ with
  | zero => exact hs
  | succ fuel' ih =>
    unfold evalLayer6Loop
    have hfilt : rem.filter (fun e => entryApplies s₁ e) = rem.filter (fun e => entryApplies s₂ e) := by
      congr 1; funext e; exact hAp s₁ s₂ e hs
    dsimp only
    rw [hfilt]
    split
    · rename_i hne
      have hdep : ∀ a b,
          (a.idx != b.idx && (entryApplies s₁ a != entryApplies (applyStep₁ s₁ b) a)) =
          (a.idx != b.idx && (entryApplies s₂ a != entryApplies (applyStep₂ s₂ b) a)) := by
        intro a b
        rw [hAp s₁ s₂ a hs, hAp (applyStep₁ s₁ b) (applyStep₂ s₂ b) a (hStep s₁ s₂ b hs)]
      have hchosen :
          ((rem.filter (fun e => entryApplies s₂ e)).find? (fun a =>
            !(rem.filter (fun e => entryApplies s₂ e)).any (fun b =>
              a.idx != b.idx && (entryApplies s₁ a != entryApplies (applyStep₁ s₁ b) a)))).getD
            ((rem.filter (fun e => entryApplies s₂ e))[0]'hne) =
          ((rem.filter (fun e => entryApplies s₂ e)).find? (fun a =>
            !(rem.filter (fun e => entryApplies s₂ e)).any (fun b =>
              a.idx != b.idx && (entryApplies s₂ a != entryApplies (applyStep₂ s₂ b) a)))).getD
            ((rem.filter (fun e => entryApplies s₂ e))[0]'hne) := by
        congr 2; funext a; congr 2; funext b; exact hdep a b
      rw [hchosen]
      exact ih _ (hStep s₁ s₂ _ hs)
    · exact hs

private theorem evalLayer6Loop_singleton
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (applyStep : Layer6State → Layer6UnifiedEntry → Layer6State)
    (e : Layer6UnifiedEntry) (s : Layer6State) :
    evalLayer6Loop entryApplies applyStep 1 #[e] s =
      if entryApplies s e then applyStep s e else s := by
  unfold evalLayer6Loop
  dsimp only
  cases hcond : entryApplies s e
  · have hfilt : (#[e].filter (fun x => entryApplies s x)) = #[] := by simp [hcond]
    rw [hfilt]
    simp
  · have hfilt : (#[e].filter (fun x => entryApplies s x)) = #[e] := by simp [hcond]
    rw [hfilt]
    have hne : 0 < (#[e] : Array Layer6UnifiedEntry).size := by simp
    have hfind : (#[e].find? (fun a => !(#[e].any (fun b =>
        a.idx != b.idx && (entryApplies s a != entryApplies (applyStep s b) a))))) = some e := by
      simp
    have hrem0 : (#[e].filter (fun x => x.idx != e.idx)) = #[] := by simp
    simp only [hne, ↓reduceDIte, hfind, Option.getD_some, hrem0, ↓reduceIte]
    rfl

theorem runLayer6Entries_eqUpToStaticTs (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (oObjTs : Unit → Nat × Nat) (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (pending : Array (L6TsSource × Layer6UnifiedEntry))
    {s₁ s₂ : Layer6State} (hs : Layer6State.EqUpToStaticTs s₁ s₂)
    (hApState : ∀ a b e, Layer6State.EqUpToStaticTs a b → entryApplies a e = entryApplies b e)
    (hApTs : ∀ s e₁ e₂, Layer6UnifiedEntry.EqUpToTs e₁ e₂ → entryApplies s e₁ = entryApplies s e₂)
    (hFin : ∀ a b, Layer6State.EqUpToStaticTs a b →
      Layer6State.EqUpToStaticTs (finalize a) (finalize b)) :
    Layer6State.EqUpToStaticTs
      (runLayer6Entries false mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize pending s₁)
      (runLayer6Entries true mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize pending s₂) := by
  unfold runLayer6Entries
  by_cases hemp : pending.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    exact hFin s₁ s₂ hs
  · simp only [hemp, ↓reduceIte]
    by_cases hsz1 : pending.size = 1
    · have h1F : (pending.size == 1 && !false) = true := by simp [hsz1]
      have h1T : (pending.size == 1 && !true) = false := by simp
      simp only [h1F, h1T, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
      have hpos1 : 0 < pending.size := by omega
      let p0 := pending[0]'hpos1
      have hpendEq : pending = #[p0] := by
        cases hto : pending.toList with
        | nil =>
          have : pending.size = 0 := by rw [← Array.length_toList, hto]; rfl
          omega
        | cons x xs =>
          cases xs with
          | nil =>
            have h0 : p0 = x := by
              change pending[0]'hpos1 = x
              rw [← Array.getElem_toList (h := hpos1)]
              simp [hto]
            apply Array.ext'
            rw [hto, h0]
          | cons y ys =>
            have : pending.size = ys.length + 2 := by rw [← Array.length_toList, hto]; rfl
            omega
      have hrawEq : (pending.map fun (src, e) => { e with ts := mkResolveTs (oObjTs ()) src }) =
          #[{ p0.2 with ts := mkResolveTs (oObjTs ()) p0.1 }] := by
        rw [hpendEq]
        simp
      rw [hrawEq]
      dsimp only
      have hlt2 : (1 : Nat) < 2 := by omega
      simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, hlt2,
        ↓reduceIte]
      rw [evalLayer6Loop_singleton]
      have heEq : Layer6UnifiedEntry.EqUpToTs p0.2 { p0.2 with ts := mkResolveTs (oObjTs ()) p0.1 } :=
        ⟨mkResolveTs (oObjTs ()) p0.1, rfl⟩
      have hApEq : entryApplies s₁ (pending[0]'hpos1).2 =
          entryApplies s₂ { p0.2 with ts := mkResolveTs (oObjTs ()) p0.1 } := by
        change entryApplies s₁ p0.2 = _
        rw [hApState s₁ s₂ p0.2 hs, hApTs s₂ p0.2 _ heEq]
      rw [hApEq]
      split
      · exact hFin _ _ (applyLayer6Entry_eqUpToStaticTs mode trackKw isOnBf _ _ hs heEq)
      · exact hFin s₁ s₂ hs
    · have h1F : (pending.size == 1 && !false) = false := by
        simp [hsz1]
      have h1T : (pending.size == 1 && !true) = false := by simp
      simp only [h1F, h1T, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      apply hFin
      exact evalLayer6Loop_eqUpToStaticTs entryApplies _ _ hApState
        (fun a b e hab => applyLayer6Entry_eqUpToStaticTs mode trackKw isOnBf _ _ hab
          (Layer6UnifiedEntry.EqUpToTs.refl e))
        _ _ hs

theorem evalLayer6LkiSnapshot_eqUpToStaticTs (g : Game) (mode : Layer6Mode) (o : GameObject) :
    Layer6State.EqUpToStaticTs
      (evalLayer6LkiSnapshot g false mode o)
      (evalLayer6LkiSnapshot g true mode o) := by
  unfold evalLayer6LkiSnapshot
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases hm : (mode == .keywords) = true
  · simp [hm]
  · simp [hm, Array.map_map]

private theorem mkLayer6InitState_eqUpToStaticTs (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (mappedOwnStatics : Array StaticAbility) (isMaskedOrStripped : Bool)
    (ts₁ ts₂ : Nat × Nat) :
    Layer6State.EqUpToStaticTs
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped ts₁)
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped ts₂) := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Layer6State.EqUpToStaticTs.refl _
  · split
    · refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only
      split
      · rfl
      · simp [Array.map_map]
    · refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp only
      split
      · rfl
      · simp [Array.map_map]

private theorem layer6EntryApplies_eqUpToStaticTs (g : Game) (o : GameObject)
    (oIsCreature : Bool) (l4Subtypes : Array CardSubtype)
    {s₁ s₂ : Layer6State} (hs : Layer6State.EqUpToStaticTs s₁ s₂)
    (e : Layer6UnifiedEntry) :
    layer6EntryApplies g o oIsCreature l4Subtypes s₁ e =
      layer6EntryApplies g o oIsCreature l4Subtypes s₂ e := by
  unfold layer6EntryApplies
  rw [hs.retainsBase, hs.activeGrantedIdx, hs.kw, hs.activated, hs.wards]

private theorem layer6EntryApplies_eqUpToTs (g : Game) (o : GameObject)
    (oIsCreature : Bool) (l4Subtypes : Array CardSubtype)
    (s : Layer6State) {e₁ e₂ : Layer6UnifiedEntry}
    (he : Layer6UnifiedEntry.EqUpToTs e₁ e₂) :
    layer6EntryApplies g o oIsCreature l4Subtypes s e₁ =
      layer6EntryApplies g o oIsCreature l4Subtypes s e₂ := by
  rcases he with ⟨t, rfl⟩
  rfl

private theorem evalLayer6FromPrepared_eqUpToStaticTs (g : Game) (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (ts₁ ts₂ : Nat × Nat)
    (baseTs₁ baseTs₂ : Unit → Nat × Nat) (hbt : baseTs₁ () = baseTs₂ ())
    (prep : Layer6Prepared) :
    Layer6State.EqUpToStaticTs
      (evalLayer6FromPrepared g false mode o bc ts₁ baseTs₁ prep)
      (evalLayer6FromPrepared g true mode o bc ts₂ baseTs₂ prep) := by
  unfold evalLayer6FromPrepared
  have hres : (fun objTs => resolveL6Ts g o objTs (baseTs₁ ())) =
      (fun objTs => resolveL6Ts g o objTs (baseTs₂ ())) := by
    rw [hbt]
  dsimp only
  rw [hres]
  exact runLayer6Entries_eqUpToStaticTs mode prep.trackKw o.isOnBattlefield
    (fun () => g.objectEntryTimestamp o)
    (fun objTs => resolveL6Ts g o objTs (baseTs₂ ()))
    (layer6EntryApplies g o prep.oIsCreature prep.l4Subtypes)
    (finalizeLayer6State mode prep.trackKw o bc prep.oTcs prep.intrinsicLandMana)
    prep.pending
    (mkLayer6InitState_eqUpToStaticTs mode prep.trackKw o bc prep.oTcs prep.intrinsicLandMana
      prep.mappedOwnStatics prep.isMaskedOrStripped ts₁ ts₂)
    (fun a b e hab => layer6EntryApplies_eqUpToStaticTs g o prep.oIsCreature prep.l4Subtypes hab e)
    (fun s e₁ e₂ he => layer6EntryApplies_eqUpToTs g o prep.oIsCreature prep.l4Subtypes s he)
    (fun a b hab => finalizeLayer6State_eqUpToStaticTs mode prep.trackKw o bc prep.oTcs
      prep.intrinsicLandMana hab)

theorem evalLayer6Step_eqUpToStaticTs (g : Game) (mode : Layer6Mode)
    (evalPeer? : Option (Bool → Layer6Mode → GameObject → Layer6State))
    (o : GameObject) :
    Layer6State.EqUpToStaticTs
      (evalLayer6Step g false mode evalPeer? o)
      (evalLayer6Step g true mode evalPeer? o) := by
  unfold evalLayer6Step
  split
  · exact evalLayer6LkiSnapshot_eqUpToStaticTs g mode o
  · have hbc : (g.baseCardWithTs o).1 = g.baseCard o := g.baseCardWithTs_fst o
    cases hpair : g.baseCardWithTs o with
    | mk bc0 ts0 =>
      rw [hpair] at hbc
      dsimp only at hbc
      subst hbc
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact evalLayer6FromPrepared_eqUpToStaticTs g mode o (g.baseCard o) (0, 0) ts0
        (fun () => (g.baseCard o, ts0).2) (fun () => ts0) rfl
        (evalLayer6Prepare g mode evalPeer? o (g.baseCard o))

theorem evalLayer6Aux_eqUpToStaticTs (g : Game) (mode : Layer6Mode)
    (peerFuel : Nat) (o : GameObject) :
    Layer6State.EqUpToStaticTs
      (evalLayer6Aux g false mode peerFuel o)
      (evalLayer6Aux g true mode peerFuel o) := by
  cases peerFuel with
  | zero => exact evalLayer6Step_eqUpToStaticTs g mode none o
  | succ fuel' => exact evalLayer6Step_eqUpToStaticTs g mode _ o

theorem evalLayer6Fast_eqUpToStaticTs_evalLayer6 (g : Game) (o : GameObject) :
    Layer6State.EqUpToStaticTs (g.evalLayer6Fast o) (g.evalLayer6 o) :=
  evalLayer6Aux_eqUpToStaticTs g .full 2 o

theorem evalLayer6Fast_kw (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).kw = (g.evalLayer6 o).kw :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).kw

theorem evalLayer6Fast_retainsBase (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).retainsBase = (g.evalLayer6 o).retainsBase :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).retainsBase

theorem evalLayer6Fast_retainsLandMana (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).retainsLandMana = (g.evalLayer6 o).retainsLandMana :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).retainsLandMana

theorem evalLayer6Fast_triggers (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).triggers = (g.evalLayer6 o).triggers :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).triggers

theorem evalLayer6Fast_triggerEnvs (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).triggerEnvs = (g.evalLayer6 o).triggerEnvs :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).triggerEnvs

theorem evalLayer6Fast_activated (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).activated = (g.evalLayer6 o).activated :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).activated

theorem evalLayer6Fast_wards (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).wards = (g.evalLayer6 o).wards :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).wards

theorem evalLayer6Fast_prowessCount (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).prowessCount = (g.evalLayer6 o).prowessCount :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).prowessCount

theorem evalLayer6Fast_ironFistCount (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).ironFistCount = (g.evalLayer6 o).ironFistCount :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).ironFistCount

theorem evalLayer6Fast_manaGrants (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).manaGrants = (g.evalLayer6 o).manaGrants :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).manaGrants

theorem evalLayer6Fast_lanternGrant (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).lanternGrant = (g.evalLayer6 o).lanternGrant :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).lanternGrant

theorem evalLayer6Fast_colorlessGrant (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).colorlessGrant = (g.evalLayer6 o).colorlessGrant :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).colorlessGrant

theorem evalLayer6Fast_enchantRestrictionOverride? (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).enchantRestrictionOverride? =
      (g.evalLayer6 o).enchantRestrictionOverride? :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).enchantRestrictionOverride?

theorem evalLayer6Fast_statics_fst (g : Game) (o : GameObject) :
    (g.evalLayer6Fast o).staticsWithTs.map Prod.fst =
      (g.evalLayer6 o).staticsWithTs.map Prod.fst :=
  (g.evalLayer6Fast_eqUpToStaticTs_evalLayer6 o).statics

/-! ### LKI Snapshots (`Layers/Snapshot.lean`) -/

theorem snapshot_id_eq (g : Game) (o : GameObject) :
    (g.snapshot o).id = some o.id := rfl

theorem snapshot_owner_eq (g : Game) (o : GameObject) :
    (g.snapshot o).owner = o.owner := rfl

/-! ### CR 614–616 Replacement Loop & Player/Attack Helpers (`Layers/ReplacementLoop.lean`) -/

private theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · have h1 : (a == b) = false := beq_false_of_ne h
    have h2 : (b == a) = false := beq_false_of_ne (Ne.symm h)
    rw [h1, h2]

private theorem bool_beq_comm (a b : Bool) : (a == b) = (b == a) := by
  cases a <;> cases b <;> rfl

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
  cases x <;> cases y <;> simp only [replClassCommutes]
  · exact counterKind_bne_comm _ _
  · rw [counterKind_bne_comm, nat_beq_comm]
  · rw [Bool.and_comm (Option.isSome _), option_counterKind_bne_comm,
      Bool.and_comm (_ == 1), Bool.and_comm (_ == 0)]
  · rw [Bool.and_comm (_ == 1), Bool.and_comm (_ == 0)]
  · rw [Bool.and_comm (_ == 1), Bool.and_comm (_ == 0)]
  · rw [nat_beq_comm, bool_beq_comm]
  · exact Bool.and_comm _ _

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
      rw [Bool.or_comm]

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

private theorem player_eq_playerOf (g : Game) (q : PlayerId) (hq : g.HasPlayer q) :
    g.player q = g.playerOf q hq := by
  unfold player playerOf
  exact getElem!_pos g.players q.idx hq

private theorem stillInGame_eq_of_hasPlayer (g : Game) (q : PlayerId) (hq : g.HasPlayer q) :
    g.stillInGame q = (!(g.playerOf q hq).lost && !(g.playerOf q hq).leftTheGame) := by
  unfold stillInGame
  rw [player_eq_playerOf g q hq]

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
