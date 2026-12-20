import Mtg.Engine.Game.Layers.Layer4

/-!
# CR 305.7 & CR 702.161 Layer 4 Proofs (`Mtg.Engine.Proofs.LayersLayer4`)

Non-precompiled Tier-B kernel-checked post-condition theorem suite for
`Layer4Result.strippedRulesTextByBasicLandSet` and CR 702.161a Living metal
in `Layers/Layer4.lean`:
- `stepLayer4Stripped_nonLand_false`
- `stepLayer4Stripped_imp_land`
- `stepLayer4Stripped_basicLandSet_true`
- `stepLayer4Stripped_nonBasicLandSet_false`
- `stepLayer4Stripped_apply_imp_basicLandSubtype`
- `evalLayer4Loop_stripped_inv`
- `evalLayer4Full_stripped_lki_false`
- `evalLayer4Full_stripped_nonBattlefield_false`
- `evalLayer4Full_stripped_sound`
- `livingMetalTypeMod_apply_preserves_subtypes_supertypes`
- `livingMetalTypeMod_apply_adds_artifact_creature`
- `livingMetalTypeMod_stepLayer4Stripped_false`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqSetOrAddL4 : LawfulBEq SetOrAdd where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by
    cases a <;> rfl

namespace Game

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
      rcases Bool.and_eq_true _ _ |>.mp hs0Cond with ⟨hs0Land, hs0NotRem⟩
      have hs0InRes : s0 ∈ (mod.apply cur.1 cur.2.1 cur.2.2).2.1 := by
        unfold TypeSetMod.apply
        rw [hmode]
        let ts1 := if mod.types.isEmpty then cur.1 else mod.types
        let ts' := if mod.removeTypes.isEmpty then ts1 else ts1.filter (!mod.removeTypes.contains ·)
        let subs1 :=
          if !mod.subtypes.isEmpty then
            if mod.types.isEmpty && mod.subtypes.all (·.kind == .land) then
              cur.2.1.filter (fun s => s.kind != .land && CardSubtype.isCorrelatedWith ts' s) ++ mod.subtypes
            else mod.subtypes
          else
            let base := cur.2.1.filter (CardSubtype.isCorrelatedWith ts')
            if mod.removeAllLandTypes then base.filter (·.kind != .land) else base
        let subs2 := if mod.removeAllCreatureTypes then subs1.filter (·.kind != .creature) else subs1
        change s0 ∈ if mod.removeSubtypes.isEmpty then subs2 else subs2.filter (!mod.removeSubtypes.contains ·)
        have hs0InSubs1 : s0 ∈ subs1 := by
          change s0 ∈ if !mod.subtypes.isEmpty then
              if mod.types.isEmpty && mod.subtypes.all (·.kind == .land) then
                cur.2.1.filter (fun s => s.kind != .land && CardSubtype.isCorrelatedWith ts' s) ++ mod.subtypes
              else mod.subtypes
            else _
          simp only [hsubsNe, ↓reduceIte]
          by_cases hlandOnly : (mod.types.isEmpty && mod.subtypes.all (·.kind == .land)) = true
          · simp only [hlandOnly, ↓reduceIte]; exact Array.mem_append_right _ hs0InSubs
          · simp only [hlandOnly]; exact hs0InSubs
        have hs0InSubs2 : s0 ∈ subs2 := by
          change s0 ∈ if mod.removeAllCreatureTypes then subs1.filter (·.kind != .creature) else subs1
          by_cases hremCre : mod.removeAllCreatureTypes = true
          · simp only [hremCre, ↓reduceIte]
            exact Array.mem_filter.mpr ⟨hs0InSubs1, by
              cases hk : s0.kind <;> rw [hk] at hs0Land <;> first | exact absurd hs0Land (by decide) | decide⟩
          · simp only [hremCre]; exact hs0InSubs1
        by_cases hremSub : mod.removeSubtypes.isEmpty = true
        · simp only [hremSub, ↓reduceIte]; exact hs0InSubs2
        · simp only [hremSub]; exact Array.mem_filter.mpr ⟨hs0InSubs2, hs0NotRem⟩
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
    unfold evalLayer4NonBattlefieldWithPeers evalLayer4NonBattlefield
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

private theorem applyBoardL4Effect_stripped_inv
    (matchesObj : Array BoardL4Obj → BoardL4Effect → BoardL4Obj → Bool)
    (state : Array BoardL4Obj) (e : BoardL4Effect)
    (hinv : ∀ entry ∈ state, entry.stripped = true →
      entry.cur.1.contains .land = true ∧ entry.cur.2.1.any CardSubtype.isBasicLandType = true) :
    ∀ entry ∈ applyBoardL4Effect matchesObj state e, entry.stripped = true →
      entry.cur.1.contains .land = true ∧ entry.cur.2.1.any CardSubtype.isBasicLandType = true := by
  intro entry hmem hst
  unfold applyBoardL4Effect at hmem
  rcases Array.mem_map.mp hmem with ⟨orig, horig, rfl⟩
  dsimp only at hst ⊢
  split at hst
  · rename_i hm
    simp only [hm, ↓reduceIte]
    exact ⟨stepLayer4Stripped_imp_land _ _ _ hst,
      stepLayer4Stripped_apply_imp_basicLandSubtype _ _ _ hst⟩
  · rename_i hm
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    exact hinv orig horig hst

theorem evalLayer4BoardLoop_stripped_inv
    (matchesObj : Array BoardL4Obj → BoardL4Effect → BoardL4Obj → Bool)
    (fuel : Nat) (rem : Array BoardL4Effect) (state : Array BoardL4Obj)
    (hinv : ∀ entry ∈ state, entry.stripped = true →
      entry.cur.1.contains .land = true ∧ entry.cur.2.1.any CardSubtype.isBasicLandType = true) :
    ∀ entry ∈ evalLayer4BoardLoop matchesObj fuel rem state, entry.stripped = true →
      entry.cur.1.contains .land = true ∧ entry.cur.2.1.any CardSubtype.isBasicLandType = true := by
  induction fuel generalizing rem state with
  | zero =>
    unfold evalLayer4BoardLoop
    exact hinv
  | succ fuel' ih =>
    unfold evalLayer4BoardLoop
    dsimp only
    split
    · exact ih _ _ (applyBoardL4Effect_stripped_inv matchesObj state _ hinv)
    · exact hinv

private theorem evalLayer4BoardBranch_stripped_inv
    (cond : Bool) (initState : Array BoardL4Obj)
    (matchesObj : Array BoardL4Obj → BoardL4Effect → BoardL4Obj → Bool)
    (fuel : Nat) (rem : Array BoardL4Effect)
    (hinit : ∀ entry ∈ initState, entry.stripped = true →
      entry.cur.1.contains .land = true ∧ entry.cur.2.1.any CardSubtype.isBasicLandType = true) :
    ∀ entry ∈ (if cond = true then initState else evalLayer4BoardLoop matchesObj fuel rem initState),
      entry.stripped = true →
      entry.cur.1.contains .land = true ∧ entry.cur.2.1.any CardSubtype.isBasicLandType = true := by
  cases cond
  · exact evalLayer4BoardLoop_stripped_inv matchesObj fuel rem initState hinit
  · exact hinit

theorem evalLayer4Board_stripped_inv (g : Game) (ls? : Option LayerSummary := none) :
    ∀ entry ∈ g.evalLayer4Board ls?, entry.stripped = true →
      entry.cur.1.contains .land = true ∧ entry.cur.2.1.any CardSubtype.isBasicLandType = true := by
  unfold evalLayer4Board
  dsimp only
  apply evalLayer4BoardBranch_stripped_inv
  intro entry hmem hst
  rcases Array.mem_map.mp hmem with ⟨o, _, rfl⟩
  cases hst

theorem evalLayer4FinishWith_stripped_sound (g : Game) (partyOf : PartySizeOracle)
    (o : GameObject) (prep : Layer4Prepared)
    (h : (g.evalLayer4FinishWith partyOf o prep).strippedRulesTextByBasicLandSet = true) :
    (g.evalLayer4FinishWith partyOf o prep).types.contains .land = true := by
  unfold evalLayer4FinishWith at h ⊢
  dsimp only at h ⊢
  exact evalLayer4Branch_stripped_sound _ _ _ _ _
    (fun hst => (evalLayer4Loop_stripped_inv _ _ _ _ false (fun h0 => by cases h0) hst).1) h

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
      unfold evalLayer4Finish at h ⊢
      by_cases hemp : (g.evalLayer4Prepare o ls?).pending.isEmpty = true
      · simp only [hemp, ↓reduceIte] at h
        cases h
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hparty : g.hasAnyPartyL4Static none = true
        · simp only [hparty, ↓reduceIte] at h ⊢
          cases hfind : (g.evalLayer4Board none).find? (fun e => e.obj.id == o.id) with
          | none =>
            simp only [hfind] at h ⊢
            exact evalLayer4FinishWith_stripped_sound g _ o _ h
          | some e =>
            simp only [hfind] at h ⊢
            have hmem : e ∈ g.evalLayer4Board none := Array.mem_of_find?_eq_some hfind
            exact (evalLayer4Board_stripped_inv g none e hmem h).1
        · simp only [hparty, Bool.false_eq_true, ↓reduceIte] at h ⊢
          split at h
          · rename_i hpu
            simp only [hpu, ↓reduceIte]
            exact evalLayer4FinishWith_stripped_sound g _ o _ h
          · rename_i hpu
            simp only [hpu, Bool.false_eq_true, ↓reduceIte]
            exact evalLayer4FinishWith_stripped_sound g _ o _ h
  · rw [g.evalLayer4Full_stripped_lki_false o hlki ls?] at h
    cases h

/-! ### Layer 4 CR 702.161a Living Metal Contracts (`Layers/Layer4.lean`) -/

private theorem cardType_ofNat_ctorIdxL4 (t : CardType) : CardType.ofNat t.ctorIdx = t := by
  cases t <;> rfl

private local instance instLawfulBEqCardTypeL4 : LawfulBEq CardType where
  eq_of_beq {a b} h := by
    have hidx : a.ctorIdx = b.ctorIdx := beq_iff_eq.mp h
    have h1 := congrArg CardType.ofNat hidx
    rw [cardType_ofNat_ctorIdxL4, cardType_ofNat_ctorIdxL4] at h1
    exact h1
  rfl {a} := beq_self_eq_true a.ctorIdx

/-- CR 702.161a: Applying Living metal's `TypeSetMod` adds types only (`"in addition to its other
types"`), leaving subtypes and supertypes unchanged. -/
theorem livingMetalTypeMod_apply_preserves_subtypes_supertypes
    (ts : Array CardType) (subs : Array CardSubtype) (sups : Array Supertype) :
    (KeywordAbility.livingMetalTypeMod.apply ts subs sups).2.1 = subs ∧
    (KeywordAbility.livingMetalTypeMod.apply ts subs sups).2.2 = sups := by
  exact ⟨rfl, rfl⟩

/-- CR 702.161a: Applying Living metal's `TypeSetMod` ensures `.artifact` and `.creature` are both
present while preserving every pre-existing card type in `ts`. -/
theorem livingMetalTypeMod_apply_adds_artifact_creature
    (ts : Array CardType) (subs : Array CardSubtype) (sups : Array Supertype) :
    CardType.artifact ∈ (KeywordAbility.livingMetalTypeMod.apply ts subs sups).1 ∧
    CardType.creature ∈ (KeywordAbility.livingMetalTypeMod.apply ts subs sups).1 ∧
    ∀ t ∈ ts, t ∈ (KeywordAbility.livingMetalTypeMod.apply ts subs sups).1 := by
  let ts1 := if ts.contains .artifact then ts else ts.push .artifact
  let ts2 := if ts1.contains .creature then ts1 else ts1.push .creature
  have hEq : (KeywordAbility.livingMetalTypeMod.apply ts subs sups).1 = ts2 := rfl
  rw [hEq]
  have hPushMem : ∀ (a : Array CardType) (x : CardType),
      x ∈ (if a.contains x then a else a.push x) ∧
      ∀ y ∈ a, y ∈ (if a.contains x then a else a.push x) := by
    intro a x
    by_cases hc : a.contains x = true
    · simp only [hc, ↓reduceIte]
      exact ⟨Array.contains_iff_mem.mp hc, fun y hy => hy⟩
    · simp only [hc]
      exact ⟨Array.mem_push_self, fun y hy => Array.mem_push_of_mem x hy⟩
  have h1 := hPushMem ts .artifact
  have h2 := hPushMem ts1 .creature
  exact ⟨h2.2 .artifact h1.1, h2.1, fun t ht => h2.2 t (h1.2 t ht)⟩

/-- CR 702.161a / 305.7: Living metal never initiates basic-land-type rules-text stripping. -/
theorem livingMetalTypeMod_stepLayer4Stripped_false
    (next : Array CardType × Array CardSubtype × Array Supertype) :
    stepLayer4Stripped KeywordAbility.livingMetalTypeMod next false = false := by
  unfold stepLayer4Stripped KeywordAbility.livingMetalTypeMod
  cases hland : next.1.contains .land <;> simp

end Game
end Mtg.Engine
