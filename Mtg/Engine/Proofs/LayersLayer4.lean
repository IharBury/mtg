import Mtg.Engine.Game.Layers.Layer4

/-!
# CR 305.7 Layer 4 Basic-Land-Type Stripping Proofs (`Mtg.Engine.Proofs.LayersLayer4`)

Non-precompiled Tier-B kernel-checked post-condition theorem suite for
`Layer4Result.strippedRulesTextByBasicLandSet` in `Layers/Layer4.lean`:
- `stepLayer4Stripped_nonLand_false`
- `stepLayer4Stripped_imp_land`
- `stepLayer4Stripped_basicLandSet_true`
- `stepLayer4Stripped_nonBasicLandSet_false`
- `stepLayer4Stripped_apply_imp_basicLandSubtype`
- `evalLayer4Loop_stripped_inv`
- `evalLayer4Full_stripped_lki_false`
- `evalLayer4Full_stripped_nonBattlefield_false`
- `evalLayer4Full_stripped_sound`.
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
        have hs0InSubs2 : s0 ∈
            (if mod.removeAllCreatureTypes then
              (if mod.types.isEmpty && mod.subtypes.all (·.kind == .land) then
                cur.2.1.filter (fun s => s.kind != .land && CardSubtype.isCorrelatedWith
                  (if mod.removeTypes.isEmpty then (if mod.types.isEmpty then cur.1 else mod.types)
                   else (if mod.types.isEmpty then cur.1 else mod.types).filter (!mod.removeTypes.contains ·)) s) ++ mod.subtypes
              else mod.subtypes).filter (·.kind != .creature)
            else
              if mod.types.isEmpty && mod.subtypes.all (·.kind == .land) then
                cur.2.1.filter (fun s => s.kind != .land && CardSubtype.isCorrelatedWith
                  (if mod.removeTypes.isEmpty then (if mod.types.isEmpty then cur.1 else mod.types)
                   else (if mod.types.isEmpty then cur.1 else mod.types).filter (!mod.removeTypes.contains ·)) s) ++ mod.subtypes
              else mod.subtypes) := by
          split
          · exact Array.mem_filter.mpr ⟨hs0InSubs1, by cases h : s0.kind <;> rw [h] at hs0Land <;> first | exact absurd hs0Land (by decide) | decide⟩
          · exact hs0InSubs1
        split
        · exact hs0InSubs2
        · exact Array.mem_filter.mpr ⟨hs0InSubs2, hs0NotRem⟩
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

end Game
end Mtg.Engine
