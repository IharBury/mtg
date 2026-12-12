import Mtg.Engine.Game.Layers.Layer6
import Mtg.Engine.Proofs.LayersLayer13

/-!
# CR 613.1f Layer 6 Fast-vs-Full Agreement Proofs (`Mtg.Engine.Proofs.LayersLayer6`)

Non-precompiled Tier-B kernel-checked post-condition theorem suite for
`evalLayer6Fast` vs. `evalLayer6` in `Layers/Layer6.lean`:
- `Layer6State.EqUpToStaticTs` & `Layer6State.EqUpToStaticTs.refl`
- `applyLayer6Entry_eqUpToStaticTs`, `finalizeLayer6State_eqUpToStaticTs`,
  `evalLayer6Loop_eqUpToStaticTs`, `runLayer6Entries_eqUpToStaticTs`,
  `evalLayer6LkiSnapshot_eqUpToStaticTs`, `evalLayer6Step_eqUpToStaticTs`,
  `evalLayer6Aux_eqUpToStaticTs`, `evalLayer6Fast_eqUpToStaticTs_evalLayer6`
- Individual field projections (`evalLayer6Fast_kw`, `evalLayer6Fast_retainsBase`,
  `evalLayer6Fast_retainsLandMana`, `evalLayer6Fast_triggers`,
  `evalLayer6Fast_triggerEnvs`, `evalLayer6Fast_activated`, `evalLayer6Fast_wards`,
  `evalLayer6Fast_prowessCount`, `evalLayer6Fast_ironFistCount`,
  `evalLayer6Fast_manaGrants`, `evalLayer6Fast_lanternGrant`,
  `evalLayer6Fast_colorlessGrant`, `evalLayer6Fast_enchantRestrictionOverride?`,
  `evalLayer6Fast_statics_fst`).
-/

namespace Mtg.Engine
namespace Game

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

theorem finalizeLayer6State_eqUpToStaticTs (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility) := none)
    {s₁ s₂ : Layer6State} (hs : Layer6State.EqUpToStaticTs s₁ s₂) :
    Layer6State.EqUpToStaticTs
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? s₁)
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? s₂) := by
  unfold finalizeLayer6State
  extract_lets _ st₁ kwEq₁ _ baseTrigs₁ impTrig₁ evTrig₁ kwTrigs₁ baseOwnAct₁ kwActRaw₁ kwAct₁
    baseLandMana₁ prefixTrigs₁ finalTrigEnvs₁ st₂ kwEq₂ baseTrigs₂ impTrig₂ evTrig₂ kwTrigs₂
    baseOwnAct₂ kwActRaw₂ kwAct₂ baseLandMana₂ prefixTrigs₂ finalTrigEnvs₂
  have hst : Layer6State.EqUpToStaticTs st₁ st₂ := by
    dsimp only [st₁, st₂]
    rw [hs.kw]
    split
    · split
      · exact hs
      · exact applyLayer6Removal_eqUpToStaticTs true true _ hs
    · exact hs
  split
  · exact hst
  · split
    · refine ⟨hst.retainsBase, hst.retainsLandMana, hst.activeGrantedIdx, hst.kw, hst.statics,
        hst.triggers, hst.triggerEnvs, ?_, by rw [hst.kw],
        hst.prowessCount, hst.ironFistCount, hst.manaGrants, hst.lanternGrant, hst.colorlessGrant,
        hst.enchantRestrictionOverride?⟩
      simp only [kwEq₁, kwEq₂, hst.kw, hst.activated]
    · refine ⟨hst.retainsBase, hst.retainsLandMana, hst.activeGrantedIdx, hst.kw, hst.statics,
        ?_, ?_, ?_, by rw [hst.kw], by rw [hst.kw],
        hst.ironFistCount, hst.manaGrants, hst.lanternGrant, hst.colorlessGrant,
        hst.enchantRestrictionOverride?⟩
      · simp only [prefixTrigs₁, prefixTrigs₂, baseTrigs₁, baseTrigs₂, impTrig₁, impTrig₂,
          evTrig₁, evTrig₂, kwTrigs₁, kwTrigs₂, hst.retainsBase, hst.kw, hst.triggers]
      · simp only [finalTrigEnvs₁, finalTrigEnvs₂, prefixTrigs₁, prefixTrigs₂, baseTrigs₁,
          baseTrigs₂, impTrig₁, impTrig₂, evTrig₁, evTrig₂, kwTrigs₁, kwTrigs₂, hst.retainsBase,
          hst.kw, hst.triggerEnvs]
      · simp only [baseOwnAct₁, baseOwnAct₂, kwAct₁, kwAct₂, kwActRaw₁, kwActRaw₂,
          baseLandMana₁, baseLandMana₂, hst.retainsBase, hst.retainsLandMana, hst.kw,
          hst.activated]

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
    (finalizeLayer6State g mode prep.trackKw o bc prep.oTcs prep.intrinsicLandMana
      (some prep.peerStaticsOf))
    prep.pending
    (mkLayer6InitState_eqUpToStaticTs mode prep.trackKw o bc prep.oTcs prep.intrinsicLandMana
      prep.mappedOwnStatics prep.isMaskedOrStripped ts₁ ts₂)
    (fun a b e hab => layer6EntryApplies_eqUpToStaticTs g o prep.oIsCreature prep.l4Subtypes hab e)
    (fun s e₁ e₂ he => layer6EntryApplies_eqUpToTs g o prep.oIsCreature prep.l4Subtypes s he)
    (fun a b hab => finalizeLayer6State_eqUpToStaticTs g mode prep.trackKw o bc prep.oTcs
      prep.intrinsicLandMana (some prep.peerStaticsOf) hab)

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

/-- CR 702.45a: `expandedKeywordTriggers` expands a single `Bushido N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_bushido_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .bushido n] =
      (KeywordAbility.expand (.counted .bushido n)).triggeredAbilities := rfl

/-- CR 702.45b: `expandedKeywordTriggers` preserves multiplicity for multiple `Bushido` instances
so each triggers separately. -/
theorem expandedKeywordTriggers_bushido_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .bushido n, .counted .bushido m] =
      (KeywordAbility.expand (.counted .bushido n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .bushido m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.45a / 702.178b: Bushido functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_bushido (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .bushido n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.70a: `expandedKeywordTriggers` expands a single `Poisonous N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_poisonous_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .poisonous n] =
      (KeywordAbility.expand (.counted .poisonous n)).triggeredAbilities := rfl

/-- CR 702.70b: `expandedKeywordTriggers` preserves multiplicity for multiple `Poisonous`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_poisonous_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .poisonous n, .counted .poisonous m] =
      (KeywordAbility.expand (.counted .poisonous n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .poisonous m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.70a / 702.178b: Poisonous functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_poisonous (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .poisonous n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.115a: `expandedKeywordTriggers` expands a single `Ingest` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_ingest_singleton :
    expandedKeywordTriggers #[Keyword.ingest] =
      (KeywordAbility.expand Keyword.ingest).triggeredAbilities := rfl

/-- CR 702.115b: `expandedKeywordTriggers` preserves multiplicity for multiple `Ingest`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_ingest_pair :
    expandedKeywordTriggers #[Keyword.ingest, Keyword.ingest] =
      (KeywordAbility.expand Keyword.ingest).triggeredAbilities ++
        (KeywordAbility.expand Keyword.ingest).triggeredAbilities := rfl

/-- CR 113.6 / 702.115a / 702.178b: Ingest functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_ingest (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.ingest = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.68a: `expandedKeywordTriggers` expands a single `Frenzy N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_frenzy_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .frenzy n] =
      (KeywordAbility.expand (.counted .frenzy n)).triggeredAbilities := rfl

/-- CR 702.68b: `expandedKeywordTriggers` preserves multiplicity for multiple `Frenzy`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_frenzy_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .frenzy n, .counted .frenzy m] =
      (KeywordAbility.expand (.counted .frenzy n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .frenzy m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.68a / 702.178b: Frenzy functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_frenzy (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .frenzy n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.130a: `expandedKeywordTriggers` expands a single `Afflict N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_afflict_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .afflict n] =
      (KeywordAbility.expand (.counted .afflict n)).triggeredAbilities := rfl

/-- CR 702.130b: `expandedKeywordTriggers` preserves multiplicity for multiple `Afflict`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_afflict_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .afflict n, .counted .afflict m] =
      (KeywordAbility.expand (.counted .afflict n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .afflict m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.130a / 702.178b: Afflict functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_afflict (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .afflict n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.23a: `expandedKeywordTriggers` expands a single `Rampage N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_rampage_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .rampage n] =
      (KeywordAbility.expand (.counted .rampage n)).triggeredAbilities := rfl

/-- CR 702.23c: `expandedKeywordTriggers` preserves multiplicity for multiple `Rampage`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_rampage_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .rampage n, .counted .rampage m] =
      (KeywordAbility.expand (.counted .rampage n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .rampage m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.23a / 702.178b: Rampage functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_rampage (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .rampage n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.182a: `expandedKeywordTriggers` expands a single `Job select` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_jobSelect_singleton :
    expandedKeywordTriggers #[Keyword.jobSelect] =
      (KeywordAbility.expand Keyword.jobSelect).triggeredAbilities := rfl

/-- CR 113.2c / 702.182a: `expandedKeywordTriggers` preserves multiplicity for multiple
`Job select` instances so each triggers separately. -/
theorem expandedKeywordTriggers_jobSelect_pair :
    expandedKeywordTriggers #[Keyword.jobSelect, Keyword.jobSelect] =
      (KeywordAbility.expand Keyword.jobSelect).triggeredAbilities ++
        (KeywordAbility.expand Keyword.jobSelect).triggeredAbilities := rfl

/-- CR 113.6 / 702.182a / 702.178b: Job select functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_jobSelect (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.jobSelect = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.163a: `expandedKeywordTriggers` expands a single `For Mirrodin!` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_forMirrodin_singleton :
    expandedKeywordTriggers #[Keyword.forMirrodin] =
      (KeywordAbility.expand Keyword.forMirrodin).triggeredAbilities := rfl

/-- CR 113.2c / 702.163a: `expandedKeywordTriggers` preserves multiplicity for multiple
`For Mirrodin!` instances so each triggers separately. -/
theorem expandedKeywordTriggers_forMirrodin_pair :
    expandedKeywordTriggers #[Keyword.forMirrodin, Keyword.forMirrodin] =
      (KeywordAbility.expand Keyword.forMirrodin).triggeredAbilities ++
        (KeywordAbility.expand Keyword.forMirrodin).triggeredAbilities := rfl

/-- CR 113.6 / 702.163a / 702.178b: For Mirrodin! functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_forMirrodin (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.forMirrodin = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.107a: Outlast is an activated ability, not a triggered ability, so
`expandedKeywordTriggers` produces no triggers for it. -/
theorem expandedKeywordTriggers_outlast (c : CostSpec) :
    expandedKeywordTriggers #[.outlast c] = #[] := rfl

/-- CR 702.107a: `KeywordAbility.expandAll` expands a single `Outlast [cost]` into its
`ActivatedAbility.outlastAbility`. -/
theorem expandAll_outlast_singleton (c : CostSpec) :
    (KeywordAbility.expandAll #[.outlast c]).activatedAbilities =
      #[ActivatedAbility.outlastAbility c] := by
  simp [KeywordAbility.expandAll, KeywordAbility.expand, ExpandedKeyword.mergeAll,
    ExpandedKeyword.merge, ExpandedKeyword.empty]

/-- CR 113.2c / 702.107a: `KeywordAbility.expandAll` preserves multiple `Outlast` instances in
order so each functions as a separate activated ability. -/
theorem expandAll_outlast_pair (c₁ c₂ : CostSpec) :
    (KeywordAbility.expandAll #[.outlast c₁, .outlast c₂]).activatedAbilities =
      #[ActivatedAbility.outlastAbility c₁, ActivatedAbility.outlastAbility c₂] := by
  simp [KeywordAbility.expandAll, KeywordAbility.expand, ExpandedKeyword.mergeAll,
    ExpandedKeyword.merge, ExpandedKeyword.empty]

/-- CR 113.6 / 702.107a / 702.178b: Outlast functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_outlast (zk : ZoneKind) (c : CostSpec) :
    keywordFunctionsInZone zk (.outlast c) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.46a: `expandedKeywordTriggers` expands a single `Soulshift N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_soulshift_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .soulshift n] =
      (KeywordAbility.expand (.counted .soulshift n)).triggeredAbilities := rfl

/-- CR 702.46b: `expandedKeywordTriggers` preserves multiplicity for multiple `Soulshift`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_soulshift_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .soulshift n, .counted .soulshift m] =
      (KeywordAbility.expand (.counted .soulshift n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .soulshift m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.46a / 702.178b: Soulshift functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_soulshift (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .soulshift n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.32a: `expandedKeywordTriggers` expands a single `Fading N` instance into its
`KeywordAbility.expand` upkeep triggered ability. -/
theorem expandedKeywordTriggers_fading_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .fading n] =
      (KeywordAbility.expand (.counted .fading n)).triggeredAbilities := rfl

/-- CR 113.2c: `expandedKeywordTriggers` preserves multiplicity for multiple `Fading`
instances so each triggers separately at the beginning of your upkeep. -/
theorem expandedKeywordTriggers_fading_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .fading n, .counted .fading m] =
      (KeywordAbility.expand (.counted .fading n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .fading m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.32a / 702.178b: Fading's upkeep trigger functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_fading (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .fading n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.105a: `expandedKeywordTriggers` expands a single `Dethrone` instance into its
`KeywordAbility.expand` attack triggered ability. -/
theorem expandedKeywordTriggers_dethrone_singleton :
    expandedKeywordTriggers #[Keyword.dethrone] =
      (KeywordAbility.expand Keyword.dethrone).triggeredAbilities := rfl

/-- CR 702.105b: `expandedKeywordTriggers` preserves multiplicity for multiple `Dethrone`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_dethrone_pair :
    expandedKeywordTriggers #[Keyword.dethrone, Keyword.dethrone] =
      (KeywordAbility.expand Keyword.dethrone).triggeredAbilities ++
        (KeywordAbility.expand Keyword.dethrone).triggeredAbilities := rfl

/-- CR 113.6 / 702.105a / 702.178b: Dethrone functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_dethrone (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.dethrone = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.25a: `expandedKeywordTriggers` expands a single `Flanking` instance into its
`KeywordAbility.expand` declare-blockers triggered ability. -/
theorem expandedKeywordTriggers_flanking_singleton :
    expandedKeywordTriggers #[Keyword.flanking] =
      (KeywordAbility.expand Keyword.flanking).triggeredAbilities := rfl

/-- CR 702.25b: `expandedKeywordTriggers` preserves multiplicity for multiple `Flanking`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_flanking_pair :
    expandedKeywordTriggers #[Keyword.flanking, Keyword.flanking] =
      (KeywordAbility.expand Keyword.flanking).triggeredAbilities ++
        (KeywordAbility.expand Keyword.flanking).triggeredAbilities := rfl

/-- CR 113.6 / 702.25a / 702.178b: Flanking functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_flanking (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.flanking = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.123a: `expandedKeywordTriggers` expands a single `Fabricate N` instance into its
`KeywordAbility.expand` enters-the-battlefield triggered ability. -/
theorem expandedKeywordTriggers_fabricate_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .fabricate n] =
      (KeywordAbility.expand (.counted .fabricate n)).triggeredAbilities := rfl

/-- CR 702.123b: `expandedKeywordTriggers` preserves multiplicity for multiple `Fabricate`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_fabricate_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .fabricate n, .counted .fabricate m] =
      (KeywordAbility.expand (.counted .fabricate n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .fabricate m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.123a / 702.178b: Fabricate functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_fabricate (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .fabricate n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.149a: `expandedKeywordTriggers` expands a single `Training` instance into its
`KeywordAbility.expand` attack triggered ability. -/
theorem expandedKeywordTriggers_training_singleton :
    expandedKeywordTriggers #[Keyword.training] =
      (KeywordAbility.expand Keyword.training).triggeredAbilities := rfl

/-- CR 702.149b: `expandedKeywordTriggers` preserves multiplicity for multiple `Training`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_training_pair :
    expandedKeywordTriggers #[Keyword.training, Keyword.training] =
      (KeywordAbility.expand Keyword.training).triggeredAbilities ++
        (KeywordAbility.expand Keyword.training).triggeredAbilities := rfl

/-- CR 113.6 / 702.149a / 702.178b: Training functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_training (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.training = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.161a: Living metal is a static ability and produces no triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_livingMetal_empty :
    expandedKeywordTriggers #[Keyword.livingMetal] = #[] := rfl

/-- CR 113.6 / 702.161a / 702.178b: Living metal functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_livingMetal (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.livingMetal = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.54a–b: Bloodthirst is an ETB static replacement ability and produces no triggered
abilities in `expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_bloodthirst_empty (n : Nat) :
    expandedKeywordTriggers #[.counted .bloodthirst n] = #[] ∧
    expandedKeywordTriggers #[Keyword.bloodthirstX] = #[] :=
  ⟨rfl, rfl⟩

/-- CR 113.6 / 702.54a–b / 702.178b: Bloodthirst functions exclusively on the battlefield
(and during CR 614.12 enters-the-battlefield lookahead). -/
theorem keywordFunctionsInZone_bloodthirst (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .bloodthirst n) = (zk == .battlefield) ∧
    keywordFunctionsInZone zk Keyword.bloodthirstX = (zk == .battlefield) := by
  constructor <;> (cases zk <;> rfl)

/-- CR 702.64a: Absorb is a static prevention ability and produces no triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_absorb_empty (n : Nat) :
    expandedKeywordTriggers #[.counted .absorb n] = #[] := rfl

/-- CR 113.6 / 702.64a / 702.178b: Absorb functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_absorb (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .absorb n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.112a: `expandedKeywordTriggers` expands a single `Renown N` instance into its
`KeywordAbility.expand` combat-damage triggered ability. -/
theorem expandedKeywordTriggers_renown_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .renown n] =
      (KeywordAbility.expand (.counted .renown n)).triggeredAbilities := rfl

/-- CR 702.112c: `expandedKeywordTriggers` preserves multiplicity for multiple `Renown`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_renown_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .renown n, .counted .renown m] =
      (KeywordAbility.expand (.counted .renown n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .renown m)).triggeredAbilities := rfl

/-- CR 113.6 / 702.112a / 702.178b: Renown functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_renown (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .renown n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.77a: Reinforce is an activated ability, not a triggered ability, so
`expandedKeywordTriggers` produces no triggers for it. -/
theorem expandedKeywordTriggers_reinforce (n? : Option Nat) (c : CostSpec) :
    expandedKeywordTriggers #[.reinforce n? c] = #[] := rfl

/-- CR 702.77a: `KeywordAbility.expandAll` expands a single `Reinforce N/X—[cost]` into its
`ActivatedAbility.reinforceAbility`. -/
theorem expandAll_reinforce_singleton (n? : Option Nat) (c : CostSpec) :
    (KeywordAbility.expandAll #[.reinforce n? c]).activatedAbilities =
      #[ActivatedAbility.reinforceAbility n? c] := by
  simp [KeywordAbility.expandAll, KeywordAbility.expand, ExpandedKeyword.mergeAll,
    ExpandedKeyword.merge, ExpandedKeyword.empty]

/-- CR 113.2c / 702.77a: `KeywordAbility.expandAll` preserves multiple `Reinforce` instances in
order so each functions as a separate activated ability. -/
theorem expandAll_reinforce_pair (n₁? n₂? : Option Nat) (c₁ c₂ : CostSpec) :
    (KeywordAbility.expandAll #[.reinforce n₁? c₁, .reinforce n₂? c₂]).activatedAbilities =
      #[ActivatedAbility.reinforceAbility n₁? c₁, ActivatedAbility.reinforceAbility n₂? c₂] := by
  simp [KeywordAbility.expandAll, KeywordAbility.expand, ExpandedKeyword.mergeAll,
    ExpandedKeyword.merge, ExpandedKeyword.empty]

/-- CR 113.6 / 702.77a–b / 702.178b: Reinforce functions from hand in non-battlefield zones
(and is retained on battlefield Layer 6 queries), while `Max speed — Reinforce` does not grant
Reinforce in graveyard, exile, library, or stack zones. -/
theorem keywordFunctionsInZone_reinforce (zk : ZoneKind) (n? : Option Nat) (c : CostSpec) :
    keywordFunctionsInZone zk (.reinforce n? c) = (zk == .battlefield || zk == .hand) := by
  cases zk <;> rfl

/-- CR 113.6 / 702.77a / 702.178b: `activatedFunctionsInZone` matches `keywordFunctionsInZone`
for `ActivatedAbility.reinforceAbility` whenever `c` does not contain a conflicting graveyard
self-exile cost item. -/
theorem activatedFunctionsInZone_reinforceAbility (zk : ZoneKind) (n? : Option Nat) (c : CostSpec)
    (hgy : c.exileSourceFromGraveyard = false) :
    activatedFunctionsInZone zk (ActivatedAbility.reinforceAbility n? c) =
      (zk == .battlefield || zk == .hand) := by
  cases zk with
  | battlefield => rfl
  | hand =>
    cases n? <;> simp [activatedFunctionsInZone, ActivatedAbility.reinforceAbility,
      ActivatedAbility.isFromHand, show (ZoneKind.hand == ZoneKind.hand) = true from rfl]
  | graveyard =>
    have hgy' : (c.append (CostSpec.ofItem (.discard (.exact 1) .self))).exileSourceFromGraveyard = false := by
      simp only [CostSpec.exileSourceFromGraveyard, CostSpec.append, CostSpec.ofItem,
        Array.any_append] at hgy ⊢
      simp [hgy]
    cases n? <;> simp [activatedFunctionsInZone, ActivatedAbility.reinforceAbility,
      ActivatedAbility.isFromGraveyard, hgy'] <;> decide
  | exile =>
    cases n? <;> simp [activatedFunctionsInZone, ActivatedAbility.reinforceAbility,
      ActivatedAbility.isFromExile] <;> decide
  | command | stack | library | ante | outside =>
    cases n? <;> simp [activatedFunctionsInZone, ActivatedAbility.reinforceAbility] <;> decide

/-- CR 702.54a–b: No player damage has been dealt when the event log is empty. -/
theorem damageDealtToPlayersThisTurn_empty (turn : Nat) (isTarget : PlayerId → Bool) :
    GameEvent.damageDealtToPlayersThisTurn #[] turn isTarget = 0 := by
  simp [GameEvent.damageDealtToPlayersThisTurn, GameEvent.foldTurnRange]

/-- CR 702.54a–b / 120.3a: A single player-damage event on `turn` contributes `amt`
when `isTarget pid = true` and `0` otherwise. -/
theorem damageDealtToPlayersThisTurn_damagedPlayer (turn : Nat) (src : EventObject)
    (pid : PlayerId) (amt : Nat) (combat : Bool) (cause : EventCause)
    (isTarget : PlayerId → Bool) :
    GameEvent.damageDealtToPlayersThisTurn
      #[.rules turn (.damage (.dealt #[{ source := src, recipient := .player pid, amount := amt, combat := combat }])) cause]
      turn isTarget =
      if isTarget pid then amt else 0 := by
  unfold GameEvent.damageDealtToPlayersThisTurn GameEvent.foldTurnRange
  cases h : isTarget pid <;> simp [GameEvent.turn, GameEvent.change, h]

/-- CR 702.54a–b: A player-damage event on a different turn contributes `0`. -/
theorem damageDealtToPlayersThisTurn_wrong_turn {turn otherTurn : Nat} (hne : otherTurn ≠ turn)
    (src : EventObject) (pid : PlayerId) (amt : Nat) (combat : Bool) (cause : EventCause)
    (isTarget : PlayerId → Bool) :
    GameEvent.damageDealtToPlayersThisTurn
      #[.rules otherTurn (.damage (.dealt #[{ source := src, recipient := .player pid, amount := amt, combat := combat }])) cause]
      turn isTarget = 0 := by
  unfold GameEvent.damageDealtToPlayersThisTurn GameEvent.foldTurnRange
  have hbeq : (otherTurn == turn) = false := beq_false_of_ne hne
  simp [GameEvent.turn, hbeq]

/-- CR 702.54a–b / 120.3: Damage dealt to a permanent (creature or planeswalker), non-damage life
loss, and prevented damage each contribute `0` to `damageDealtToPlayersThisTurn`. -/
theorem damageDealtToPlayersThisTurn_non_player_zero (turn : Nat) (src obj : EventObject)
    (pid : PlayerId) (amt : Nat) (combat fromDmg : Bool) (cause : EventCause)
    (isTarget : PlayerId → Bool) :
    GameEvent.damageDealtToPlayersThisTurn
      #[.rules turn (.damage (.dealt #[{ source := src, recipient := .permanent obj, amount := amt, combat := combat }])) cause]
      turn isTarget = 0 ∧
    GameEvent.damageDealtToPlayersThisTurn
      #[.rules turn (.life (.lost pid amt fromDmg combat)) cause] turn isTarget = 0 ∧
    GameEvent.damageDealtToPlayersThisTurn
      #[.rules turn (.damage (.prevented src (.player pid) amt)) cause] turn isTarget = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold GameEvent.damageDealtToPlayersThisTurn GameEvent.foldTurnRange
    simp [GameEvent.turn, GameEvent.change]
  · unfold GameEvent.damageDealtToPlayersThisTurn GameEvent.foldTurnRange
    simp [GameEvent.turn, GameEvent.change]
  · unfold GameEvent.damageDealtToPlayersThisTurn GameEvent.foldTurnRange
    simp [GameEvent.turn, GameEvent.change]

end Game
end Mtg.Engine
