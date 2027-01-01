import Mtg.Engine.Game.Layers.Layer6

/-!
# CR 613.1f Layer 6 Clean-Board, Harness & Renown Non-Ability Proofs (`Mtg.Engine.Proofs.LayersLayer6Clean`)

Non-precompiled Tier-B proof suite moved out of precompiled `Mtg/Engine/Game/Layers/Layer6.lean`
so `Mtg.Engine.GameCore` stays free of heavy proof elaboration while preserving all clean-board
non-battlefield Layer-6 lemmas (`evalLayer6Aux_nonBattlefield_clean_faceDown`,
`evalLayer6Aux_nonBattlefield_clean_faceUp_keywords`), CR 701.64b harness independence lemmas
(`evalLayer6LkiSnapshot_harnessed_indep`, `evalLayer6Aux_clean_harnessed_indep`), and CR 702.112b
renown copiable-value and Layer-6 non-ability independence lemmas (`copiableValues_renowned_indep`,
`evalLayer6LkiSnapshot_renowned_indep`, `evalLayer6Aux_clean_renowned_indep`).
-/

namespace Mtg.Engine
namespace Game

private theorem scanLayer6Board_nonBattlefield_empty (g : Game) (ls : LayerSummary)
    (mode : Layer6Mode) (o : GameObject) (isStackAb : Bool)
    (hnonBf : o.isOnBattlefield = false) (heff : g.activeEffects = #[]) :
    let sc := scanLayer6Board g ls #[] #[] mode o isStackAb
    sc.hasBoardStaticGrant = false ∧ sc.hasBoardStripOrGrant = false ∧
    sc.hasBoardAnyL6 = false ∧ sc.hasBoardKwL6 = false := by
  unfold scanLayer6Board
  cases isStackAb with
  | true => simp
  | false =>
    simp [hnonBf, heff]

private theorem finalizeLayer6State_nonBattlefield_kw_statics (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) (hnonBf : o.isOnBattlefield = false) :
    (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw = st.kw ∧
    (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).staticsWithTs =
      st.staticsWithTs := by
  unfold finalizeLayer6State
  simp only [hnonBf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

private theorem evalLayer6SelfPending_nonBattlefield_empty (g : Game) (o : GameObject)
    (isFull isKwMode trackKw isStackAb isMaskedOrStripped : Bool)
    (hnonBf : o.isOnBattlefield = false) (hcnts : o.status.counters = #[]) :
    evalLayer6SelfPending g o isFull isKwMode trackKw isStackAb isMaskedOrStripped #[] = #[] := by
  unfold evalLayer6SelfPending
  simp [hnonBf, hcnts]

private theorem evalLayer6Prepare_nonBattlefield_clean_pending_empty (g : Game) (mode : Layer6Mode)
    (evalPeer? : Option (Bool → Layer6Mode → GameObject → Layer6State))
    (o : GameObject) (bc : CardDef)
    (hnonBf : o.isOnBattlefield = false) (hcnts : o.status.counters = #[])
    (hnoOwnStat : isFaceDownMasked o = true ∨ bc.staticAbilities = #[])
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    let prep := evalLayer6Prepare g mode evalPeer? o bc
    prep.pending = #[] ∧ prep.isMaskedOrStripped = isFaceDownMasked o := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hsc := scanLayer6Board_nonBattlefield_empty g g.layerSummary mode o (isStackAbilityObj o)
    hnonBf heff
  rcases hsc with ⟨h1, h2, h3, h4⟩
  rw [hls] at h1 h2 h3 h4
  unfold evalLayer6Prepare evalLayer6PrepareCore
  dsimp only
  simp only [hbf, hcmd, hnonBf, hls, h1, h2, h3, h4,
    Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rcases hnoOwnStat with hfd | hst
    · cases mode <;>
        simp [hfd, evalLayer6SelfPending_nonBattlefield_empty g o _ _ _ _ _ hnonBf hcnts]
    · cases mode <;>
        simp [hst, evalLayer6SelfPending_nonBattlefield_empty g o _ _ _ _ _ hnonBf hcnts]
  · trivial

/-- CR 708.2 / CR 708.4 / CR 702.168b / CR 613.1f: On a clean board (empty battlefield, command zone,
and active continuous effects), a non-battlefield non-LKI face-down masked object with no counters
has Layer-6 keywords equal to `#[ward {2}]` when it is a face-down Disguise spell on the stack
(`o.zone = .stack`, `o.status.faceDownWard = true`, `mode ≠ .statics`) and `#[]` otherwise, and
always has empty Layer-6 static abilities. -/
theorem evalLayer6Aux_nonBattlefield_clean_faceDown_kw (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hnonBf : o.isOnBattlefield = false)
    (hcnts : o.status.counters = #[])
    (hmask : isFaceDownMasked o = true)
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    (g.evalLayer6Aux needStaticsTs mode fuel o).kw =
      (if o.zone == .stack && o.status.faceDownWard && (mode != .statics) then
        #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))]
       else #[]) ∧
    (g.evalLayer6Aux needStaticsTs mode fuel o).staticsWithTs = #[] := by
  have hstep : ∀ evalPeer?,
      (evalLayer6Step g needStaticsTs mode evalPeer? o).kw =
        (if o.zone == .stack && o.status.faceDownWard && (mode != .statics) then
          #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))]
         else #[]) ∧
      (evalLayer6Step g needStaticsTs mode evalPeer? o).staticsWithTs = #[] := by
    intro evalPeer?
    unfold evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte]
    have hprep := evalLayer6Prepare_nonBattlefield_clean_pending_empty g mode evalPeer? o
      (if needStaticsTs then (g.baseCardWithTs o).1 else g.baseCard o)
      hnonBf hcnts (Or.inl hmask) hbf hcmd heff
    rcases hprep with ⟨hpending, hmasked⟩
    have htrack : (evalLayer6Prepare g mode evalPeer? o
        (if needStaticsTs then (g.baseCardWithTs o).1 else g.baseCard o)).trackKw =
        (mode != .statics) := by
      unfold evalLayer6Prepare evalLayer6PrepareCore
      simp [hbf, hcmd, hnonBf, heff, layerSummary, scanLayer6Board]
    have hbcEq : (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
        (if needStaticsTs then (g.baseCardWithTs o).1 else g.baseCard o) := by
      cases needStaticsTs <;> rfl
    rw [hbcEq]
    unfold runLayer6Entries
    rw [hpending]
    simp only [Array.isEmpty_empty, ↓reduceIte]
    rw [(finalizeLayer6State_nonBattlefield_kw_statics g mode _ o _ _ _ _ _ hnonBf).1,
      (finalizeLayer6State_nonBattlefield_kw_statics g mode _ o _ _ _ _ _ hnonBf).2,
      hmasked, hmask, htrack]
    simp [mkLayer6InitState, hmask]
  cases fuel with
  | zero => exact hstep none
  | succ fuel' => exact hstep _

/-- CR 708.2 / CR 708.4 / CR 613.1f: On a clean board (empty battlefield, command zone, and
active continuous effects), a non-battlefield non-LKI face-down masked object with no counters
and `faceDownWard = false` has empty Layer-6 keywords and empty Layer-6 static abilities. -/
theorem evalLayer6Aux_nonBattlefield_clean_faceDown (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hnonBf : o.isOnBattlefield = false)
    (hcnts : o.status.counters = #[])
    (hmask : isFaceDownMasked o = true)
    (hnoWard : o.status.faceDownWard = false)
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    (g.evalLayer6Aux needStaticsTs mode fuel o).kw = #[] ∧
    (g.evalLayer6Aux needStaticsTs mode fuel o).staticsWithTs = #[] := by
  have h := evalLayer6Aux_nonBattlefield_clean_faceDown_kw g needStaticsTs mode fuel o
    hlki hnonBf hcnts hmask hbf hcmd heff
  simpa [hnoWard] using h

/-- CR 613.1a,c,f: On a clean board (empty battlefield, command zone, and active continuous
effects), a non-battlefield non-LKI face-up object with no counters and no static abilities on
its evaluated base card evaluates in `.keywords` mode directly to its resolved base keywords
(with any Layer-3 text changes applied). -/
theorem evalLayer6Aux_nonBattlefield_clean_faceUp_keywords (g : Game) (fuel : Nat) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hnonBf : o.isOnBattlefield = false)
    (hcnts : o.status.counters = #[])
    (hmask : isFaceDownMasked o = false)
    (hbcStat : (g.baseCard o).staticAbilities = #[])
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    (g.evalLayer6Aux false .keywords fuel o).kw =
      resolveProtectionKeywords o
        (if (g.evalLayer3 o).isEmpty then (g.baseCard o).keywords
         else HasTextChange.applyTextChanges (g.evalLayer3 o) (g.baseCard o).keywords)
        (dropUnchosen := false) := by
  have hstep : ∀ evalPeer?,
      (evalLayer6Step g false .keywords evalPeer? o).kw =
        resolveProtectionKeywords o
          (if (g.evalLayer3 o).isEmpty then (g.baseCard o).keywords
           else HasTextChange.applyTextChanges (g.evalLayer3 o) (g.baseCard o).keywords)
          (dropUnchosen := false) := by
    intro evalPeer?
    unfold evalLayer6Step evalLayer6FromPrepared
    simp only [hlki, Bool.false_eq_true, ↓reduceIte]
    have hprep := evalLayer6Prepare_nonBattlefield_clean_pending_empty g .keywords evalPeer? o
      (g.baseCard o) hnonBf hcnts (Or.inr hbcStat) hbf hcmd heff
    rcases hprep with ⟨hpending, hmasked⟩
    have hoTcs : (evalLayer6Prepare g .keywords evalPeer? o (g.baseCard o)).oTcs = g.evalLayer3 o := rfl
    have htrack : (evalLayer6Prepare g .keywords evalPeer? o (g.baseCard o)).trackKw = true := by
      unfold evalLayer6Prepare evalLayer6PrepareCore
      have hne : (Layer6Mode.keywords != Layer6Mode.statics) = true := rfl
      simp [hne]
    unfold runLayer6Entries
    rw [hpending]
    simp only [Array.isEmpty_empty, ↓reduceIte]
    rw [(finalizeLayer6State_nonBattlefield_kw_statics g .keywords _ o _ _ _ _ _ hnonBf).1,
      hmasked, hmask, hoTcs, htrack]
    simp [mkLayer6InitState]
  cases fuel with
  | zero => exact hstep none
  | succ fuel' => exact hstep _

/-! ### Composable Harness Non-Ability Lemmas (CR 701.64b) -/

private theorem objectEntryTimestamp_harnessed_indep_l6 (g : Game) (o : GameObject) (b : Bool) :
    g.objectEntryTimestamp { o with status := { o.status with harnessed := b } } =
      g.objectEntryTimestamp o := by
  unfold objectEntryTimestamp
  cases o.isLkiSnapshot
  · cases g.findObject? o.id <;> rfl
  · trivial

/-- CR 701.64b: Toggling `o.status.harnessed` leaves `evalLayer6LkiSnapshot` unchanged. -/
theorem evalLayer6LkiSnapshot_harnessed_indep (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (o : GameObject) (b : Bool) :
    evalLayer6LkiSnapshot g needStaticsTs mode { o with status := { o.status with harnessed := b } } =
      evalLayer6LkiSnapshot g needStaticsTs mode o := by
  unfold evalLayer6LkiSnapshot
  rw [objectEntryTimestamp_harnessed_indep_l6]
  rfl

private theorem forIn_list_inv_l6 {α σ : Type} (xs : List α) (P : σ → Prop)
    (f : α → σ → Id (ForInStep σ))
    (hf : ∀ x ∈ xs, ∀ s, P s → ∃ s', f x s = pure (ForInStep.yield s') ∧ P s')
    (s0 : σ) (h0 : P s0) :
    P (ForIn.forIn (m := Id) xs s0 f) := by
  induction xs generalizing s0 with
  | nil => exact h0
  | cons a rest ih =>
    rw [List.forIn_cons]
    rcases hf a List.mem_cons_self s0 h0 with ⟨s1, hstep, hs1⟩
    simp only [hstep, Bind.bind, Pure.pure]
    exact ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) s1 hs1

private theorem forIn_array_inv_l6 {α σ : Type} (arr : Array α) (P : σ → Prop)
    (f : α → σ → Id (ForInStep σ))
    (hf : ∀ x ∈ arr, ∀ s, P s → ∃ s', f x s = pure (ForInStep.yield s') ∧ P s')
    (s0 : σ) (h0 : P s0) :
    P (ForIn.forIn (m := Id) arr s0 f) := by
  rw [← Array.forIn_toList]
  exact forIn_list_inv_l6 arr.toList P f (fun x hx => hf x (Array.mem_def.mpr hx)) s0 h0

private theorem forIn_empty_l6 {α σ : Type} (s0 : σ) (f : α → σ → Id (ForInStep σ)) :
    ForIn.forIn (m := Id) (#[] : Array α) s0 f = s0 := by
  rw [← Array.forIn_toList]; rfl

private theorem cantHaveForbiddenKeywords_clean_empty (g : Game)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility)) (o : GameObject)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    cantHaveForbiddenKeywords g peerStaticsOf? o = #[] := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  unfold cantHaveForbiddenKeywords
  simp [hls, hbf, hcmd]

private theorem scanLayer6Board_clean_empty (g : Game) (mode : Layer6Mode)
    (o : GameObject) (isStackAb : Bool)
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    let sc := scanLayer6Board g g.layerSummary #[] #[] mode o isStackAb
    sc.hasBoardBasicLandSet = false ∧ sc.hasBoardStaticGrant = false ∧
    sc.hasBoardStripOrGrant = false ∧ sc.hasBoardKwDepL6 = false ∧
    sc.hasBoardAnyL6 = false ∧ sc.hasBoardKwL6 = false := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  unfold scanLayer6Board
  rw [hls]
  cases isStackAb with
  | true => simp
  | false =>
    cases hbfOn : o.isOnBattlefield with
    | false => simp
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_false,
        Id.run, Bind.bind, Pure.pure, forIn_empty_l6]
      have hinv := forIn_array_inv_l6 g.players
        (fun (r : Bool × Bool × Bool × Array GameObject) =>
          r.1 = false ∧ r.2.1 = false ∧ r.2.2.1 = false)
        (fun pl (r : Bool × Bool × Bool × Array GameObject) => do
          let mut boardStripOrGrant := r.1
          let mut boardAnyL6 := r.2.1
          let mut boardKwL6 := r.2.2.1
          let mut gySrcs := r.2.2.2
          for oid in pl.graveyard do
            if let some gyObj := g.findObject? oid then
              if !gyObj.printed.staticAbilities.isEmpty then
                let mut added := false
                for ab in gyObj.printed.staticAbilities do
                  if staticDirectlyOrTransitivelyMatches isGraveyardActiveL6Static 3 ab then
                    if !added then
                      gySrcs := gySrcs.push gyObj
                      added := true
                    if !boardAnyL6 && staticAffectsAnyL6 ab then
                      boardAnyL6 := true
                    if !boardKwL6 && staticAffectsKeywordsL6 ab then
                      boardKwL6 := true
                    if !boardStripOrGrant && staticGrantsOrStripsStatic ab then
                      boardStripOrGrant := true
          pure (ForInStep.yield (boardStripOrGrant, boardAnyL6, boardKwL6, gySrcs)))
        (fun pl hpl s hs => by
          have hplGy : pl.graveyard = #[] := hgy pl hpl
          refine ⟨s, ?_, hs⟩
          simp [hplGy])
        (false, false, false, #[]) ⟨rfl, rfl, rfl⟩
      rcases hinv with ⟨hstrip, hany, hkw⟩
      exact ⟨trivial, trivial, hstrip, trivial, hany, hkw⟩

private def evalLayer6PrepareClean (g : Game) (mode : Layer6Mode)
    (evalPeer? : Option (Bool → Layer6Mode → GameObject → Layer6State))
    (o : GameObject) : Layer6Prepared :=
  let isFull : Bool := mode == .full
  let isKwMode : Bool := mode == .keywords
  let trackKw : Bool := mode != .statics
  let needL4 := isFull && o.isOnBattlefield
  let l4 : Layer4Result :=
    if !needL4 then { types := #[], subtypes := #[], supertypes := #[] }
    else g.evalLayer4Full o (some {})
  let oIsCreature := o.isOnBattlefield && l4.types.contains .creature
  let oIsLand := isFull && o.isOnBattlefield && l4.types.contains .land
  let intrinsicLandMana : Array ActivatedAbility :=
    if oIsLand then
      l4.subtypes.filterMap fun sub =>
        sub.basicLandManaColor?.map ActivatedAbility.intrinsicBasicLandMana
    else #[]
  let peerStaticsOf (x : GameObject) : Array StaticAbility :=
    match evalPeer? with
    | some evalPeer => (evalPeer false .statics x).staticsWithTs.map Prod.fst
    | none =>
      if isFaceDownMasked x then #[]
      else
        let xBc := g.baseCard x
        if xBc.staticAbilities.isEmpty then #[]
        else
          let xTcs := g.evalLayer3 x
          if xTcs.isEmpty then xBc.staticAbilities
          else xBc.staticAbilities.map (TextChange.applyStaticAbility xTcs)
  let isStackAb := isStackAbilityObj o
  let pending :=
    evalLayer6SelfPending g o isFull isKwMode trackKw isStackAb (isFaceDownMasked o) #[]
  { trackKw := trackKw
    oTcs := #[]
    oIsCreature := oIsCreature
    l4Subtypes := l4.subtypes
    isMaskedOrStripped := isFaceDownMasked o
    intrinsicLandMana := intrinsicLandMana
    mappedOwnStatics := #[]
    peerStaticsOf := peerStaticsOf
    pending := pending }

private theorem evalLayer6Prepare_clean (g : Game) (mode : Layer6Mode)
    (evalPeer? : Option (Bool → Layer6Mode → GameObject → Layer6State))
    (o : GameObject) (bc : CardDef)
    (hbcStat : bc.staticAbilities = #[])
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    evalLayer6Prepare g mode evalPeer? o bc = evalLayer6PrepareClean g mode evalPeer? o := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hsc := scanLayer6Board_clean_empty g mode o (isStackAbilityObj o) hgy heff
  rcases hsc with ⟨hbasic, hgrant, hstrip, hkwdep, hany, hkw⟩
  rw [hls] at hbasic hgrant hstrip hkwdep hany hkw
  have hoTcs : g.evalLayer3 o = #[] := by unfold evalLayer3; rw [hls]; simp
  unfold evalLayer6Prepare evalLayer6PrepareCore evalLayer6PrepareClean
  dsimp only
  rw [hbf, hcmd]
  simp only [hbcStat, Array.isEmpty_empty, Bool.not_true, Bool.or_true, ↓reduceIte,
    hls, hbasic, hgrant, hstrip, hkwdep, hany, hkw, hoTcs,
    Bool.false_and, Bool.false_or, Bool.or_false, Bool.and_false,
    Bool.false_eq_true, Array.foldl_empty]
  cases mode <;> cases hbfOn : o.isOnBattlefield <;>
    (simp only [Bool.false_and, Bool.and_false, Bool.not_false,
      Bool.true_and, Bool.false_eq_true, ite_self, ↓reduceIte]; rfl)

/-- CR 701.64b / CR 613.1f: On a clean board (`battlefield = #[]`, empty command zone,
empty graveyards, empty `activeEffects`) with `o.printed.staticAbilities = #[]` and unchanged
Layer 4 evaluation, toggling `o.status.harnessed` produces the exact same Layer 6 state across
all modes (`.full`, `.keywords`, `.statics`)—for both phased-in battlefield permanents (with
arbitrary printed abilities, counters, keyword counters, Blitz/Dash flags, or suspected status)
and non-battlefield objects. Harnessed confers zero intrinsic abilities. -/
theorem evalLayer6Aux_clean_harnessed_indep (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject) (b : Bool)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[])
    (hl4 : g.evalLayer4Full { o with status := { o.status with harnessed := b } } (some g.layerSummary) =
      g.evalLayer4Full o (some g.layerSummary)) :
    g.evalLayer6Aux needStaticsTs mode fuel { o with status := { o.status with harnessed := b } } =
      g.evalLayer6Aux needStaticsTs mode fuel o := by
  let o' : GameObject := { o with status := { o.status with harnessed := b } }
  have hstep : ∀ evalPeer?,
      evalLayer6Step g needStaticsTs mode evalPeer? o' =
        evalLayer6Step g needStaticsTs mode evalPeer? o := by
    intro evalPeer?
    unfold evalLayer6Step
    change (if o.isLkiSnapshot then _ else _) = (if o.isLkiSnapshot then _ else _)
    cases hlki : o.isLkiSnapshot with
    | true =>
      simp only [↓reduceIte]
      exact evalLayer6LkiSnapshot_harnessed_indep g needStaticsTs mode o b
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hls : g.layerSummary = {} := by simp [layerSummary, heff]
      have hcvEq : g.copiableValues o' = g.copiableValues o := copiableValues_harnessed_indep g o b
      have hbcEq : g.baseCard o' = g.baseCard o := by
        unfold baseCard; rw [hcvEq]
      have hbcTsEq : g.baseCardWithTs o' = g.baseCardWithTs o := by
        unfold baseCardWithTs; rw [copiableValuesWithTs_harnessed_indep g o b]
      have hbcStat : (g.baseCard o).staticAbilities = #[] := by
        unfold baseCard copiableValues unmaskedCopiableValues
        simp only [hlki, hls, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
        split
        · cases o.status.faceDownForest <;> cases o.status.faceDownCyberman <;> simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
        · split
          · simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
          · simp only [hnotRoom, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hostat]
      have hbcStat1 : (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1.staticAbilities = #[] := by
        cases needStaticsTs with
        | false => exact hbcStat
        | true =>
          unfold baseCardWithTs copiableValuesWithTs unmaskedCopiableValuesWithTs
          simp only [hlki, hls, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
          split
          · cases o.status.faceDownForest <;> cases o.status.faceDownCyberman <;> simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
          · split
            · simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
            · simp only [hnotRoom, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hostat]
      have hprep : evalLayer6Prepare g mode evalPeer? o'
          (if needStaticsTs then g.baseCardWithTs o' else (g.baseCard o', (0, 0))).1 =
        evalLayer6Prepare g mode evalPeer? o
          (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 := by
        rw [hbcEq, hbcTsEq]
        rw [evalLayer6Prepare_clean g mode evalPeer? o' _ hbcStat1 hbf hcmd hgy heff,
            evalLayer6Prepare_clean g mode evalPeer? o _ hbcStat1 hbf hcmd hgy heff]
        unfold evalLayer6PrepareClean
        have hl4' : g.evalLayer4Full o' (some {}) = g.evalLayer4Full o (some {}) := by
          simpa only [hls] using hl4
        dsimp only
        rw [hl4']
        rfl
      unfold evalLayer6FromPrepared
      rw [hprep, hbcEq, hbcTsEq]
      have hfin : ∀ bc oTcs intrinsicLandMana peerStaticsOf? st,
          finalizeLayer6State g mode
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).trackKw
            o' bc oTcs intrinsicLandMana peerStaticsOf? st =
          finalizeLayer6State g mode
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).trackKw
            o bc oTcs intrinsicLandMana peerStaticsOf? st := by
        intro bc oTcs intrinsicLandMana peerStaticsOf? st
        unfold finalizeLayer6State
        have hforb' := cantHaveForbiddenKeywords_clean_empty g peerStaticsOf? o' hbf hcmd heff
        have hforb := cantHaveForbiddenKeywords_clean_empty g peerStaticsOf? o hbf hcmd heff
        simp only [hforb', hforb, Array.isEmpty_empty, ↓reduceIte]
        rfl
      have happ : layer6EntryApplies g o' = layer6EntryApplies g o := by
        funext oIsCr l4Subs cur e
        unfold layer6EntryApplies
        have hctrlEq : ∀ p, g.controlledBy o' p = g.controlledBy o p := fun p => by
          unfold controlledBy controllerOf effectiveController? effectiveControllerWithApplied
          rw [hls]; simp [hasAttachedGainControlAura, anyBattlefield_eq_battlefield_any, hbf, initialControllerOf, o']
        cases e.scope <;> (simp only [hctrlEq]; try rfl)
      have hres : resolveL6Ts g o' = resolveL6Ts g o := by
        funext objTs baseTs src
        induction src with
        | grantedOnTarget inner ih => simp only [resolveL6Ts, ih]
        | _ => rfl
      have hts : g.objectEntryTimestamp o' = g.objectEntryTimestamp o :=
        objectEntryTimestamp_harnessed_indep_l6 g o b
      have hfinApplied :
          finalizeLayer6State g mode
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).trackKw
            o'
            (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).oTcs
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).intrinsicLandMana
            (some (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).peerStaticsOf) =
          finalizeLayer6State g mode
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).trackKw
            o
            (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).oTcs
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).intrinsicLandMana
            (some (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).peerStaticsOf) :=
        funext (hfin _ _ _ _)
      have hroomTs : ∀ ts idx, roomStaticTsAt g o' ts idx = roomStaticTsAt g o ts idx := fun ts idx => by
        simp only [roomStaticTsAt, doorUnlockTimestamp, hcvEq, hts, o']
      simp only [hfinApplied, happ, hres, hts, hcvEq, hroomTs]
      rfl
  cases fuel with
  | zero => exact hstep none
  | succ fuel' => exact hstep _

/-! ### Composable Renown Copiable-Value & Layer-6 Non-Ability Lemmas (CR 702.112b) -/

private theorem objectEntryTimestamp_renowned_indep_l6 (g : Game) (o : GameObject) (b : Bool) :
    g.objectEntryTimestamp { o with status := { o.status with renowned := b } } =
      g.objectEntryTimestamp o := by
  unfold objectEntryTimestamp
  cases o.isLkiSnapshot
  · cases g.findObject? o.id <;> rfl
  · trivial

/-- CR 702.112b / CR 613.2a / CR 707.2: Toggling `o.status.renowned` leaves Layer 1a
unmasked copiable values and timestamp unchanged. -/
theorem unmaskedCopiableValuesWithTs_renowned_indep (g : Game) (o : GameObject) (b : Bool) :
    g.unmaskedCopiableValuesWithTs { o with status := { o.status with renowned := b } } =
      g.unmaskedCopiableValuesWithTs o := by
  unfold unmaskedCopiableValuesWithTs
  rw [objectEntryTimestamp_renowned_indep_l6]
  rfl

/-- CR 702.112b / CR 613.2a / CR 707.2: Toggling `o.status.renowned` leaves Layer 1a
unmasked copiable values unchanged. -/
theorem unmaskedCopiableValues_renowned_indep (g : Game) (o : GameObject) (b : Bool) :
    g.unmaskedCopiableValues { o with status := { o.status with renowned := b } } =
      g.unmaskedCopiableValues o := rfl

/-- CR 702.112b / CR 613.2a–c / CR 707.2: Toggling `o.status.renowned` leaves Layer 1
copiable values (including Layer 1b face-down masking) and timestamp unchanged. -/
theorem copiableValuesWithTs_renowned_indep (g : Game) (o : GameObject) (b : Bool) :
    g.copiableValuesWithTs { o with status := { o.status with renowned := b } } =
      g.copiableValuesWithTs o := by
  unfold copiableValuesWithTs
  rw [objectEntryTimestamp_renowned_indep_l6, unmaskedCopiableValuesWithTs_renowned_indep]
  rfl

/-- CR 702.112b / CR 613.2a–c / CR 707.2: Toggling `o.status.renowned` leaves Layer 1
copiable values unchanged. -/
theorem copiableValues_renowned_indep (g : Game) (o : GameObject) (b : Bool) :
    g.copiableValues { o with status := { o.status with renowned := b } } =
      g.copiableValues o := rfl

/-- CR 702.112b / CR 613.2a / CR 707.2: Toggling `o.status.renowned` leaves
`activeLayer1CopyChain` and `isCopyObject` unchanged. -/
theorem activeLayer1CopyChain_renowned_indep (g : Game) (o : GameObject) (b : Bool)
    (ignoreDurationFor : Array EffectId := #[]) :
    g.activeLayer1CopyChain { o with status := { o.status with renowned := b } } ignoreDurationFor =
      g.activeLayer1CopyChain o ignoreDurationFor := rfl

theorem isCopyObject_renowned_indep (g : Game) (o : GameObject) (b : Bool) :
    g.isCopyObject { o with status := { o.status with renowned := b } } =
      g.isCopyObject o := rfl

/-- CR 702.112b: Toggling `o.status.renowned` leaves `evalLayer6LkiSnapshot` unchanged. -/
theorem evalLayer6LkiSnapshot_renowned_indep (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (o : GameObject) (b : Bool) :
    evalLayer6LkiSnapshot g needStaticsTs mode { o with status := { o.status with renowned := b } } =
      evalLayer6LkiSnapshot g needStaticsTs mode o := by
  unfold evalLayer6LkiSnapshot
  rw [objectEntryTimestamp_renowned_indep_l6]
  rfl

/-- CR 702.112b / CR 613.1f: On a clean board (`battlefield = #[]`, empty command zone,
empty graveyards, empty `activeEffects`) with `o.printed.staticAbilities = #[]` and unchanged
Layer 4 evaluation, toggling `o.status.renowned` produces the exact same Layer 6 state across
all modes (`.full`, `.keywords`, `.statics`)—for both phased-in battlefield permanents and
non-battlefield objects. Renowned confers zero intrinsic abilities. -/
theorem evalLayer6Aux_clean_renowned_indep (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject) (b : Bool)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[])
    (hl4 : g.evalLayer4Full { o with status := { o.status with renowned := b } } (some g.layerSummary) =
      g.evalLayer4Full o (some g.layerSummary)) :
    g.evalLayer6Aux needStaticsTs mode fuel { o with status := { o.status with renowned := b } } =
      g.evalLayer6Aux needStaticsTs mode fuel o := by
  let o' : GameObject := { o with status := { o.status with renowned := b } }
  have hstep : ∀ evalPeer?,
      evalLayer6Step g needStaticsTs mode evalPeer? o' =
        evalLayer6Step g needStaticsTs mode evalPeer? o := by
    intro evalPeer?
    unfold evalLayer6Step
    change (if o.isLkiSnapshot then _ else _) = (if o.isLkiSnapshot then _ else _)
    cases hlki : o.isLkiSnapshot with
    | true =>
      simp only [↓reduceIte]
      exact evalLayer6LkiSnapshot_renowned_indep g needStaticsTs mode o b
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hls : g.layerSummary = {} := by simp [layerSummary, heff]
      have hcvEq : g.copiableValues o' = g.copiableValues o := copiableValues_renowned_indep g o b
      have hbcEq : g.baseCard o' = g.baseCard o := by
        unfold baseCard; rw [hcvEq]
      have hbcTsEq : g.baseCardWithTs o' = g.baseCardWithTs o := by
        unfold baseCardWithTs; rw [copiableValuesWithTs_renowned_indep g o b]
      have hbcStat : (g.baseCard o).staticAbilities = #[] := by
        unfold baseCard copiableValues unmaskedCopiableValues
        simp only [hlki, hls, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
        split
        · cases o.status.faceDownForest <;> cases o.status.faceDownCyberman <;> simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
        · split
          · simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
          · simp only [hnotRoom, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hostat]
      have hbcStat1 : (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1.staticAbilities = #[] := by
        cases needStaticsTs with
        | false => exact hbcStat
        | true =>
          unfold baseCardWithTs copiableValuesWithTs unmaskedCopiableValuesWithTs
          simp only [hlki, hls, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
          split
          · cases o.status.faceDownForest <;> cases o.status.faceDownCyberman <;> simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
          · split
            · simp [CardDef.isRoomCard, CardDef.isSplitCard, CardDef.splitFace]
            · simp only [hnotRoom, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hostat]
      have hprep : evalLayer6Prepare g mode evalPeer? o'
          (if needStaticsTs then g.baseCardWithTs o' else (g.baseCard o', (0, 0))).1 =
        evalLayer6Prepare g mode evalPeer? o
          (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 := by
        rw [hbcEq, hbcTsEq]
        rw [evalLayer6Prepare_clean g mode evalPeer? o' _ hbcStat1 hbf hcmd hgy heff,
            evalLayer6Prepare_clean g mode evalPeer? o _ hbcStat1 hbf hcmd hgy heff]
        unfold evalLayer6PrepareClean
        have hl4' : g.evalLayer4Full o' (some {}) = g.evalLayer4Full o (some {}) := by
          simpa only [hls] using hl4
        dsimp only
        rw [hl4']
        rfl
      unfold evalLayer6FromPrepared
      rw [hprep, hbcEq, hbcTsEq]
      have hfin : ∀ bc oTcs intrinsicLandMana peerStaticsOf? st,
          finalizeLayer6State g mode
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).trackKw
            o' bc oTcs intrinsicLandMana peerStaticsOf? st =
          finalizeLayer6State g mode
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).trackKw
            o bc oTcs intrinsicLandMana peerStaticsOf? st := by
        intro bc oTcs intrinsicLandMana peerStaticsOf? st
        unfold finalizeLayer6State
        have hforb' := cantHaveForbiddenKeywords_clean_empty g peerStaticsOf? o' hbf hcmd heff
        have hforb := cantHaveForbiddenKeywords_clean_empty g peerStaticsOf? o hbf hcmd heff
        simp only [hforb', hforb, Array.isEmpty_empty, ↓reduceIte]
        rfl
      have happ : layer6EntryApplies g o' = layer6EntryApplies g o := by
        funext oIsCr l4Subs cur e
        unfold layer6EntryApplies
        have hctrlEq : ∀ p, g.controlledBy o' p = g.controlledBy o p := fun p => by
          unfold controlledBy controllerOf effectiveController? effectiveControllerWithApplied
          rw [hls]; simp [hasAttachedGainControlAura, anyBattlefield_eq_battlefield_any, hbf, initialControllerOf, o']
        cases e.scope <;> (simp only [hctrlEq]; try rfl)
      have hres : resolveL6Ts g o' = resolveL6Ts g o := by
        funext objTs baseTs src
        induction src with
        | grantedOnTarget inner ih => simp only [resolveL6Ts, ih]
        | _ => rfl
      have hts : g.objectEntryTimestamp o' = g.objectEntryTimestamp o :=
        objectEntryTimestamp_renowned_indep_l6 g o b
      have hfinApplied :
          finalizeLayer6State g mode
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).trackKw
            o'
            (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).oTcs
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).intrinsicLandMana
            (some (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).peerStaticsOf) =
          finalizeLayer6State g mode
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).trackKw
            o
            (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).oTcs
            (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).intrinsicLandMana
            (some (evalLayer6Prepare g mode evalPeer? o
              (if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1).peerStaticsOf) :=
        funext (hfin _ _ _ _)
      have hroomTs : ∀ ts idx, roomStaticTsAt g o' ts idx = roomStaticTsAt g o ts idx := fun ts idx => by
        simp only [roomStaticTsAt, doorUnlockTimestamp, hcvEq, hts, o']
      simp only [hfinApplied, happ, hres, hts, hcvEq, hroomTs]
      rfl
  cases fuel with
  | zero => exact hstep none
  | succ fuel' => exact hstep _

end Game
end Mtg.Engine
