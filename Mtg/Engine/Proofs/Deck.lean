import Mtg.Engine.Deck
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.CardAstFold

/-!
# Deck Contract Proofs (`Mtg.Engine.Proofs.Deck`)

Non-precompiled Tier-B kernel-checked post-condition theorem suite for
`Mtg.Engine.Deck` (`countNames`, `validateDeck`, `isLegalDeck`,
`colorSetSubset`, `cardFullColorIdentity`, `validateCommanderDeck`,
and `isLegalCommanderDeck`).
-/

namespace Mtg.Engine

private def lookupNameCount (acc : List (String × Nat)) (name : String) : Nat :=
  match acc with
  | [] => 0
  | (k, n) :: rest => if k = name then n else lookupNameCount rest name

private theorem incName_map_fst_mem (acc : List (String × Nat)) (name x : String) :
    x ∈ (incName acc name).map Prod.fst ↔ x ∈ acc.map Prod.fst ∨ x = name := by
  induction acc with
  | nil => simp [incName]
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    unfold incName
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.mem_cons]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | rfl)
        · exact h
        · exact Or.inl rfl
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, ih]
      exact or_assoc.symm

private theorem incName_nodup (acc : List (String × Nat)) (name : String)
    (h : (acc.map Prod.fst).Nodup) : ((incName acc name).map Prod.fst).Nodup := by
  induction acc with
  | nil => simp [incName]
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    rw [List.map_cons, List.nodup_cons] at h
    unfold incName
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      exact h
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      rw [incName_map_fst_mem]
      rintro (hm | rfl)
      · exact h.1 hm
      · exact heq rfl

private theorem incName_sum (acc : List (String × Nat)) (name : String) :
    ((incName acc name).map Prod.snd).sum = (acc.map Prod.snd).sum + 1 := by
  induction acc with
  | nil => simp [incName]
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    unfold incName
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      omega

private theorem incName_pos (acc : List (String × Nat)) (name : String)
    (hpos : ∀ p ∈ acc, 0 < p.2) : ∀ p ∈ incName acc name, 0 < p.2 := by
  induction acc with
  | nil =>
    intro p hp
    simp only [incName, List.mem_singleton] at hp
    subst hp
    omega
  | cons q rest ih =>
    rcases q with ⟨k, n⟩
    intro p hp
    unfold incName at hp
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hrest
      · omega
      · exact hpos p (List.mem_cons_of_mem _ hrest)
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hrest
      · exact hpos (k, n) List.mem_cons_self
      · exact ih (fun r hr => hpos r (List.mem_cons_of_mem _ hr)) p hrest

private theorem lookupNameCount_eq_zero_of_not_mem {acc : List (String × Nat)} {x : String}
    (h : x ∉ acc.map Prod.fst) : lookupNameCount acc x = 0 := by
  induction acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold lookupNameCount
    have hne : k ≠ x := Ne.symm h.1
    simp only [hne, ↓reduceIte]
    exact ih h.2

private theorem incName_lookupNameCount (acc : List (String × Nat)) (name x : String)
    (hnodup : (acc.map Prod.fst).Nodup) :
    lookupNameCount (incName acc name) x =
      if x = name then lookupNameCount acc x + 1 else lookupNameCount acc x := by
  induction acc with
  | nil =>
    unfold incName lookupNameCount
    by_cases hx : x = name
    · subst hx
      simp
    · have hne : name ≠ x := Ne.symm hx
      simp [hx, hne, lookupNameCount]
  | cons p rest ih =>
    rcases p with ⟨k, n⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    unfold incName
    by_cases heq : k = name
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, lookupNameCount]
      by_cases hx : x = k
      · subst hx
        simp
      · have hne : k ≠ x := Ne.symm hx
        simp [hx, hne]
    · have hbeq : (k == name) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, lookupNameCount]
      by_cases hkx : k = x
      · subst hkx
        have hne : k ≠ name := heq
        simp [hne]
      · simp only [hkx, ↓reduceIte]
        exact ih hnodup.2

private theorem mem_iff_lookupNameCount {acc : List (String × Nat)}
    (hnodup : (acc.map Prod.fst).Nodup) (hpos : ∀ p ∈ acc, 0 < p.2)
    (name : String) (n : Nat) :
    (name, n) ∈ acc ↔ n = lookupNameCount acc name ∧ 0 < n := by
  induction acc with
  | nil =>
    simp [lookupNameCount]
  | cons p rest ih =>
    rcases p with ⟨k, m⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hpos_rest : ∀ q ∈ rest, 0 < q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hpos_head : 0 < m := hpos (k, m) List.mem_cons_self
    unfold lookupNameCount
    by_cases hkn : k = name
    · subst hkn
      simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro (rfl | hrest)
        · exact ⟨rfl, hpos_head⟩
        · exact False.elim (hnodup.1 (List.mem_map.mpr ⟨(k, n), hrest, rfl⟩))
      · rintro ⟨rfl, _⟩
        exact Or.inl rfl
    · simp only [hkn, ↓reduceIte, List.mem_cons, Prod.mk.injEq]
      have hne : name ≠ k := Ne.symm hkn
      simp only [hne, false_and, false_or]
      exact ih hnodup.2 hpos_rest

private theorem foldl_incName_props (cs : List CardDef) (acc : List (String × Nat))
    (hnodup : (acc.map Prod.fst).Nodup) (hpos : ∀ p ∈ acc, 0 < p.2) :
    let res := cs.foldl (fun a c => incName a c.name) acc
    (res.map Prod.fst).Nodup ∧
    (∀ p ∈ res, 0 < p.2) ∧
    (res.map Prod.snd).sum = (acc.map Prod.snd).sum + cs.length ∧
    ∀ name, lookupNameCount res name =
      lookupNameCount acc name + cs.countP (fun c => c.name == name) := by
  induction cs generalizing acc with
  | nil =>
    refine ⟨hnodup, hpos, by simp, fun _ => by simp⟩
  | cons c rest ih =>
    simp only [List.foldl_cons, List.length_cons, List.countP_cons]
    have hnodup1 := incName_nodup acc c.name hnodup
    have hpos1 := incName_pos acc c.name hpos
    have ⟨hn', hp', hsum', hcnt'⟩ := ih (incName acc c.name) hnodup1 hpos1
    refine ⟨hn', hp', ?_, ?_⟩
    · rw [hsum', incName_sum]
      omega
    · intro name
      rw [hcnt' name, incName_lookupNameCount acc c.name name hnodup]
      by_cases heq : c.name = name
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hbeq : (c.name == name) = false := beq_false_of_ne heq
        have hne : name ≠ c.name := Ne.symm heq
        simp only [hbeq, hne, ↓reduceIte, Bool.false_eq_true]
        omega

theorem countNames_nodup (cards : Array CardDef) :
    ((countNames cards).map Prod.fst).Nodup := by
  unfold countNames
  rw [← Array.foldl_toList]
  exact (foldl_incName_props cards.toList [] List.nodup_nil (by simp)).1

theorem countNames_sum (cards : Array CardDef) :
    ((countNames cards).map Prod.snd).sum = cards.size := by
  unfold countNames
  rw [← Array.foldl_toList]
  have h := (foldl_incName_props cards.toList [] List.nodup_nil (by simp)).2.2.1
  simpa using h

private theorem countNames_mem_iff (cards : Array CardDef) (name : String) (n : Nat) :
    (name, n) ∈ countNames cards ↔
      n = cards.toList.countP (fun c => c.name == name) ∧ 0 < n := by
  unfold countNames
  rw [← Array.foldl_toList]
  have h := foldl_incName_props cards.toList [] List.nodup_nil (by simp)
  rw [mem_iff_lookupNameCount h.1 h.2.1 name n, h.2.2.2 name]
  simp [lookupNameCount]

private theorem checkConstructedCounts_ok_iff (cards : Array CardDef)
    (counts : List (String × Nat)) :
    checkConstructedCounts cards counts = .ok () ↔
      ∀ name n, (name, n) ∈ counts →
        match
          (match cards.find? (fun c => c.name == name) with
           | some c => cardDeckCopyLimit? c
           | none => some 4) with
        | some maxAllowed => n ≤ maxAllowed
        | none => True := by
  induction counts with
  | nil =>
    simp [checkConstructedCounts]
  | cons p rest ih =>
    rcases p with ⟨name, n⟩
    unfold checkConstructedCounts
    dsimp only
    cases hfind : cards.find? (fun c => c.name == name) with
    | none =>
      by_cases hgt : n > 4
      · simp only [hgt, ↓reduceIte]
        constructor
        · intro herr; cases herr
        · intro hall
          have hle := hall name n List.mem_cons_self
          simp only [hfind] at hle
          omega
      · simp only [hgt, ↓reduceIte]
        rw [ih]
        constructor
        · intro h name' n' hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            simp only [hfind]
            omega
          · exact h name' n' htail
        · intro h name' n' htail
          exact h name' n' (List.mem_cons_of_mem _ htail)
    | some c =>
      dsimp only
      cases hlim : cardDeckCopyLimit? c with
      | none =>
        dsimp only
        rw [ih]
        constructor
        · intro h name' n' hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            simp only [hfind, hlim]
          · exact h name' n' htail
        · intro h name' n' htail
          exact h name' n' (List.mem_cons_of_mem _ htail)
      | some maxAllowed =>
        dsimp only
        by_cases hgt : n > maxAllowed
        · simp only [hgt, ↓reduceIte]
          constructor
          · intro herr; cases herr
          · intro hall
            have hle := hall name n List.mem_cons_self
            simp only [hfind, hlim] at hle
            omega
        · simp only [hgt, ↓reduceIte]
          rw [ih]
          constructor
          · intro h name' n' hmem
            rcases List.mem_cons.mp hmem with hhead | htail
            · cases hhead
              simp only [hfind, hlim]
              omega
            · exact h name' n' htail
          · intro h name' n' htail
            exact h name' n' (List.mem_cons_of_mem _ htail)

private theorem countP_pos_iff_exists_find? (cards : Array CardDef) (name : String) :
    0 < cards.toList.countP (fun c => c.name == name) ↔
      ∃ c, cards.find? (fun card => card.name == name) = some c := by
  constructor
  · intro hpos
    have hex : ∃ c ∈ cards.toList, (c.name == name) = true := List.countP_pos_iff.mp hpos
    rcases hex with ⟨c0, hc0, hname0⟩
    cases hfind : cards.find? (fun card => card.name == name) with
    | some c => exact ⟨c, rfl⟩
    | none =>
      have hnone := Array.find?_eq_none.mp hfind c0 (Array.mem_def.mpr hc0)
      simp [hname0] at hnone
  · rintro ⟨c, hfind⟩
    have hc : c ∈ cards := Array.mem_of_find?_eq_some hfind
    have hname : (c.name == name) = true :=
      Array.find?_some (p := fun (card : CardDef) => card.name == name) hfind
    exact List.countP_pos_iff.mpr ⟨c, Array.mem_def.mp hc, hname⟩

theorem validateDeck_ok_iff (fmt : Format) (cards : Array CardDef) :
    validateDeck fmt cards = .ok () ↔ DeckValid fmt cards := by
  unfold validateDeck DeckValid
  by_cases hsz : cards.size < fmt.minDeckSize
  · simp only [hsz, ↓reduceIte]
    constructor
    · intro h
      cases h
    · intro h
      omega
  · have hge : fmt.minDeckSize ≤ cards.size := Nat.le_of_not_lt hsz
    simp only [hsz, ↓reduceIte]
    cases fmt with
    | limited =>
      have hne : (Format.limited == Format.constructed) = false := rfl
      simp [hne, pure, Except.pure, hge]
    | constructed =>
      have heq : (Format.constructed == Format.constructed) = true := rfl
      simp only [heq, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      have hiff := checkConstructedCounts_ok_iff cards (countNames cards)
      cases hc : checkConstructedCounts cards (countNames cards) with
      | error e =>
        simp only [hc] at hiff ⊢
        constructor
        · intro h
          cases h
        · rintro ⟨_, hvalid⟩
          have hok : Except.error e = Except.ok () := hiff.mpr (by
            intro name n hmem
            have ⟨hcnt, hpos⟩ := (countNames_mem_iff cards name n).mp hmem
            have ⟨c, hfind⟩ := (countP_pos_iff_exists_find? cards name).mp (hcnt ▸ hpos)
            cases hlim : cardDeckCopyLimit? c with
            | none => simp only [hfind, hlim]
            | some maxAllowed =>
              simp only [hfind, hlim]
              rw [hcnt]
              exact hvalid trivial name c maxAllowed hfind hlim)
          cases hok
      | ok u =>
        cases u
        simp only [hc] at hiff ⊢
        have h := hiff.mp trivial
        constructor
        · intro _
          refine ⟨hge, fun _ name c maxAllowed hfind hlim => ?_⟩
          have hpos : 0 < cards.toList.countP (fun card => card.name == name) :=
            (countP_pos_iff_exists_find? cards name).mpr ⟨c, hfind⟩
          have hmem : (name, cards.toList.countP (fun card => card.name == name)) ∈ countNames cards :=
            (countNames_mem_iff cards name _).mpr ⟨rfl, hpos⟩
          have hcheck := h name _ hmem
          simp only [hfind, hlim] at hcheck
          exact hcheck
        · intro _
          trivial

theorem isLegalDeck_eq_true_iff (fmt : Format) (cards : Array CardDef) :
    isLegalDeck fmt cards = true ↔ DeckValid fmt cards := by
  rw [← validateDeck_ok_iff]
  unfold isLegalDeck
  cases validateDeck fmt cards with
  | ok u =>
    cases u
    simp
  | error _ =>
    simp

/-! ### `colorSetSubset` & `cardFullColorIdentity` -/

theorem colorSetSubset_iff (sub sup : ColorSet) :
    colorSetSubset sub sup = true ↔ ∀ c : Color, sub.contains c = true → sup.contains c = true := by
  unfold colorSetSubset
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h c hc
    have := h c (Color.all_complete c)
    rcases this with hfalse | htrue
    · rw [hc] at hfalse; cases hfalse
    · exact htrue
  · intro h c _
    cases hsub : sub.contains c
    · exact Or.inl rfl
    · exact Or.inr (h c hsub)

theorem colorSetSubset_refl (s : ColorSet) : colorSetSubset s s = true :=
  (colorSetSubset_iff s s).mpr (fun _ hc => hc)

theorem colorSetSubset_trans {a b c : ColorSet}
    (hab : colorSetSubset a b = true) (hbc : colorSetSubset b c = true) :
    colorSetSubset a c = true :=
  (colorSetSubset_iff a c).mpr (fun col ha =>
    (colorSetSubset_iff b c).mp hbc col ((colorSetSubset_iff a b).mp hab col ha))

theorem colorSetSubset_union_left (a b : ColorSet) :
    colorSetSubset a (a.union b) = true :=
  (colorSetSubset_iff a (a.union b)).mpr (fun col ha => by
    rw [ColorSet.union_contains, ha]; rfl)

theorem colorSetSubset_union_right (a b : ColorSet) :
    colorSetSubset b (a.union b) = true :=
  (colorSetSubset_iff b (a.union b)).mpr (fun col hb => by
    rw [ColorSet.union_contains, hb]; simp)

theorem cardFullColorIdentity_otherFace_none (c : CardDef) (h : c.otherFace = none) :
    cardFullColorIdentity c = faceFullColorIdentity c := by
  unfold cardFullColorIdentity
  rw [h]

theorem cardFullColorIdentity_otherFace_some (c back : CardDef) (h : c.otherFace = some back) :
    cardFullColorIdentity c = (faceFullColorIdentity c).union (faceFullColorIdentity back) := by
  unfold cardFullColorIdentity
  rw [h]

private theorem instructionManaColors_preserves_subset :
    instructionManaColors.Preserves (fun a b => colorSetSubset a b = true) :=
  { expr := ExprFold.default_preserves_preorder _ colorSetSubset_refl (fun _ _ _ => colorSetSubset_trans)
    onKeyword := fun kw a => colorSetSubset_union_left a (keywordColors kw)
    onRecipientExpr := fun _ a => colorSetSubset_refl a
    onInstruction := fun instr a => by
      dsimp only [instructionManaColors]
      match instr with
      | .player (.addMana _ mp) => exact colorSetSubset_union_left a _
      | .player (.parley _ _ _ false) => exact colorSetSubset_union_left a _
      | .player (.parley _ _ _ true) => exact colorSetSubset_refl a
      | .unlessPays _ cs _ => exact colorSetSubset_union_left a _
      | .optional _ (some opt) _ _ maxTimes =>
        match maxTimes with
        | 1 => exact colorSetSubset_union_left a _
        | 0 | _ + 2 => exact colorSetSubset_refl a
      | .optional _ none _ _ _ => exact colorSetSubset_refl a
      | .moveZone .. | .create .. | .permanent .. | .damage .. | .life ..
      | .turn .. | .stack .. | .installEffect .. | .queueReflexiveTrigger ..
      | .noop | .seq .. | .bind .. | .ifCond .. | .chooseModes .. | .forEach ..
      | .repeatWhile .. | .councilsDilemma .. | .willOfTheCouncilChoice .. =>
        exact colorSetSubset_refl a
      | .player (.drawCards ..) | .player (.scry ..) | .player (.surveil ..) | .player (.fateseal ..)
      | .player (.timeTravel ..) | .player (.learn ..)
      | .player (.inspectLibrary ..) | .player (.searchLibrary ..) | .player (.reveal ..)
      | .player (.shuffle ..) | .player (.proliferate ..) | .player (.temptWithRing ..)
      | .player (.explore ..) | .player (.amass ..) | .player (.connive ..)
      | .player (.empowerPlaneswalker ..) | .player (.discover ..)
      | .player (.setStatus ..) | .player (.choose ..)
      | .player (.noteUnusedCreatureType ..) | .player (.opponentGuessesTopCardKind ..)
      | .player (.giveCounters ..) | .player (.removeCounters ..) | .player (.doubleCounters ..) | .player (.secretNumberBid ..)
      | .player .resolveRadiation | .player (.secretNumberMatch ..) | .player (.drawThenDiscardCompareMv ..)
      | .player (.collectEvidence ..) | .player (.secretChooseSubtype ..)
      | .player (.willOfTheCouncilExile ..)
      | .player .eachPlayerChoosesCreatureType
      | .player .joinForcesPayMana
      | .player (.eachExileUntilNonlandAndCast ..)
      | .player (.flipCoin ..) | .player (.flipCoinForEach ..) | .player (.rollDie ..)
      | .player (.emptyManaPool ..) | .player (.clash ..) | .player (.modifySpeed ..)
      | .player (.schemeAction ..) | .player (.putOnePerCardTypeFromHand ..)
      | .player (.separatePermanentsAndSacrificePile ..) | .player (.anyOpponentMayTakeDamage ..)
      | .player (.revealTopOpponentMayMillForDamage ..)
      | .player (.anyOpponentMaySacrifice ..) | .player (.killingWave ..)
      | .player (.airbend ..) | .player (.chooseSubsetTotalPowerThenSacrificeRest ..)
      | .player (.choosePartyThenSacrificeRest ..)
      | .player (.eachPlayerChoosesThenExile ..) | .player (.chooseLinkedObject ..)
      | .player (.blight ..) | .player (.bolster ..) | .player (.chooseObjects ..)
      | .player (.manifestDread ..) | .player (.opponentPicksOneOfTwoTargets ..)
      | .player (.eachMayDiscardOrSacrifice ..)
      | .player (.eachExilesCardOrPermanent ..)
      | .player (.chooseOnePerPlayerThenSacrificeUnshared ..)
      | .player (.chooseOnePerSubtype ..)
      | .player (.discardHandThenDrawDelta ..)
      | .player (.mutualTopCardRevealLifeLoss ..)
      | .player (.chooseUpToThenSacrificeRest ..)
      | .player (.eachDiscardOrSacrifice ..)
      | .player (.eachOpponentChoosesDistinctToBattlefield ..)
      | .player (.eachMayExileHandAndDraw ..)
      | .player (.revealHandOrTopAndPut ..)
      | .player .selectiveObliteration
      | .player (.eachMayDiscardHandAndDraw ..)
      | .player (.limDulsVault ..) | .player .planeswalk
      | .player .rollPlanarDie | .player (.planeswalkRevealPlanes ..)
      | .player (.mergeTopTwoIntoMdfcToHand ..) | .player (.chooseRandomDigits ..)
      | .player (.crossOutDigitAndCheckWin ..) | .player .passTheBall
      | .player (.temptingOfferSearch ..) | .player (.eachPlayerMayDrawThenGainLife ..)
      | .player (.exileAndCloakPile ..)
      | .player (.eachMayShuffleHandGraveyardDraw ..)
      | .player (.eachDiscardThenDrawIfNot ..)
      | .player .secretChooseOpponent
      | .player (.eachPlayerMayPutCounters ..)
      | .player (.secretCouncilVoteOtherPlayer ..)
      | .player (.secretBinaryChoiceDamage ..)
      | .player .secretCouncilVotePlayer
      | .player (.secretCouncilVotePermanentCounters ..)
      | .player (.eachOpponentExilesGreatestPower ..)
      | .player (.eachPlayerReturnsFromGraveyard ..)
      | .player (.eachOpponentChoosesPermanent ..)
      | .player .mayCastWithSuspendCostFromHand
      | .player .seventhDoctorGuess
      | .player .toymakersTrapGuess
      | .player (.exileHandWithMvSuspend ..)
      | .player .eachPlayerMayDrawNoAttackNextTurn
      | .player (.secretVoteCount ..)
      | .player .chaosEnsues
      | .player (.chooseNamedAnchor ..)
      | .player (.eachPlayerCopiesLeftCreature ..)
      | .player .humanTimeLordMetaCrisis
      | .player (.revealHandChooseAndGraveyardExile ..)
      | .player (.twoFaceDownPilesTurnOneUp ..)
      | .player (.eachRevealCountPutRest ..) =>
        exact colorSetSubset_refl a }

private theorem foldl_colorSetSubset {α : Type} (xs : Array α) (init : ColorSet)
    (step : ColorSet → α → ColorSet)
    (hstep : ∀ acc x, colorSetSubset acc (step acc x) = true) :
    colorSetSubset init (xs.foldl step init) = true := by
  rw [← Array.foldl_toList]
  have hlist : ∀ (l : List α) (a : ColorSet),
      colorSetSubset a (l.foldl step a) = true := by
    intro l
    induction l with
    | nil => intro a; exact colorSetSubset_refl a
    | cons x rest ih =>
      intro a
      simp only [List.foldl_cons]
      exact colorSetSubset_trans (hstep a x) (ih (step a x))
  exact hlist xs.toList init

theorem faceColorIdentity_subset_faceFullColorIdentity (c : CardDef) :
    colorSetSubset c.faceColorIdentity (faceFullColorIdentity c) = true := by
  unfold faceFullColorIdentity
  dsimp only
  let s0 := c.faceColorIdentity
  let s1 := c.keywords.foldl (fun acc kw => acc.union (keywordColors kw)) s0
  let s2 := c.additionalCosts.foldl (fun acc ac => acc.union (costSpecColors ac.cost)) s1
  let s4 := c.activatedAbilities.foldl (fun acc ab =>
    let a1 := acc.union (costSpecColors ab.cost)
    instructionManaColors.foldEffect a1 ab.effect) s2
  let s5 := c.triggeredAbilities.foldl (fun acc ab => instructionManaColors.foldEffect acc ab.effect) s4
  let s6 := c.staticAbilities.foldl (fun acc ab => instructionManaColors.foldStaticAbility acc ab) s5
  let s7 := match c.spellEffect with
    | some eff => instructionManaColors.foldEffect s6 eff
    | none => s6
  let s8 := match c.adventure with
    | some adv =>
      let a0 := s7.union adv.manaCost.colors
      match adv.spellEffect with
      | some eff => instructionManaColors.foldEffect a0 eff
      | none => a0
    | none => s7
  have h1 : colorSetSubset s0 s1 = true :=
    foldl_colorSetSubset c.keywords s0 (fun acc kw => acc.union (keywordColors kw))
      (fun a kw => colorSetSubset_union_left a (keywordColors kw))
  have h2 : colorSetSubset s0 s2 = true :=
    colorSetSubset_trans h1
      (foldl_colorSetSubset c.additionalCosts s1 (fun acc ac => acc.union (costSpecColors ac.cost))
        (fun a ac => colorSetSubset_union_left a (costSpecColors ac.cost)))
  have h3 : colorSetSubset s0 s4 = true :=
    colorSetSubset_trans h2
      (foldl_colorSetSubset c.activatedAbilities s2
        (fun acc ab => instructionManaColors.foldEffect (acc.union (costSpecColors ab.cost)) ab.effect)
        (fun a ab =>
          colorSetSubset_trans (colorSetSubset_union_left a (costSpecColors ab.cost))
            (AstFold.foldEffect_rel instructionManaColors_preserves_subset _ ab.effect)))
  have h4 : colorSetSubset s0 s5 = true :=
    colorSetSubset_trans h3
      (foldl_colorSetSubset c.triggeredAbilities s4
        (fun acc ab => instructionManaColors.foldEffect acc ab.effect)
        (fun a ab => AstFold.foldEffect_rel instructionManaColors_preserves_subset a ab.effect))
  have h5 : colorSetSubset s0 s6 = true :=
    colorSetSubset_trans h4
      (foldl_colorSetSubset c.staticAbilities s5
        (fun acc ab => instructionManaColors.foldStaticAbility acc ab)
        (fun a ab => AstFold.foldStaticAbility_rel instructionManaColors_preserves_subset a ab))
  have h6 : colorSetSubset s6 s7 = true := by
    change colorSetSubset s6 (match c.spellEffect with
      | some eff => instructionManaColors.foldEffect s6 eff
      | none => s6) = true
    cases c.spellEffect with
    | none => exact colorSetSubset_refl s6
    | some eff => exact AstFold.foldEffect_rel instructionManaColors_preserves_subset s6 eff
  have h6' : colorSetSubset s0 s7 = true := colorSetSubset_trans h5 h6
  have h7 : colorSetSubset s7 s8 = true := by
    change colorSetSubset s7 (match c.adventure with
      | some adv =>
        let a0 := s7.union adv.manaCost.colors
        match adv.spellEffect with
        | some eff => instructionManaColors.foldEffect a0 eff
        | none => a0
      | none => s7) = true
    cases c.adventure with
    | none => exact colorSetSubset_refl s7
    | some adv =>
      dsimp only
      have ha := colorSetSubset_union_left s7 adv.manaCost.colors
      cases adv.spellEffect with
      | none => exact ha
      | some eff =>
        exact colorSetSubset_trans ha (AstFold.foldEffect_rel instructionManaColors_preserves_subset _ eff)
  have h7' : colorSetSubset s0 s8 = true := colorSetSubset_trans h6' h7
  have h8 : colorSetSubset s8 (match c.prepareFace with
      | some pf =>
        let a0 := s8.union pf.manaCost.colors
        match pf.spellEffect with
        | some eff => instructionManaColors.foldEffect a0 eff
        | none => a0
      | none => s8) = true := by
    cases c.prepareFace with
    | none => exact colorSetSubset_refl s8
    | some pf =>
      dsimp only
      have ha := colorSetSubset_union_left s8 pf.manaCost.colors
      cases pf.spellEffect with
      | none => exact ha
      | some eff =>
        exact colorSetSubset_trans ha (AstFold.foldEffect_rel instructionManaColors_preserves_subset _ eff)
  let s9 := match c.prepareFace with
    | some pf =>
      let a0 := s8.union pf.manaCost.colors
      match pf.spellEffect with
      | some eff => instructionManaColors.foldEffect a0 eff
      | none => a0
    | none => s8
  have h8' : colorSetSubset s0 s9 = true := colorSetSubset_trans h7' h8
  have h9 : colorSetSubset s9 (match c.splitFace with
      | some sf =>
        let a0 := s9.union sf.manaCost.colors
        match sf.spellEffect with
        | some eff => instructionManaColors.foldEffect a0 eff
        | none => a0
      | none => s9) = true := by
    cases c.splitFace with
    | none => exact colorSetSubset_refl s9
    | some sf =>
      dsimp only
      have ha := colorSetSubset_union_left s9 sf.manaCost.colors
      cases sf.spellEffect with
      | none => exact ha
      | some eff =>
        exact colorSetSubset_trans ha (AstFold.foldEffect_rel instructionManaColors_preserves_subset _ eff)
  let s10 := match c.splitFace with
    | some sf =>
      let a0 := s9.union sf.manaCost.colors
      match sf.spellEffect with
      | some eff => instructionManaColors.foldEffect a0 eff
      | none => a0
    | none => s9
  have h9' : colorSetSubset s0 s10 = true := colorSetSubset_trans h8' h9
  have h10 : colorSetSubset s10 (match c.omenFace with
      | some of =>
        let a0 := s10.union of.manaCost.colors
        match of.spellEffect with
        | some eff => instructionManaColors.foldEffect a0 eff
        | none => a0
      | none => s10) = true := by
    cases c.omenFace with
    | none => exact colorSetSubset_refl s10
    | some of =>
      dsimp only
      have ha := colorSetSubset_union_left s10 of.manaCost.colors
      cases of.spellEffect with
      | none => exact ha
      | some eff =>
        exact colorSetSubset_trans ha (AstFold.foldEffect_rel instructionManaColors_preserves_subset _ eff)
  exact colorSetSubset_trans h9' h10

theorem faceColorIdentity_subset_cardFullColorIdentity (c : CardDef) :
    colorSetSubset c.faceColorIdentity (cardFullColorIdentity c) = true := by
  cases h : c.otherFace with
  | none =>
    rw [cardFullColorIdentity_otherFace_none c h]
    exact faceColorIdentity_subset_faceFullColorIdentity c
  | some back =>
    rw [cardFullColorIdentity_otherFace_some c back h]
    exact colorSetSubset_trans (faceColorIdentity_subset_faceFullColorIdentity c)
      (colorSetSubset_union_left _ _)

theorem otherFace_faceColorIdentity_subset_cardFullColorIdentity (c back : CardDef)
    (h : c.otherFace = some back) :
    colorSetSubset back.faceColorIdentity (cardFullColorIdentity c) = true := by
  rw [cardFullColorIdentity_otherFace_some c back h]
  exact colorSetSubset_trans (faceColorIdentity_subset_faceFullColorIdentity back)
    (colorSetSubset_union_right _ _)

/-! ### Commander Deck Validation (`validateCommanderDeck`, `isLegalCommanderDeck`) -/

private theorem checkEligibleCommanders_ok_iff (cmds : List CardDef) :
    checkEligibleCommanders cmds = .ok () ↔
      ∀ cmd ∈ cmds, isEligibleCommander cmd = true := by
  induction cmds with
  | nil => simp [checkEligibleCommanders]
  | cons cmd rest ih =>
    unfold checkEligibleCommanders
    cases hel : isEligibleCommander cmd with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro hall
        have := hall cmd List.mem_cons_self
        rw [hel] at this; cases this
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact hel
        · exact h x htail
      · intro h x htail
        exact h x (List.mem_cons_of_mem _ htail)

private theorem checkCommanderCounts_ok_iff (allCards : Array CardDef)
    (counts : List (String × Nat)) :
    checkCommanderCounts allCards counts = .ok () ↔
      ∀ name n, (name, n) ∈ counts →
        match
          (match allCards.find? (fun c => c.name == name) with
           | some c => commanderDeckCopyLimit? c
           | none => some 1) with
        | some maxAllowed => n ≤ maxAllowed
        | none => True := by
  induction counts with
  | nil => simp [checkCommanderCounts]
  | cons p rest ih =>
    rcases p with ⟨name, n⟩
    unfold checkCommanderCounts
    dsimp only
    cases hfind : allCards.find? (fun c => c.name == name) with
    | none =>
      by_cases hgt : n > 1
      · simp only [hgt, ↓reduceIte]
        constructor
        · intro herr; cases herr
        · intro hall
          have hle := hall name n List.mem_cons_self
          simp only [hfind] at hle
          omega
      · simp only [hgt, ↓reduceIte]
        rw [ih]
        constructor
        · intro h name' n' hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            simp only [hfind]
            omega
          · exact h name' n' htail
        · intro h name' n' htail
          exact h name' n' (List.mem_cons_of_mem _ htail)
    | some c =>
      dsimp only
      cases hlim : commanderDeckCopyLimit? c with
      | none =>
        dsimp only
        rw [ih]
        constructor
        · intro h name' n' hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            simp only [hfind, hlim]
          · exact h name' n' htail
        · intro h name' n' htail
          exact h name' n' (List.mem_cons_of_mem _ htail)
      | some maxAllowed =>
        dsimp only
        by_cases hgt : n > maxAllowed
        · simp only [hgt, ↓reduceIte]
          constructor
          · intro herr; cases herr
          · intro hall
            have hle := hall name n List.mem_cons_self
            simp only [hfind, hlim] at hle
            omega
        · simp only [hgt, ↓reduceIte]
          rw [ih]
          constructor
          · intro h name' n' hmem
            rcases List.mem_cons.mp hmem with hhead | htail
            · cases hhead
              simp only [hfind, hlim]
              omega
            · exact h name' n' htail
          · intro h name' n' htail
            exact h name' n' (List.mem_cons_of_mem _ htail)

private theorem checkCommanderCounts_countNames_ok_iff (allCards : Array CardDef) :
    checkCommanderCounts allCards (countNames allCards) = .ok () ↔
      ∀ (name : String) (c : CardDef) (maxAllowed : Nat),
        allCards.find? (fun card => card.name == name) = some c →
        commanderDeckCopyLimit? c = some maxAllowed →
        allCards.toList.countP (fun card => card.name == name) ≤ maxAllowed := by
  rw [checkCommanderCounts_ok_iff]
  constructor
  · intro h name c maxAllowed hfind hlim
    have hpos : 0 < allCards.toList.countP (fun card => card.name == name) :=
      (countP_pos_iff_exists_find? allCards name).mpr ⟨c, hfind⟩
    have hmem : (name, allCards.toList.countP (fun card => card.name == name)) ∈ countNames allCards :=
      (countNames_mem_iff allCards name _).mpr ⟨rfl, hpos⟩
    have hcheck := h name _ hmem
    simp only [hfind, hlim] at hcheck
    exact hcheck
  · intro h name n hmem
    have ⟨hcnt, hpos⟩ := (countNames_mem_iff allCards name n).mp hmem
    have ⟨c, hfind⟩ := (countP_pos_iff_exists_find? allCards name).mp (hcnt ▸ hpos)
    cases hlim : commanderDeckCopyLimit? c with
    | none => simp only [hfind, hlim]
    | some maxAllowed =>
      simp only [hfind, hlim]
      rw [hcnt]
      exact h name c maxAllowed hfind hlim

private theorem collectExtraColorCandidates_ok_iff (cmdCI : ColorSet)
    (anyBasicLandsAllowed : Bool) (rbs : Array RulebreakerSpec) (extraColorSpecs : Array ObjectPred)
    (cs : List CardDef) (acc out : Array CardDef) :
    collectExtraColorCandidates cmdCI anyBasicLandsAllowed rbs extraColorSpecs cs acc = .ok out ↔
      (∀ card ∈ cs.filter (fun card => !cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card),
        extraColorSpecs.any (cardMatchesDeckPred card) = true) ∧
      out.toList = acc.toList ++ cs.filter (fun card => !cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card) := by
  induction cs generalizing acc with
  | nil =>
    unfold collectExtraColorCandidates
    simp only [Except.ok.injEq, List.filter_nil, List.not_mem_nil, false_implies, implies_true,
      List.append_nil, true_and]
    constructor
    · intro h; subst h; rfl
    · intro h; exact Array.ext' h.symm
  | cons card rest ih =>
    unfold collectExtraColorCandidates
    cases hdir : cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card with
    | true =>
      simp only [↓reduceIte, List.filter_cons, hdir, Bool.not_true, Bool.false_eq_true]
      exact ih acc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hdir, Bool.not_false]
      cases hex : extraColorSpecs.any (cardMatchesDeckPred card) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro herr; cases herr
        · rintro ⟨hall, _⟩
          have := hall card List.mem_cons_self
          rw [hex] at this; cases this
      | true =>
        simp only [↓reduceIte]
        rw [ih (acc.push card)]
        simp only [Array.toList_push, List.append_assoc, List.singleton_append]
        constructor
        · rintro ⟨hrest, hout⟩
          refine ⟨fun c hc => ?_, hout⟩
          rcases List.mem_cons.mp hc with rfl | htail
          · exact hex
          · exact hrest c htail
        · rintro ⟨hall, hout⟩
          exact ⟨fun c hc => hall c (List.mem_cons_of_mem _ hc), hout⟩

private theorem collectExtraColorCandidates_exists_ok (cmdCI : ColorSet)
    (anyBasicLandsAllowed : Bool) (rbs : Array RulebreakerSpec) (extraColorSpecs : Array ObjectPred)
    (cs : List CardDef) (acc : Array CardDef)
    (hvalid : ∀ card ∈ cs.filter (fun card => !cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card),
      extraColorSpecs.any (cardMatchesDeckPred card) = true) :
    ∃ out, collectExtraColorCandidates cmdCI anyBasicLandsAllowed rbs extraColorSpecs cs acc = .ok out ∧
      out.toList = acc.toList ++ cs.filter (fun card => !cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card) := by
  refine ⟨(acc.toList ++ cs.filter (fun card => !cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card)).toArray, ?_, by simp⟩
  exact (collectExtraColorCandidates_ok_iff cmdCI anyBasicLandsAllowed rbs extraColorSpecs cs acc _).mpr ⟨hvalid, by simp⟩

private theorem checkExpandedColorIdentity_ok_iff (expanded : ColorSet) (cs : List CardDef) :
    checkExpandedColorIdentity expanded cs = .ok () ↔
      ∀ card ∈ cs, colorSetSubset (cardFullColorIdentity card) expanded = true := by
  induction cs with
  | nil => simp [checkExpandedColorIdentity]
  | cons card rest ih =>
    unfold checkExpandedColorIdentity
    cases hsub : colorSetSubset (cardFullColorIdentity card) expanded with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      constructor
      · intro herr; cases herr
      · intro hall
        have := hall card List.mem_cons_self
        rw [hsub] at this; cases this
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h c hc
        rcases List.mem_cons.mp hc with rfl | htail
        · exact hsub
        · exact h c htail
      · intro h c htail
        exact h c (List.mem_cons_of_mem _ htail)

private theorem validateExtraColorTail_ok_iff (cmdCI : ColorSet)
    (hasChooseColor : Bool)
    (anyBasicLandsAllowed : Bool) (rbs : Array RulebreakerSpec)
    (extraColorSpecs : Array ObjectPred) (cards : Array CardDef) (extraColor? : Option Color) :
    (Except.bind (collectExtraColorCandidates cmdCI anyBasicLandsAllowed rbs extraColorSpecs cards.toList #[]) fun extraCandidates =>
       if h : 0 < extraCandidates.size then
         match extraColor? with
         | some ec =>
           Except.bind (checkExpandedColorIdentity (cmdCI.insert ec) extraCandidates.toList) fun _ => Except.ok ()
         | none =>
           if (Color.all.filter fun col =>
                (hasChooseColor || !cmdCI.contains col) &&
                  extraCandidates.all fun card =>
                    colorSetSubset (cardFullColorIdentity card) (cmdCI.insert col)).isEmpty = true then
             Except.bind (Except.error (CommanderDeckError.invalidColorIdentity extraCandidates[0].name)) fun (_ : Unit) => Except.ok ()
           else Except.ok ()
       else Except.ok ()) = .ok () ↔
    let extraCands := cards.toList.filter fun card =>
      !cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card
    (∀ card ∈ extraCands, extraColorSpecs.any (cardMatchesDeckPred card) = true) ∧
    (extraCands ≠ [] →
      match extraColor? with
      | some ec =>
        ∀ card ∈ extraCands, colorSetSubset (cardFullColorIdentity card) (cmdCI.insert ec) = true
      | none =>
        ∃ col : Color, (hasChooseColor = true ∨ cmdCI.contains col = false) ∧
          ∀ card ∈ extraCands, colorSetSubset (cardFullColorIdentity card) (cmdCI.insert col) = true) := by
  dsimp only
  let extraCandsList := cards.toList.filter fun card =>
    !cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card
  cases hcoll : collectExtraColorCandidates cmdCI anyBasicLandsAllowed rbs extraColorSpecs cards.toList #[] with
  | error e =>
    simp only [Except.bind]
    constructor
    · intro h; cases h
    · rintro ⟨hvalid, _⟩
      have ⟨out, hok, _⟩ := collectExtraColorCandidates_exists_ok cmdCI anyBasicLandsAllowed rbs
        extraColorSpecs cards.toList #[] hvalid
      rw [hcoll] at hok; cases hok
  | ok extraCandidates =>
    have ⟨hcollValid, hcollList⟩ :=
      (collectExtraColorCandidates_ok_iff cmdCI anyBasicLandsAllowed rbs extraColorSpecs
        cards.toList #[] extraCandidates).mp hcoll
    simp only [List.nil_append] at hcollList
    simp only [Except.bind]
    by_cases hpos : 0 < extraCandidates.size
    · have hneList : extraCandsList ≠ [] := by
        intro hnil
        have hsz0 : extraCandidates.toList.length = 0 := by
          rw [hcollList]; exact congrArg List.length hnil
        simp only [Array.length_toList] at hsz0
        omega
      simp only [hpos, ↓reduceDIte]
      cases extraColor? with
      | some ec =>
        simp only
        cases hce : checkExpandedColorIdentity (cmdCI.insert ec) extraCandidates.toList with
        | error e =>
          simp only
          constructor
          · intro h; cases h
          · rintro ⟨_, hexp⟩
            have hok := (checkExpandedColorIdentity_ok_iff (cmdCI.insert ec) extraCandidates.toList).mpr
              (by rw [hcollList]; exact hexp hneList)
            rw [hce] at hok; cases hok
        | ok u =>
          cases u
          have hexp := (checkExpandedColorIdentity_ok_iff (cmdCI.insert ec) extraCandidates.toList).mp hce
          rw [hcollList] at hexp
          simp only
          constructor
          · intro _; exact ⟨hcollValid, fun _ => hexp⟩
          · intro _; trivial
      | none =>
        simp only
        generalize hvcEq : (Color.all.filter fun col =>
          (hasChooseColor || !cmdCI.contains col) &&
            extraCandidates.all fun card =>
              colorSetSubset (cardFullColorIdentity card) (cmdCI.insert col)) = validColors
        have hvc_iff : validColors.isEmpty = false ↔
            ∃ col : Color, (hasChooseColor = true ∨ cmdCI.contains col = false) ∧
              ∀ card ∈ extraCandsList,
                colorSetSubset (cardFullColorIdentity card) (cmdCI.insert col) = true := by
          have hne_iff : validColors.isEmpty = false ↔ ∃ col, col ∈ validColors := by
            cases validColors with
            | nil => simp
            | cons x xs => simp
          rw [hne_iff, ← hvcEq]
          constructor
          · rintro ⟨col, hcol⟩
            simp only [List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              Array.all_eq_true_iff_forall_mem] at hcol
            refine ⟨col, hcol.2.1, fun card hcard => ?_⟩
            have hmemArr : card ∈ extraCandidates := Array.mem_def.mpr (by rw [hcollList]; exact hcard)
            exact hcol.2.2 card hmemArr
          · rintro ⟨col, hnot, hall⟩
            refine ⟨col, ?_⟩
            simp only [List.mem_filter, Color.all_complete, true_and,
              Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Array.all_eq_true_iff_forall_mem]
            refine ⟨hnot, fun card hcard => hall card (by dsimp only [extraCandsList]; rw [← hcollList]; exact Array.mem_def.mp hcard)⟩
        cases hvc : validColors.isEmpty with
        | true =>
          simp only [↓reduceIte]
          constructor
          · intro h; cases h
          · rintro ⟨_, hexp⟩
            have hfalse := hvc_iff.mpr (hexp hneList)
            rw [hvc] at hfalse; cases hfalse
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hexists := hvc_iff.mp hvc
          constructor
          · intro _; exact ⟨hcollValid, fun _ => hexists⟩
          · intro _; trivial
    · have hnilList : extraCandsList = [] := by
        have hsz0 : extraCandidates.size = 0 := by omega
        have hlen0 : (cards.toList.filter fun card =>
            !cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card).length = 0 := by
          rw [← hcollList, Array.length_toList]; exact hsz0
        exact List.eq_nil_of_length_eq_zero hlen0
      simp only [hpos, ↓reduceDIte]
      constructor
      · intro _; exact ⟨hcollValid, fun hne => False.elim (hne hnilList)⟩
      · intro _; trivial

private theorem validateAfterCounts_none_ok_iff (allCards cards : Array CardDef)
    (cmdCI : ColorSet) (hasChooseColor : Bool) (anyBasicLandsAllowed : Bool)
    (rbs : Array RulebreakerSpec) (extraColorSpecs : Array ObjectPred) :
    (Except.bind (checkCommanderCounts allCards (countNames allCards)) fun _ =>
       Except.bind (collectExtraColorCandidates cmdCI anyBasicLandsAllowed rbs extraColorSpecs cards.toList #[]) fun extraCandidates =>
         if h : 0 < extraCandidates.size then
           if (Color.all.filter fun col =>
                (hasChooseColor || !cmdCI.contains col) &&
                  extraCandidates.all fun card =>
                    colorSetSubset (cardFullColorIdentity card) (cmdCI.insert col)).isEmpty = true then
             Except.bind (Except.error (CommanderDeckError.invalidColorIdentity extraCandidates[0].name)) fun (_ : Unit) => Except.ok ()
           else Except.ok ()
         else Except.ok ()) = .ok () ↔
    (∀ (name : String) (c : CardDef) (maxAllowed : Nat),
      allCards.find? (fun card => card.name == name) = some c →
      commanderDeckCopyLimit? c = some maxAllowed →
      allCards.toList.countP (fun card => card.name == name) ≤ maxAllowed) ∧
    (let extraCands := cards.toList.filter fun card =>
      !cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card
     (∀ card ∈ extraCands, extraColorSpecs.any (cardMatchesDeckPred card) = true) ∧
     (extraCands ≠ [] →
       ∃ col : Color, (hasChooseColor = true ∨ cmdCI.contains col = false) ∧
         ∀ card ∈ extraCands, colorSetSubset (cardFullColorIdentity card) (cmdCI.insert col) = true)) := by
  dsimp only
  cases hcnt : checkCommanderCounts allCards (countNames allCards) with
  | error e =>
    simp only [Except.bind]
    constructor
    · intro h; cases h
    · rintro ⟨hcntP, _⟩
      have hok := (checkCommanderCounts_countNames_ok_iff allCards).mpr hcntP
      rw [hcnt] at hok; cases hok
  | ok u =>
    cases u
    have hcntProp := (checkCommanderCounts_countNames_ok_iff allCards).mp hcnt
    change (Except.bind (collectExtraColorCandidates cmdCI anyBasicLandsAllowed rbs extraColorSpecs cards.toList #[]) fun extraCandidates => _) = .ok () ↔ _
    have htail := validateExtraColorTail_ok_iff cmdCI hasChooseColor anyBasicLandsAllowed rbs extraColorSpecs cards none
    dsimp only at htail
    rw [htail]
    exact ⟨fun h => ⟨hcntProp, h⟩, fun ⟨_, h⟩ => h⟩

private theorem validateAfterCounts_some_ok_iff (allCards cards : Array CardDef)
    (cmdCI : ColorSet) (hasChooseColor : Bool) (anyBasicLandsAllowed : Bool)
    (rbs : Array RulebreakerSpec) (extraColorSpecs : Array ObjectPred) (ec : Color) :
    (Except.bind (checkCommanderCounts allCards (countNames allCards)) fun _ =>
       if (!extraColorSpecs.isEmpty && !hasChooseColor && cmdCI.contains ec) = true then
         Except.bind (Except.error (CommanderDeckError.invalidExtraColorChoice ec)) fun (_ : Unit) =>
           Except.bind (collectExtraColorCandidates cmdCI anyBasicLandsAllowed rbs extraColorSpecs cards.toList #[]) fun extraCandidates =>
             if _ : 0 < extraCandidates.size then
               Except.bind (checkExpandedColorIdentity (cmdCI.insert ec) extraCandidates.toList) fun _ => Except.ok ()
             else Except.ok ()
       else
         Except.bind (collectExtraColorCandidates cmdCI anyBasicLandsAllowed rbs extraColorSpecs cards.toList #[]) fun extraCandidates =>
           if _ : 0 < extraCandidates.size then
             Except.bind (checkExpandedColorIdentity (cmdCI.insert ec) extraCandidates.toList) fun _ => Except.ok ()
           else Except.ok ()) = .ok () ↔
    (∀ (name : String) (c : CardDef) (maxAllowed : Nat),
      allCards.find? (fun card => card.name == name) = some c →
      commanderDeckCopyLimit? c = some maxAllowed →
      allCards.toList.countP (fun card => card.name == name) ≤ maxAllowed) ∧
    ((!extraColorSpecs.isEmpty) = true → hasChooseColor = false → cmdCI.contains ec = false) ∧
    (let extraCands := cards.toList.filter fun card =>
      !cardDirectlyAllowedInCommanderCI cmdCI anyBasicLandsAllowed rbs card
     (∀ card ∈ extraCands, extraColorSpecs.any (cardMatchesDeckPred card) = true) ∧
     (extraCands ≠ [] →
       ∀ card ∈ extraCands, colorSetSubset (cardFullColorIdentity card) (cmdCI.insert ec) = true)) := by
  dsimp only
  cases hcnt : checkCommanderCounts allCards (countNames allCards) with
  | error e =>
    simp only [Except.bind]
    constructor
    · intro h; cases h
    · rintro ⟨hcntP, _⟩
      have hok := (checkCommanderCounts_countNames_ok_iff allCards).mpr hcntP
      rw [hcnt] at hok; cases hok
  | ok u =>
    cases u
    have hcntProp := (checkCommanderCounts_countNames_ok_iff allCards).mp hcnt
    change (if (!extraColorSpecs.isEmpty && !hasChooseColor && cmdCI.contains ec) = true then _ else _) = Except.ok () ↔ _
    have htail := validateExtraColorTail_ok_iff cmdCI hasChooseColor anyBasicLandsAllowed rbs extraColorSpecs cards (some ec)
    dsimp only at htail
    cases hne : !extraColorSpecs.isEmpty with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [htail]
      exact ⟨fun h => ⟨hcntProp, (fun hbad _ => by cases hbad), h⟩, fun ⟨_, _, h⟩ => h⟩
    | true =>
      cases hch : hasChooseColor with
      | true =>
        simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [htail]
        exact ⟨fun h => ⟨hcntProp, (fun _ hbad => by cases hbad), h⟩, fun ⟨_, _, h⟩ => h⟩
      | false =>
        cases hcon : cmdCI.contains ec with
        | true =>
          simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Except.bind]
          constructor
          · intro h; cases h
          · rintro ⟨_, hex, _⟩
            cases hex trivial trivial
        | false =>
          simp only [Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [htail]
          exact ⟨fun h => ⟨hcntProp, (fun _ _ => trivial), h⟩, fun ⟨_, _, h⟩ => h⟩

theorem validateCommanderDeck_ok_iff (commanders cards : Array CardDef)
    (extraColor? : Option Color := none) :
    validateCommanderDeck commanders cards extraColor? = .ok () ↔
      CommanderDeckValid commanders cards extraColor? := by
  unfold validateCommanderDeck CommanderDeckValid
  simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, bind]
  -- 1. Non-empty commanders check
  by_cases hcmdEmpty : commanders.isEmpty = true
  · have hsz : commanders.size = 0 := by rw [Array.isEmpty_iff.mp hcmdEmpty]; rfl
    simp only [hcmdEmpty, ↓reduceIte, Except.bind]
    constructor
    · intro h; cases h
    · intro h; omega
  · have hcmdPos : 0 < commanders.size := by
      have : commanders.size ≠ 0 := fun h0 =>
        hcmdEmpty (Array.isEmpty_iff.mpr (Array.eq_empty_of_size_eq_zero h0))
      omega
    have hcmdEmptyF : commanders.isEmpty = false := Bool.eq_false_iff.mpr hcmdEmpty
    simp only [hcmdEmptyF, Bool.false_eq_true, ↓reduceIte]
    -- 1b. CR 702.124: At most 2 commanders, and both must have Partner if 2.
    by_cases hgt2 : commanders.size > 2
    · simp only [hgt2, ↓reduceIte, Except.bind]
      constructor
      · intro h; cases h
      · intro hv; have := hv.2.1; omega
    · have hle2 : commanders.size ≤ 2 := by omega
      simp only [hgt2, ↓reduceIte]
      -- 1b. CR 702.124: Two commanders must satisfy `canPartnerCommanders`.
      have hgate : ∀ (rest : Except CommanderDeckError Unit) (P : Prop),
          ((∀ c1 c2, commanders.toList = [c1, c2] → canPartnerCommanders c1 c2 = true) →
            (rest = Except.ok () ↔ P)) →
          ((if h2 : commanders.size = 2 then
            if (!canPartnerCommanders (commanders[0]'(by omega)) (commanders[1]'(by omega))) = true then
              (Except.error (CommanderDeckError.invalidPartnerCommanders 2)).bind (fun _ : Unit => rest)
            else rest
          else rest) = Except.ok () ↔
            (0 < commanders.size ∧ commanders.size ≤ 2 ∧
              (∀ c1 c2, commanders.toList = [c1, c2] → canPartnerCommanders c1 c2 = true) ∧ P)) := by
        intro rest P hrest
        by_cases h2 : commanders.size = 2
        · rw [dite_eq_left h2]
          have hlen : commanders.toList.length = 2 := by simpa using h2
          have hlist : commanders.toList = [commanders[0]'(by omega), commanders[1]'(by omega)] := by
            cases hl : commanders.toList with
            | nil => simp [hl] at hlen
            | cons a rest' =>
              cases rest' with
              | nil => simp [hl] at hlen
              | cons b tail =>
                cases tail with
                | cons _ _ => simp [hl] at hlen
                | nil =>
                  have ha : commanders[0]'(by omega) = a := by
                    rw [← Array.getElem_toList (by omega)]; simp [hl]
                  have hb : commanders[1]'(by omega) = b := by
                    rw [← Array.getElem_toList (by omega)]; simp [hl]
                  rw [ha, hb]
          by_cases hpart : canPartnerCommanders (commanders[0]'(by omega)) (commanders[1]'(by omega)) = true
          · have hnot : (!canPartnerCommanders (commanders[0]'(by omega)) (commanders[1]'(by omega))) = false := by
              simp [hpart]
            have hpartProp : ∀ c1 c2, commanders.toList = [c1, c2] → canPartnerCommanders c1 c2 = true := by
              intro c1 c2 heq; rw [hlist] at heq; cases heq; exact hpart
            simp only [hnot, Bool.false_eq_true, ↓reduceIte]
            rw [hrest hpartProp]
            exact ⟨fun hp => ⟨hcmdPos, hle2, hpartProp, hp⟩, fun ⟨_, _, _, hp⟩ => hp⟩
          · have hnot : (!canPartnerCommanders (commanders[0]'(by omega)) (commanders[1]'(by omega))) = true := by
              simp [Bool.eq_false_iff.mpr hpart]
            simp only [hnot, ↓reduceIte, Except.bind]
            constructor
            · intro h; cases h
            · intro hv; exact absurd (hv.2.2.1 _ _ hlist) hpart
        · rw [dite_eq_right h2]
          have hpartProp : ∀ c1 c2, commanders.toList = [c1, c2] → canPartnerCommanders c1 c2 = true := by
            intro c1 c2 heq
            have : commanders.size = 2 := by
              have := congrArg List.length heq
              simpa using this
            exact absurd this h2
          rw [hrest hpartProp]
          exact ⟨fun hp => ⟨hcmdPos, hle2, hpartProp, hp⟩, fun ⟨_, _, _, hp⟩ => hp⟩
      apply hgate
      intro _hpartProp
      -- 2. Commander eligibility check
      cases hel : checkEligibleCommanders commanders.toList with
      | error e =>
        simp only [Except.bind]
        constructor
        · intro h; cases h
        · intro hv
          have hok := (checkEligibleCommanders_ok_iff commanders.toList).mpr hv.1
          rw [hel] at hok; cases hok
      | ok u =>
        cases u
        have helProp := (checkEligibleCommanders_ok_iff commanders.toList).mp hel
        change (if _ then _ else _) = Except.ok () ↔ _
        cases hnm : (commanders.filterMap CardDef.rulebreaker?).any fun
            | .noMaxDeckSize => true
            | _ => false with
        | true =>
          simp only [↓reduceIte]
          by_cases hlt : commanders.size + cards.size < 100
          · simp only [hlt, ↓reduceIte, Except.bind]
            constructor
            · intro h; cases h
            · intro hv; have := hv.2.1; omega
          · simp only [hlt, ↓reduceIte]
            have hge : 100 ≤ commanders.size + cards.size := by omega
            cases extraColor? with
            | none =>
              dsimp only
              apply Iff.trans (validateAfterCounts_none_ok_iff (commanders ++ cards) cards
                (commanderColorIdentity commanders none) _ _ (commanders.filterMap CardDef.rulebreaker?) _)
              constructor
              · intro h'
                exact ⟨helProp, hge, h'.1, (fun _ hc _ _ => by cases hc), h'.2.1, h'.2.2⟩
              · intro hv
                exact ⟨hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
            | some ec =>
              dsimp only
              apply Iff.trans (validateAfterCounts_some_ok_iff (commanders ++ cards) cards
                (commanderColorIdentity commanders (some ec)) _ _ (commanders.filterMap CardDef.rulebreaker?) _ ec)
              constructor
              · intro h'
                exact ⟨helProp, hge, h'.1, (fun ec' heq => by cases heq; exact h'.2.1), h'.2.2.1, h'.2.2.2⟩
              · intro hv
                exact ⟨hv.2.2.1, hv.2.2.2.1 ec rfl, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases heq : commanders.size + cards.size = 100
          · have hne : (commanders.size + cards.size != 100) = false := by simp [heq]
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            cases extraColor? with
            | none =>
              dsimp only
              apply Iff.trans (validateAfterCounts_none_ok_iff (commanders ++ cards) cards
                (commanderColorIdentity commanders none) _ _ (commanders.filterMap CardDef.rulebreaker?) _)
              constructor
              · intro h'
                exact ⟨helProp, heq, h'.1, (fun _ hc _ _ => by cases hc), h'.2.1, h'.2.2⟩
              · intro hv
                exact ⟨hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
            | some ec =>
              dsimp only
              apply Iff.trans (validateAfterCounts_some_ok_iff (commanders ++ cards) cards
                (commanderColorIdentity commanders (some ec)) _ _ (commanders.filterMap CardDef.rulebreaker?) _ ec)
              constructor
              · intro h'
                exact ⟨helProp, heq, h'.1, (fun ec' heq' => by cases heq'; exact h'.2.1), h'.2.2.1, h'.2.2.2⟩
              · intro hv
                exact ⟨hv.2.2.1, hv.2.2.2.1 ec rfl, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
          · have hne : (commanders.size + cards.size != 100) = true := bne_iff_ne.mpr heq
            simp only [hne, ↓reduceIte, Except.bind]
            constructor
            · intro h; cases h
            · intro hv; exact absurd hv.2.1 heq

theorem isLegalCommanderDeck_eq_true_iff (commanders cards : Array CardDef)
    (extraColor? : Option Color := none) :
    isLegalCommanderDeck commanders cards extraColor? = true ↔
      CommanderDeckValid commanders cards extraColor? := by
  rw [← validateCommanderDeck_ok_iff commanders cards extraColor?]
  unfold isLegalCommanderDeck
  cases validateCommanderDeck commanders cards extraColor? with
  | ok u => cases u; simp [Except.toBool]
  | error _ => simp [Except.toBool]

end Mtg.Engine
