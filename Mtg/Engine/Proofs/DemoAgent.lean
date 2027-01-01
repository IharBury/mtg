import Mtg.Engine.Agent
import Mtg.Engine.Agent.Strategy
import Mtg.Demo.Shortcuts
import Mtg.Demo.DeckList
import Mtg.Demo.Cli

/-!
# Heuristic Agent & Console Demo Contracts (`Mtg.Engine.Proofs.DemoAgent`)

Non-precompiled Tier-B kernel-checked theorem suite for Phase 8 covering:
- `Mtg.Engine.Agent` & `Mtg.Engine.Agent.Strategy`:
  - `Agent.choose_some_pre` (`Agent.choose g actor = some a → g.over = false ∧ g.actor = some actor`)
  - `Agent.playWithRng_zero_eq`, `Agent.play_zero_eq`
  - `Agent.playWithRng_over_eq`, `Agent.play_over_eq`
  - `Agent.chooseWith_some_pre`, `Agent.chooseWith_defaultStrategy`, `Agent.bySeat_none_falls_back`
  - `Agent.playWithStrategyAndRng_zero_eq`, `Agent.playWithStrategy_zero_eq`
  - `Agent.playWithStrategyAndRng_over_eq`, `Agent.playWithStrategy_over_eq`
  - `Agent.shockReplacementUnlocksAnySpell_empty`, `Agent.countOpenManaColor_le_manaSources`,
    `Agent.countLandManaColor_le_playerLands`, `Agent.canPaySpellAfterActivation_false_of_not_activatable`,
    `Agent.stackObjectSourceName_spell`, `Agent.targetWardManaValue_eq_zero_of_empty`,
    `Agent.isStackObjectTargetedBy_empty`
- `Mtg.Demo` (`DeckList.lean`):
  - `parseDeckCountPrefix_name_nonempty`, `deckListEntry?_name_nonempty`, `findCardIn?_mem`
  - `parseDeckListWithSideboardIn_mem_catalog`, `parseDeckListWithSideboardIn_nonempty`
  - `parseDeckListIn_mem_catalog`, `parseDeckListIn_nonempty`
  - `parseDeckListWithSideboard_supported`, `parseDeckList_supported`
    (derived directly from the parametric `*In` theorems without unfolding `supportedCatalogCards`)
- `Mtg.Demo.Commands`:
  - `parseObjectIds_ok_nonempty`, `parseObjectIds_ok_size_eq`, `parseObjectIds_ok_getElem`
  - `parseBlockAssignments_ok_nonempty`, `parseBlockAssignments_ok_paired`
  - `parseRequiredObjectId_ok_iff`, `parseNatArg_ok_iff`
- `Mtg.Demo.Shortcuts`:
  - `PassUntilTrace` inductive execution trace
  - `passUntilCommand?_mem`, `passUntilGoalCommand?_mem`
  - `applyPassUntilGoalSteps_named_nonempty`
  - `applyPassUntilGoalSteps_trace`, `applyPassUntilGoalSteps_empty_trace`
  - `PassUntilTrace.forall_cmd`, `applyPassUntilGoalSteps_cmds_sound`, `applyPassUntil_spec`
- `Mtg.Demo.MatchupStrategy` & `Mtg.Demo.Cli`:
  - `playersFromFlags_ok_spec` (`2 ≤ players.size ∧ duplicatePlayerName? players = none`)
  - `parseStandardDeck_id_roundtrip`, `parseDemoDeck_standard_id_roundtrip`, `standardDeck_id_not_file`
  - `chooseAzoriusMomoAction_some_pre`, `chooseFourColorControlAction_some_pre`
  - `azoriusMomoVs4cControlStrategy_other_seat`
  - `azoriusMomoVs4cControlSeats?_size_ne_two`, `azoriusMomoVs4cControlSeats?_distinct`
  - `azoriusMomoVs4cControlSeats?_welcome`, `azoriusMomoVs4cControlSeats?_mirror_momo`,
    `azoriusMomoVs4cControlSeats?_mirror_ctrl`
-/

namespace Mtg.Engine

private local instance instLawfulBEqPlayerId : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

/-! ### 1. Heuristic Agent (`Mtg/Engine/Agent.lean`) -/

namespace Agent

theorem choose_some_pre (g : Game) (actor : PlayerId) (a : Action)
    (h : Agent.choose g actor = some a) :
    g.over = false ∧ g.actor = some actor := by
  unfold Agent.choose at h
  cases hover : g.over with
  | true =>
    simp [hover] at h
  | false =>
    simp only [hover, Bool.false_eq_true, ↓reduceIte] at h
    cases hact : (g.actor != some actor) with
    | true =>
      simp [hact] at h
    | false =>
      have hEq : g.actor = some actor := by
        simp only [bne_eq_false_iff_eq] at hact
        exact hact
      exact ⟨rfl, hEq⟩

theorem playWithRng_zero_eq (g : Game) (rng : Rng) (hrng : rng.state ≠ 0) :
    Agent.playWithRng g 0 rng hrng =
      (g.resolvePendingRandom rng hrng).2.logMsg "Stopped: action limit reached" := by
  unfold Agent.playWithRng
  rfl

theorem play_zero_eq (g : Game) (seed : UInt64) :
    Agent.play g 0 seed =
      (g.resolvePendingRandom (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed)).2.logMsg
        "Stopped: action limit reached" := by
  unfold Agent.play
  exact playWithRng_zero_eq g (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed)

theorem playWithRng_over_eq (g : Game) (n : Nat) (rng : Rng) (hrng : rng.state ≠ 0)
    (hover : (g.resolvePendingRandom rng hrng).2.over = true) :
    Agent.playWithRng g (n + 1) rng hrng = (g.resolvePendingRandom rng hrng).2 := by
  unfold Agent.playWithRng
  simp [hover]

theorem play_over_eq (g : Game) (n : Nat) (seed : UInt64)
    (hover : (g.resolvePendingRandom (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed)).2.over = true) :
    Agent.play g (n + 1) seed =
      (g.resolvePendingRandom (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed)).2 := by
  unfold Agent.play
  exact playWithRng_over_eq g n (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed) hover

theorem chooseWith_some_pre (strategy : Strategy) (g : Game) (actor : PlayerId) (a : Action)
    (h : Agent.chooseWith strategy g actor = some a) :
    g.over = false ∧ g.actor = some actor := by
  unfold Agent.chooseWith at h
  cases hover : g.over with
  | true => simp [hover] at h
  | false =>
    simp only [hover, Bool.false_eq_true, ↓reduceIte] at h
    cases hact : (g.actor != some actor) with
    | true => simp [hact] at h
    | false =>
      have hEq : g.actor = some actor := by
        simp only [bne_eq_false_iff_eq] at hact
        exact hact
      exact ⟨rfl, hEq⟩

theorem chooseWith_defaultStrategy (g : Game) (actor : PlayerId) :
    Agent.chooseWith Agent.defaultStrategy g actor = Agent.choose g actor := by
  unfold Agent.chooseWith Agent.defaultStrategy
  cases hover : g.over with
  | true =>
    unfold Agent.choose
    simp [hover]
  | false =>
    cases hact : (g.actor != some actor) with
    | true =>
      unfold Agent.choose
      simp [hover, hact]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases Agent.choose g actor <;> rfl

theorem bySeat_none_falls_back (policyFor : PlayerId → Option (Game → PlayerId → Option Action))
    (g : Game) (actor : PlayerId) (hnone : policyFor actor = none) :
    Agent.chooseWith (Strategy.bySeat policyFor) g actor = Agent.choose g actor := by
  unfold Agent.chooseWith Strategy.bySeat
  cases hover : g.over with
  | true =>
    unfold Agent.choose
    simp [hover]
  | false =>
    cases hact : (g.actor != some actor) with
    | true =>
      unfold Agent.choose
      simp [hover, hact]
    | false =>
      simp [hnone]

theorem playWithStrategyAndRng_zero_eq (strategy : Strategy) (g : Game)
    (rng : Rng) (hrng : rng.state ≠ 0) :
    Agent.playWithStrategyAndRng strategy g 0 rng hrng =
      (g.resolvePendingRandom rng hrng).2.logMsg "Stopped: action limit reached" := by
  unfold Agent.playWithStrategyAndRng
  rfl

theorem playWithStrategy_zero_eq (strategy : Strategy) (g : Game) (seed : UInt64) :
    Agent.playWithStrategy strategy g 0 seed =
      (g.resolvePendingRandom (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed)).2.logMsg
        "Stopped: action limit reached" := by
  unfold Agent.playWithStrategy
  exact playWithStrategyAndRng_zero_eq strategy g (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed)

theorem playWithStrategyAndRng_over_eq (strategy : Strategy) (g : Game) (n : Nat)
    (rng : Rng) (hrng : rng.state ≠ 0)
    (hover : (g.resolvePendingRandom rng hrng).2.over = true) :
    Agent.playWithStrategyAndRng strategy g (n + 1) rng hrng =
      (g.resolvePendingRandom rng hrng).2 := by
  unfold Agent.playWithStrategyAndRng
  simp [hover]

theorem playWithStrategy_over_eq (strategy : Strategy) (g : Game) (n : Nat) (seed : UInt64)
    (hover : (g.resolvePendingRandom (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed)).2.over = true) :
    Agent.playWithStrategy strategy g (n + 1) seed =
      (g.resolvePendingRandom (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed)).2 := by
  unfold Agent.playWithStrategy
  exact playWithStrategyAndRng_over_eq strategy g n (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed) hover

theorem shockReplacementUnlocksAnySpell_empty (g : Game) (p : PlayerId)
    (choices : Array ReplacementId) :
    Agent.shockReplacementUnlocksAnySpell g p choices #[] = false := rfl

private theorem foldl_count_le_aux {α : Type} (pred : α → Bool) (xs : List α) (acc : Nat) :
    xs.foldl (fun a x => if pred x then a + 1 else a) acc ≤ acc + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    cases pred x
    · have h := ih acc
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · have h := ih (acc + 1)
      simp only [↓reduceIte]
      omega

theorem countOpenManaColor_le_manaSources (g : Game) (p : PlayerId) (m : ManaType) :
    Agent.countOpenManaColor g p m ≤ (g.manaSources p).size := by
  unfold Agent.countOpenManaColor
  rw [← Array.foldl_toList]
  have h := foldl_count_le_aux (fun x : GameObject × Array ManaType => x.2.contains m)
    (g.manaSources p).toList 0
  simpa using h

theorem countLandManaColor_le_playerLands (g : Game) (p : PlayerId) (m : ManaType) :
    Agent.countLandManaColor g p m ≤ (Agent.playerLands g p).size := by
  unfold Agent.countLandManaColor
  rw [← Array.foldl_toList]
  have h := foldl_count_le_aux (fun l : GameObject =>
    (g.manaAbilityDefs l).any fun d =>
      d.tap && !d.untap && !d.removesSource && d.picks.isEmpty &&
      d.payLife == 0 && !d.hasExtraInteractiveCost &&
      d.output.allows #[m] && g.manaAbilityDefUsable p l d)
    (Agent.playerLands g p).toList 0
  simpa using h

theorem canPaySpellAfterActivation_false_of_not_activatable (g : Game) (p : PlayerId)
    (src : GameObject) (idx : Nat) (spell : GameObject)
    (preserve : GameObject → Bool)
    (h : Agent.canActivateAbilityAt g p src idx = false) :
    Agent.canPaySpellAfterActivation g p src idx spell preserve = false := by
  unfold Agent.canPaySpellAfterActivation
  simp [h]

theorem stackObjectSourceName_spell (g : Game) (o : GameObject)
    (ht : o.triggeredAbility = none) (ha : o.abilityEffect = none) :
    Agent.stackObjectSourceName g o = o.printed.name := by
  unfold Agent.stackObjectSourceName
  simp [ht, ha]

theorem targetWardManaValue_eq_zero_of_empty (g : Game) (o : GameObject)
    (h : g.wardCostsOn o = #[]) :
    Agent.targetWardManaValue g o = 0 := by
  unfold Agent.targetWardManaValue
  simp [h]

theorem isStackObjectTargetedBy_empty (g : Game) (p : PlayerId) (oid : ObjectId)
    (h : g.stack = #[]) :
    Agent.isStackObjectTargetedBy g p oid = false := by
  unfold Agent.isStackObjectTargetedBy
  simp [h]

end Agent

end Mtg.Engine

/-! ### 2. Deck List Parsing (`Mtg/Demo/DeckList.lean`) -/

namespace Mtg.Demo

open Mtg.Engine

private theorem if_isEmpty_some_ne (nm : String) (m n : Nat) (name : String)
    (h : (if nm.isEmpty = true then none else some (m, nm)) = some (n, name)) :
    name.isEmpty = false := by
  cases he : nm.isEmpty with
  | true => simp [he] at h
  | false =>
    simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact he

theorem parseDeckCountPrefix_name_nonempty (s : String) (n : Nat) (name : String)
    (h : parseDeckCountPrefix s = some (n, name)) :
    name.isEmpty = false := by
  unfold parseDeckCountPrefix at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · exact if_isEmpty_some_ne _ _ n name h
        · split at h
          · split at h
            · cases h
            · split at h
              · exact if_isEmpty_some_ne _ _ n name h
              · cases h
          · cases h

theorem deckListEntry?_name_nonempty (raw : String) (n : Nat) (name : String)
    (h : deckListEntry? raw = some (n, name)) :
    name.isEmpty = false := by
  unfold deckListEntry? at h
  dsimp only at h
  cases hskip : (raw.trimAscii.copy.isEmpty || raw.trimAscii.copy.startsWith "#") with
  | true => rw [hskip] at h; simp at h
  | false =>
    simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · cases hp : parseDeckCountPrefix raw.trimAscii.copy with
      | some p =>
        rw [hp] at h
        simp only [Option.some.injEq] at h
        subst h
        exact parseDeckCountPrefix_name_nonempty _ _ _ hp
      | none =>
        rw [hp] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        cases he : raw.trimAscii.copy.isEmpty with
        | false => rfl
        | true => simp [he] at hskip

theorem findCardIn?_mem (catalog : Array CardDef) (name : String) (c : CardDef)
    (h : findCardIn? catalog name = some c) :
    c ∈ catalog := by
  unfold findCardIn? at h
  dsimp only at h
  cases h1 : catalog.find? (fun x => x.name == name || x.combinedName == name) with
  | some c1 =>
    rw [h1] at h
    simp only [Option.some.injEq] at h
    subst h
    exact Array.mem_of_find?_eq_some h1
  | none =>
    rw [h1] at h
    exact Array.mem_of_find?_eq_some h

private theorem mem_copies_eq (n : Nat) (c x : CardDef) (h : x ∈ Catalog.copies n c) :
    x = c := by
  unfold Catalog.copies at h
  exact (Array.mem_replicate.mp h).2

private theorem size_pos_of_isEmpty_false {α : Type} {xs : Array α} (h : xs.isEmpty = false) :
    0 < xs.size := by
  cases hsz : xs.size with
  | zero =>
    have : xs.isEmpty = true := by simp [Array.isEmpty, hsz]
    rw [this] at h
    cases h
  | succ n => exact Nat.succ_pos n

private theorem parseDeckListWithSideboardLoop_inv_aux (k : Nat) :
    ∀ (catalog : Array CardDef) (lines : Array String) (idx : Nat)
      (sideboard : Bool) (cards side outCards outSide : Array CardDef),
      lines.size - idx ≤ k →
      (∀ c ∈ cards, c ∈ catalog) →
      (∀ c ∈ side, c ∈ catalog) →
      parseDeckListWithSideboardLoop catalog lines idx sideboard cards side =
        .ok (outCards, outSide) →
      (∀ c ∈ outCards, c ∈ catalog) ∧ (∀ c ∈ outSide, c ∈ catalog) ∧ 0 < outCards.size := by
  induction k with
  | zero =>
    intro catalog lines idx sideboard cards side outCards outSide hle hcards hside hok
    have hnotlt : ¬idx < lines.size := by omega
    unfold parseDeckListWithSideboardLoop at hok
    simp only [hnotlt, ↓reduceDIte] at hok
    cases hempty : cards.isEmpty with
    | true => simp [hempty] at hok
    | false =>
      simp only [hempty, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨hcards, hside, size_pos_of_isEmpty_false hempty⟩
  | succ k ih =>
    intro catalog lines idx sideboard cards side outCards outSide hle hcards hside hok
    unfold parseDeckListWithSideboardLoop at hok
    by_cases hlt : idx < lines.size
    · simp only [hlt, ↓reduceDIte] at hok
      have hle' : lines.size - (idx + 1) ≤ k := by omega
      cases hsb : isSideboardHeader lines[idx] with
      | true =>
        simp only [hsb, ↓reduceIte] at hok
        exact ih catalog lines (idx + 1) true cards side outCards outSide hle' hcards hside hok
      | false =>
        simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hok
        cases hd : isDeckHeader lines[idx] with
        | true =>
          simp only [hd, ↓reduceIte] at hok
          exact ih catalog lines (idx + 1) false cards side outCards outSide hle' hcards hside hok
        | false =>
          simp only [hd, Bool.false_eq_true, ↓reduceIte] at hok
          cases hentry : deckListEntry? lines[idx] with
          | none =>
            rw [hentry] at hok
            exact ih catalog lines (idx + 1) sideboard cards side outCards outSide hle' hcards hside hok
          | some pair =>
            rcases pair with ⟨n, name⟩
            rw [hentry] at hok
            dsimp only at hok
            cases hzero : (n == 0) with
            | true => simp [hzero] at hok
            | false =>
              simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hok
              cases hfind : findCardIn? catalog name with
              | none => simp [hfind] at hok
              | some c =>
                rw [hfind] at hok
                dsimp only at hok
                have hcMem : c ∈ catalog := findCardIn?_mem catalog name c hfind
                cases hsideFlag : sideboard with
                | true =>
                  simp only [hsideFlag, ↓reduceIte] at hok
                  have hside' : ∀ x ∈ side ++ Catalog.copies n c, x ∈ catalog := by
                    intro x hx
                    rcases Array.mem_append.mp hx with h1 | h2
                    · exact hside x h1
                    · rw [mem_copies_eq n c x h2]; exact hcMem
                  exact ih catalog lines (idx + 1) true cards (side ++ Catalog.copies n c)
                    outCards outSide hle' hcards hside' hok
                | false =>
                  simp only [hsideFlag, Bool.false_eq_true, ↓reduceIte] at hok
                  have hcards' : ∀ x ∈ cards ++ Catalog.copies n c, x ∈ catalog := by
                    intro x hx
                    rcases Array.mem_append.mp hx with h1 | h2
                    · exact hcards x h1
                    · rw [mem_copies_eq n c x h2]; exact hcMem
                  exact ih catalog lines (idx + 1) false (cards ++ Catalog.copies n c) side
                    outCards outSide hle' hcards' hside hok
    · simp only [hlt, ↓reduceDIte] at hok
      cases hempty : cards.isEmpty with
      | true => simp [hempty] at hok
      | false =>
        simp only [hempty, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        exact ⟨hcards, hside, size_pos_of_isEmpty_false hempty⟩

theorem parseDeckListWithSideboardIn_mem_catalog (catalog : Array CardDef)
    (lines : Array String) (cards side : Array CardDef)
    (h : parseDeckListWithSideboardIn catalog lines = .ok (cards, side)) :
    (∀ c ∈ cards, c ∈ catalog) ∧ (∀ c ∈ side, c ∈ catalog) := by
  have hinv := parseDeckListWithSideboardLoop_inv_aux lines.size catalog lines 0 false #[] #[]
    cards side (Nat.le_refl _) (by intro _ hc; simp at hc) (by intro _ hc; simp at hc) h
  exact ⟨hinv.1, hinv.2.1⟩

theorem parseDeckListWithSideboardIn_nonempty (catalog : Array CardDef)
    (lines : Array String) (cards side : Array CardDef)
    (h : parseDeckListWithSideboardIn catalog lines = .ok (cards, side)) :
    0 < cards.size := by
  have hinv := parseDeckListWithSideboardLoop_inv_aux lines.size catalog lines 0 false #[] #[]
    cards side (Nat.le_refl _) (by intro _ hc; simp at hc) (by intro _ hc; simp at hc) h
  exact hinv.2.2

theorem parseDeckListIn_mem_catalog (catalog : Array CardDef)
    (lines : Array String) (cards : Array CardDef)
    (h : parseDeckListIn catalog lines = .ok cards) :
    ∀ c ∈ cards, c ∈ catalog := by
  unfold parseDeckListIn at h
  cases hres : parseDeckListWithSideboardIn catalog lines with
  | error e =>
    rw [hres] at h
    simp only [Except.map] at h
    cases h
  | ok pair =>
    rw [hres] at h
    rcases pair with ⟨main, side⟩
    simp only [Except.map, Except.ok.injEq] at h
    subst h
    exact (parseDeckListWithSideboardIn_mem_catalog catalog lines main side hres).1

theorem parseDeckListIn_nonempty (catalog : Array CardDef)
    (lines : Array String) (cards : Array CardDef)
    (h : parseDeckListIn catalog lines = .ok cards) :
    0 < cards.size := by
  unfold parseDeckListIn at h
  cases hres : parseDeckListWithSideboardIn catalog lines with
  | error e =>
    rw [hres] at h
    simp only [Except.map] at h
    cases h
  | ok pair =>
    rw [hres] at h
    rcases pair with ⟨main, side⟩
    simp only [Except.map, Except.ok.injEq] at h
    subst h
    exact parseDeckListWithSideboardIn_nonempty catalog lines main side hres

theorem parseDeckListWithSideboard_supported (lines : Array String)
    (cards side : Array CardDef)
    (h : parseDeckListWithSideboard lines = .ok (cards, side)) :
    (∀ c ∈ cards, c ∈ supportedCatalogCards) ∧
      (∀ c ∈ side, c ∈ supportedCatalogCards) ∧
      0 < cards.size := by
  unfold parseDeckListWithSideboard at h
  have hmem := parseDeckListWithSideboardIn_mem_catalog supportedCatalogCards lines cards side h
  have hpos := parseDeckListWithSideboardIn_nonempty supportedCatalogCards lines cards side h
  exact ⟨hmem.1, hmem.2, hpos⟩

theorem parseDeckList_supported (lines : Array String) (cards : Array CardDef)
    (h : parseDeckList lines = .ok cards) :
    (∀ c ∈ cards, c ∈ supportedCatalogCards) ∧ 0 < cards.size := by
  unfold parseDeckList at h
  exact ⟨parseDeckListIn_mem_catalog supportedCatalogCards lines cards h,
    parseDeckListIn_nonempty supportedCatalogCards lines cards h⟩

end Mtg.Demo

/-! ### 3. Console Command Parsers (`Mtg/Demo/Commands.lean`) -/

namespace Mtg.Engine.Proofs.DemoAgent

open Mtg.Engine

private theorem size_pos_of_isEmpty_false' {α : Type} {xs : Array α} (h : xs.isEmpty = false) :
    0 < xs.size := by
  cases hsz : xs.size with
  | zero =>
    have : xs.isEmpty = true := by simp [Array.isEmpty, hsz]
    rw [this] at h
    cases h
  | succ n => exact Nat.succ_pos n

private theorem parseObjectIds_go_size (usage : String) (toks : List String)
    (acc ids : Array ObjectId)
    (h : parseObjectIds.go usage toks acc = .ok ids) :
    0 < ids.size ∧ ids.size = acc.size + toks.length := by
  induction toks generalizing acc with
  | nil =>
    unfold parseObjectIds.go at h
    cases hempty : acc.isEmpty with
    | true => simp [hempty] at h
    | false =>
      simp only [hempty, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      exact ⟨size_pos_of_isEmpty_false' hempty, by simp⟩
  | cons t rest ih =>
    unfold parseObjectIds.go at h
    cases hp : parseObjectId? t with
    | none => simp [hp] at h
    | some id =>
      rw [hp] at h
      obtain ⟨hpos, hsz⟩ := ih (acc.push id) h
      refine ⟨hpos, ?_⟩
      simp only [Array.size_push, List.length_cons] at hsz ⊢
      omega

private theorem parseObjectIds_go_getElem (usage : String) (toks : List String)
    (acc ids : Array ObjectId)
    (h : parseObjectIds.go usage toks acc = .ok ids) :
    (∀ (i : Nat) (hi : i < acc.size),
      ids[i]'(by have := (parseObjectIds_go_size usage toks acc ids h).2; omega) = acc[i]) ∧
    (∀ (j : Nat) (hj : j < toks.length),
      parseObjectId? toks[j] =
        some (ids[acc.size + j]'(by have := (parseObjectIds_go_size usage toks acc ids h).2; omega))) := by
  induction toks generalizing acc with
  | nil =>
    unfold parseObjectIds.go at h
    cases hempty : acc.isEmpty with
    | true => simp [hempty] at h
    | false =>
      simp only [hempty, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      refine ⟨fun i hi => rfl, fun j hj => by simp at hj⟩
  | cons t rest ih =>
    unfold parseObjectIds.go at h
    cases hp : parseObjectId? t with
    | none => simp [hp] at h
    | some id =>
      rw [hp] at h
      obtain ⟨hacc, hrest⟩ := ih (acc.push id) h
      refine ⟨?_, ?_⟩
      · intro i hi
        have h1 := hacc i (by simp; omega)
        simp only [Array.getElem_push_lt hi] at h1
        exact h1
      · intro j hj
        cases j with
        | zero =>
          have h1 := hacc acc.size (by simp)
          simp only [Array.getElem_push_eq] at h1
          simpa [h1] using hp
        | succ j' =>
          have hj' : j' < rest.length := by simp at hj; omega
          have h2 := hrest j' hj'
          have hidx : (acc.push id).size + j' = acc.size + (j' + 1) := by
            simp only [Array.size_push]; omega
          simp only [List.getElem_cons_succ]
          simpa only [hidx] using h2

theorem parseObjectIds_ok_nonempty (tokens : List String) (usage : String) (ids : Array ObjectId)
    (h : parseObjectIds tokens usage = .ok ids) :
    0 < ids.size :=
  (parseObjectIds_go_size usage (commandTokens tokens) #[] ids h).1

theorem parseObjectIds_ok_size_eq (tokens : List String) (usage : String) (ids : Array ObjectId)
    (h : parseObjectIds tokens usage = .ok ids) :
    ids.size = (commandTokens tokens).length := by
  have hsz := (parseObjectIds_go_size usage (commandTokens tokens) #[] ids h).2
  simpa using hsz

theorem parseObjectIds_ok_getElem (tokens : List String) (usage : String) (ids : Array ObjectId)
    (h : parseObjectIds tokens usage = .ok ids)
    (i : Nat) (hi : i < (commandTokens tokens).length) :
    parseObjectId? (commandTokens tokens)[i] =
      some (ids[i]'(by rw [parseObjectIds_ok_size_eq tokens usage ids h]; exact hi)) := by
  have hg := (parseObjectIds_go_getElem usage (commandTokens tokens) #[] ids h).2 i hi
  simpa using hg

private theorem pairObjectIdsLoop_size_aux (k : Nat) :
    ∀ (ids : Array ObjectId) (idx : Nat) (acc : Array (ObjectId × ObjectId)),
      ids.size - idx ≤ k →
      idx ≤ ids.size →
      (ids.size - idx) % 2 = 0 →
      (pairObjectIdsLoop ids idx acc).size = acc.size + (ids.size - idx) / 2 := by
  induction k with
  | zero =>
    intro ids idx acc hbound hle _
    unfold pairObjectIdsLoop
    have hnot : ¬idx + 1 < ids.size := by omega
    simp only [hnot, ↓reduceDIte]
    omega
  | succ k ih =>
    intro ids idx acc hbound hle heven
    unfold pairObjectIdsLoop
    by_cases hlt : idx + 1 < ids.size
    · simp only [hlt, ↓reduceDIte]
      have h1 := ih ids (idx + 2) (acc.push (ids[idx]'(by omega), ids[idx + 1]'hlt))
        (by omega) (by omega) (by omega)
      simp only [Array.size_push] at h1
      omega
    · simp only [hlt, ↓reduceDIte]
      omega

private theorem pairObjectIdsLoop_size (ids : Array ObjectId) (idx : Nat)
    (acc : Array (ObjectId × ObjectId))
    (hle : idx ≤ ids.size) (heven : (ids.size - idx) % 2 = 0) :
    (pairObjectIdsLoop ids idx acc).size = acc.size + (ids.size - idx) / 2 :=
  pairObjectIdsLoop_size_aux (ids.size - idx) ids idx acc (Nat.le_refl _) hle heven

private theorem pairObjectIdsLoop_getElem_aux (n : Nat) :
    ∀ (ids : Array ObjectId) (idx : Nat) (acc : Array (ObjectId × ObjectId))
      (hle : idx ≤ ids.size) (heven : (ids.size - idx) % 2 = 0),
      ids.size - idx ≤ n →
      (∀ (i : Nat) (hi : i < acc.size),
        (pairObjectIdsLoop ids idx acc)[i]'(by rw [pairObjectIdsLoop_size ids idx acc hle heven]; omega) =
          acc[i]) ∧
      (∀ (k : Nat) (hk : k < (ids.size - idx) / 2),
        (pairObjectIdsLoop ids idx acc)[acc.size + k]'(by rw [pairObjectIdsLoop_size ids idx acc hle heven]; omega) =
          (ids[idx + 2 * k]'(by omega), ids[idx + 2 * k + 1]'(by omega))) := by
  induction n with
  | zero =>
    intro ids idx acc hle heven hbound
    have hnot : ¬idx + 1 < ids.size := by omega
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [pairObjectIdsLoop, hnot, ↓reduceDIte]
    · intro k hk; omega
  | succ n ih =>
    intro ids idx acc hle heven hbound
    by_cases hlt : idx + 1 < ids.size
    · have hle' : idx + 2 ≤ ids.size := by omega
      have heven' : (ids.size - (idx + 2)) % 2 = 0 := by omega
      let acc' := acc.push (ids[idx]'(by omega), ids[idx + 1]'hlt)
      obtain ⟨hacc, htail⟩ := ih ids (idx + 2) acc' hle' heven' (by omega)
      have hunfold : pairObjectIdsLoop ids idx acc = pairObjectIdsLoop ids (idx + 2) acc' := by
        conv => lhs; unfold pairObjectIdsLoop
        simp only [hlt, ↓reduceDIte]
        rfl
      refine ⟨?_, ?_⟩
      · intro i hi
        have h1 := hacc i (by simp only [acc', Array.size_push]; omega)
        simp only [acc', Array.getElem_push_lt hi] at h1
        simpa [hunfold] using h1
      · intro k hk
        cases k with
        | zero =>
          have h1 := hacc acc.size (by simp [acc'])
          simp only [acc', Array.getElem_push_eq] at h1
          simpa [hunfold] using h1
        | succ k' =>
          have hk' : k' < (ids.size - (idx + 2)) / 2 := by omega
          have h2 := htail k' hk'
          have hidx1 : acc'.size + k' = acc.size + (k' + 1) := by
            simp only [acc', Array.size_push]; omega
          have hidx2 : idx + 2 + 2 * k' = idx + 2 * (k' + 1) := by omega
          have hidx3 : idx + 2 + 2 * k' + 1 = idx + 2 * (k' + 1) + 1 := by omega
          simpa [hunfold, hidx1, hidx2, hidx3] using h2
    · refine ⟨?_, ?_⟩
      · intro i hi
        simp only [pairObjectIdsLoop, hlt, ↓reduceDIte]
      · intro k hk; omega

theorem parseBlockAssignments_ok_paired (tokens : List String)
    (asgn : Array (ObjectId × ObjectId))
    (h : parseBlockAssignments tokens = .ok asgn) :
    0 < asgn.size ∧
      ∃ ids : Array ObjectId,
        parseObjectIds tokens blockUsage = .ok ids ∧
        ∃ hsz : ids.size = 2 * asgn.size,
          ∀ (k : Nat) (hk : k < asgn.size),
            asgn[k] = (ids[2 * k]'(by omega), ids[2 * k + 1]'(by omega)) := by
  unfold parseBlockAssignments at h
  cases hids : parseObjectIds tokens blockUsage with
  | error e => simp [hids, bind, Except.bind] at h
  | ok ids =>
    simp only [hids, bind, Except.bind] at h
    cases hmod : (ids.size % 2 != 0) with
    | true => simp [hmod, throw, throwThe, MonadExceptOf.throw] at h
    | false =>
      simp only [hmod, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      have heven : ids.size % 2 = 0 := by
        simpa [bne_eq_false_iff_eq] using hmod
      have hposIds : 0 < ids.size := parseObjectIds_ok_nonempty tokens blockUsage ids hids
      have hszLoop := pairObjectIdsLoop_size ids 0 #[] (Nat.zero_le _) (by simpa using heven)
      simp only [Array.size_empty, Nat.sub_zero, Nat.zero_add] at hszLoop
      have hposAsgn : 0 < (pairObjectIdsLoop ids 0 #[]).size := by omega
      have hszEq : ids.size = 2 * (pairObjectIdsLoop ids 0 #[]).size := by omega
      have hget := (pairObjectIdsLoop_getElem_aux ids.size ids 0 #[] (Nat.zero_le _)
        (by simpa using heven) (by simp)).2
      refine ⟨hposAsgn, ids, rfl, hszEq, ?_⟩
      intro k hk
      have h1 := hget k (by omega)
      simpa using h1

theorem parseBlockAssignments_ok_nonempty (tokens : List String)
    (asgn : Array (ObjectId × ObjectId))
    (h : parseBlockAssignments tokens = .ok asgn) :
    0 < asgn.size :=
  (parseBlockAssignments_ok_paired tokens asgn h).1

theorem parseRequiredObjectId_ok_iff (tokens : List String) (usage : String) (id : ObjectId) :
    parseRequiredObjectId tokens usage = .ok id ↔
      ∃ arg : String, commandTokens tokens = [arg] ∧ parseObjectId? arg = some id := by
  unfold parseRequiredObjectId
  cases htoks : commandTokens tokens with
  | nil => simp [throw, throwThe, MonadExceptOf.throw]
  | cons a rest =>
    cases rest with
    | cons b bs => simp [throw, throwThe, MonadExceptOf.throw]
    | nil =>
      cases hp : parseObjectId? a with
      | none => simp [hp, throw, throwThe, MonadExceptOf.throw]
      | some id' => simp [hp, pure, Except.pure, eq_comm]

theorem parseNatArg_ok_iff (tokens : List String) (usage : String) (n : Nat) :
    parseNatArg tokens usage = .ok n ↔
      ∃ arg : String, commandTokens tokens = [arg] ∧ arg.toNat? = some n := by
  unfold parseNatArg
  cases htoks : commandTokens tokens with
  | nil => simp [throw, throwThe, MonadExceptOf.throw]
  | cons a rest =>
    cases rest with
    | cons b bs => simp [throw, throwThe, MonadExceptOf.throw]
    | nil =>
      cases hp : a.toNat? with
      | none => simp [hp, throw, throwThe, MonadExceptOf.throw]
      | some n' => simp [hp, pure, Except.pure, eq_comm]

/-! ### 4. Pass-Until Shortcuts (`Mtg/Demo/Shortcuts.lean`) -/

/-- Inductive execution trace for `applyPassUntilGoalSteps`: each recorded command
was emitted by `passUntilGoalCommand?` on a non-terminal state and succeeded under
`applyPassUntilLine`. -/
inductive PassUntilTrace (goal : PassUntilGoal) (forceEmptyCombat : Bool) :
    Game → List String → Game → Prop where
  | nil (g : Game) : PassUntilTrace goal forceEmptyCombat g [] g
  | cons {g g1 g2 : Game} {line : String} {rest : List String}
      (hnotover : g.over = false)
      (hnotreached : reachedPassUntilGoal g goal = false)
      (hcmd : passUntilGoalCommand? g goal forceEmptyCombat = some line)
      (hstep : applyPassUntilLine g line = .ok g1)
      (htail : PassUntilTrace goal forceEmptyCombat g1 rest g2) :
      PassUntilTrace goal forceEmptyCombat g (line :: rest) g2

theorem passUntilCommand?_mem (g : Game) (forceEmptyCombat alwaysNoAttack : Bool)
    (line : String)
    (h : passUntilCommand? g forceEmptyCombat alwaysNoAttack = some line) :
    line = "pass" ∨ line = "noattack" ∨ line = "noblock" := by
  unfold passUntilCommand? at h
  cases hp : g.pending <;> cases ha : g.actor <;> simp [hp, ha] at h
  · exact Or.inl h.2.symm
  · exact Or.inr (Or.inl h.2.symm)
  · exact Or.inr (Or.inr h.2.symm)

private theorem issuerPassUntilCommand?_mem (g : Game) (issuer : PlayerId)
    (forceEmptyCombat alwaysNoAttack : Bool) (line : String)
    (h : issuerPassUntilCommand? g issuer forceEmptyCombat alwaysNoAttack = some line) :
    line = "pass" ∨ line = "noattack" ∨ line = "noblock" := by
  unfold issuerPassUntilCommand? at h
  cases ha : g.actor with
  | none => simp [ha] at h
  | some p =>
    rw [ha] at h
    dsimp only at h
    split at h
    · exact passUntilCommand?_mem g forceEmptyCombat alwaysNoAttack line h
    · cases h

theorem passUntilGoalCommand?_mem (g : Game) (goal : PassUntilGoal)
    (forceEmptyCombat : Bool) (line : String)
    (h : passUntilGoalCommand? g goal forceEmptyCombat = some line) :
    line = "pass" ∨ line = "noattack" ∨ line = "noblock" := by
  unfold passUntilGoalCommand? at h
  cases hkind : goal.kind with
  | named t =>
    rw [hkind] at h
    exact issuerPassUntilCommand?_mem g goal.issuer forceEmptyCombat (passUntilSkipsAttackers t) line h
  | ignore =>
    rw [hkind] at h
    exact issuerPassUntilCommand?_mem g goal.issuer forceEmptyCombat true line h

theorem applyPassUntilGoalSteps_named_nonempty (g : Game) (goal : PassUntilGoal)
    (target : PassUntilTarget) (fuel : Nat) (cmds : Array String)
    (forceEmptyCombat : Bool) (res : PassUntilResult)
    (hkind : goal.kind = .named target)
    (hok : applyPassUntilGoalSteps g goal fuel cmds forceEmptyCombat = .ok res)
    (hnotover : res.game.over = false)
    (hnotreached : reachedPassUntilGoal res.game goal = false) :
    res.commands.isEmpty = false := by
  induction fuel generalizing g cmds with
  | zero =>
    unfold applyPassUntilGoalSteps at hok
    simp [throw, throwThe, MonadExceptOf.throw] at hok
  | succ n ih =>
    unfold applyPassUntilGoalSteps at hok
    cases hdone : (g.over || reachedPassUntilGoal g goal) with
    | true =>
      simp only [hdone, ↓reduceIte, Except.ok.injEq] at hok
      subst hok
      simp only [Bool.or_eq_true] at hdone
      rcases hdone with ho | hr
      · rw [ho] at hnotover; cases hnotover
      · rw [hr] at hnotreached; cases hnotreached
    | false =>
      simp only [hdone, Bool.false_eq_true, ↓reduceIte] at hok
      cases hcmd : passUntilGoalCommand? g goal forceEmptyCombat with
      | none =>
        rw [hcmd, hkind] at hok
        dsimp only at hok
        cases hempty : cmds.isEmpty with
        | true => simp [hempty] at hok
        | false =>
          simp only [hempty, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
          subst hok
          exact hempty
      | some line =>
        rw [hcmd] at hok
        dsimp only at hok
        cases hstep : applyPassUntilLine g line with
        | error e =>
          rw [hstep] at hok
          dsimp only at hok
          cases hempty : cmds.isEmpty with
          | true => simp [hempty] at hok
          | false =>
            simp only [hempty, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
            subst hok
            exact hempty
        | ok g' =>
          rw [hstep] at hok
          exact ih g' (cmds.push line) hok

theorem applyPassUntilGoalSteps_trace (g : Game) (goal : PassUntilGoal)
    (fuel : Nat) (cmds : Array String) (forceEmptyCombat : Bool)
    (res : PassUntilResult)
    (hok : applyPassUntilGoalSteps g goal fuel cmds forceEmptyCombat = .ok res) :
    ∃ added : List String,
      res.commands.toList = cmds.toList ++ added ∧
      PassUntilTrace goal forceEmptyCombat g added res.game := by
  induction fuel generalizing g cmds with
  | zero =>
    unfold applyPassUntilGoalSteps at hok
    simp [throw, throwThe, MonadExceptOf.throw] at hok
  | succ n ih =>
    unfold applyPassUntilGoalSteps at hok
    cases hdone : (g.over || reachedPassUntilGoal g goal) with
    | true =>
      simp only [hdone, ↓reduceIte, Except.ok.injEq] at hok
      subst hok
      exact ⟨[], by simp, .nil g⟩
    | false =>
      have hnotover : g.over = false := by
        cases ho : g.over with
        | false => rfl
        | true => simp [ho] at hdone
      have hnotreached : reachedPassUntilGoal g goal = false := by
        cases hr : reachedPassUntilGoal g goal with
        | false => rfl
        | true => simp [hr] at hdone
      simp only [hdone, Bool.false_eq_true, ↓reduceIte] at hok
      cases hcmd : passUntilGoalCommand? g goal forceEmptyCombat with
      | none =>
        rw [hcmd] at hok
        dsimp only at hok
        cases hkind : goal.kind with
        | named _ =>
          rw [hkind] at hok
          dsimp only at hok
          cases hempty : cmds.isEmpty with
          | true => simp [hempty] at hok
          | false =>
            simp only [hempty, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
            subst hok
            exact ⟨[], by simp, .nil g⟩
        | ignore =>
          rw [hkind] at hok
          simp only [Except.ok.injEq] at hok
          subst hok
          exact ⟨[], by simp, .nil g⟩
      | some line =>
        rw [hcmd] at hok
        dsimp only at hok
        cases hstep : applyPassUntilLine g line with
        | error e =>
          rw [hstep] at hok
          dsimp only at hok
          cases hempty : cmds.isEmpty with
          | true => simp [hempty] at hok
          | false =>
            simp only [hempty, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
            subst hok
            exact ⟨[], by simp, .nil g⟩
        | ok g' =>
          rw [hstep] at hok
          obtain ⟨added, hcmds, htr⟩ := ih g' (cmds.push line) hok
          refine ⟨line :: added, ?_, .cons hnotover hnotreached hcmd hstep htr⟩
          simp only [Array.toList_push, List.append_assoc, List.singleton_append] at hcmds
          exact hcmds

theorem applyPassUntilGoalSteps_empty_trace (g : Game) (goal : PassUntilGoal)
    (fuel : Nat) (forceEmptyCombat : Bool) (res : PassUntilResult)
    (hok : applyPassUntilGoalSteps g goal fuel #[] forceEmptyCombat = .ok res) :
    PassUntilTrace goal forceEmptyCombat g res.commands.toList res.game := by
  obtain ⟨added, hcmds, htr⟩ := applyPassUntilGoalSteps_trace g goal fuel #[] forceEmptyCombat res hok
  simp only [List.nil_append] at hcmds
  rw [hcmds]
  exact htr

theorem PassUntilTrace.forall_cmd {goal : PassUntilGoal} {forceEmptyCombat : Bool}
    {g1 g2 : Game} {lines : List String}
    (htr : PassUntilTrace goal forceEmptyCombat g1 lines g2) :
    ∀ line ∈ lines, ∃ gStep gNext : Game,
      passUntilGoalCommand? gStep goal forceEmptyCombat = some line ∧
      applyPassUntilLine gStep line = .ok gNext := by
  induction htr with
  | nil _ =>
    intro _ hmem; cases hmem
  | cons _ _ hcmd hstep _ ih =>
    intro line hmem
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact ⟨_, _, hcmd, hstep⟩
    · exact ih line hrest

theorem applyPassUntilGoalSteps_cmds_sound (g : Game) (goal : PassUntilGoal)
    (fuel : Nat) (forceEmptyCombat : Bool) (res : PassUntilResult)
    (hok : applyPassUntilGoalSteps g goal fuel #[] forceEmptyCombat = .ok res) :
    ∀ line ∈ res.commands, ∃ gStep gNext : Game,
      passUntilGoalCommand? gStep goal forceEmptyCombat = some line ∧
      applyPassUntilLine gStep line = .ok gNext := by
  have htr := applyPassUntilGoalSteps_empty_trace g goal fuel forceEmptyCombat res hok
  intro line hmem
  exact htr.forall_cmd line (Array.mem_def.mp hmem)

theorem applyPassUntil_spec (g : Game) (p : PlayerId) (target : PassUntilTarget)
    (forceEmptyCombat : Bool) (res : PassUntilResult)
    (hok : applyPassUntil g p target forceEmptyCombat = .ok res) :
    let goal := passUntilGoalAt g p (.named target)
    PassUntilTrace goal forceEmptyCombat g res.commands.toList res.game ∧
      (res.game.over = false → reachedPassUntilGoal res.game goal = false →
        res.commands.isEmpty = false) := by
  unfold applyPassUntil at hok
  refine ⟨applyPassUntilGoalSteps_empty_trace g _ passUntilFuel forceEmptyCombat res hok, ?_⟩
  intro hnotover hnotreached
  exact applyPassUntilGoalSteps_named_nonempty g _ target passUntilFuel #[] forceEmptyCombat res
    rfl hok hnotover hnotreached

/-! ### 5. CLI Seat Validation (`Mtg/Demo/Cli.lean`) -/

private theorem duplicatePlayerName?_pair (a b : DemoPlayer)
    (hne : (b.name.map Char.toLower == a.name.map Char.toLower) = false) :
    duplicatePlayerName? #[a, b] = none := by
  have h0 : (0 : Nat) < #[a, b].size := by simp
  have h1 : (1 : Nat) < #[a, b].size := by simp
  have h2 : ¬((2 : Nat) < #[a, b].size) := by simp
  unfold duplicatePlayerName?
  rw [duplicatePlayerName?.go.eq_def]
  simp only [h0, ↓reduceDIte]
  rw [duplicatePlayerName?.scan.eq_def]
  simp only [h1, ↓reduceDIte]
  change (match (if (b.name.map Char.toLower == a.name.map Char.toLower) = true then some a.name
    else duplicatePlayerName?.scan #[a, b] (a.name.map Char.toLower) a.name 2) with
    | some dup => some dup
    | none => duplicatePlayerName?.go #[a, b] 1) = none
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [duplicatePlayerName?.scan.eq_def]
  simp only [h2, ↓reduceDIte]
  rw [duplicatePlayerName?.go.eq_def]
  simp only [h1, ↓reduceDIte]
  rw [duplicatePlayerName?.scan.eq_def]
  simp only [h2, ↓reduceDIte]
  rw [duplicatePlayerName?.go.eq_def]
  simp only [h2, ↓reduceDIte]

private theorem defaultDemoPlayers_no_dup :
    duplicatePlayerName? defaultDemoPlayers = none := by
  apply duplicatePlayerName?_pair
  rw [beq_eq_false_iff_ne]
  intro heq
  have hlen := congrArg String.length heq
  simp only [String.length_map] at hlen
  exact absurd hlen (by decide)

theorem playersFromFlags_ok_spec (names : Array String) (decks : Array DemoDeck)
    (players : Array DemoPlayer)
    (h : playersFromFlags names decks = .ok players) :
    2 ≤ players.size ∧ duplicatePlayerName? players = none := by
  unfold playersFromFlags at h
  cases hboth : (names.isEmpty && decks.isEmpty) with
  | true =>
    simp only [hboth, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨by decide, defaultDemoPlayers_no_dup⟩
  | false =>
    simp only [hboth, Bool.false_eq_true, ↓reduceIte] at h
    cases hsz : (names.size != decks.size) with
    | true => simp [hsz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
      have hEq : names.size = decks.size := by
        simpa [bne_eq_false_iff_eq] using hsz
      by_cases hlt : names.size < 2
      · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp only [hlt, ↓reduceIte] at h
        cases hdup : duplicatePlayerName? ((names.zip decks).map fun x => { name := x.1, deck := x.2 }) with
        | some nm => simp [hdup, throw, throwThe, MonadExceptOf.throw] at h
        | none =>
          simp only [hdup, pure, Except.pure, Except.ok.injEq] at h
          subst h
          refine ⟨?_, hdup⟩
          simp only [Array.size_map, Array.size_zip, hEq, Nat.min_self]
          omega

private theorem standardDeck_id_lower (d : Mtg.Demo.StandardDeck) :
    d.id.map Char.toLower = d.id := by
  cases d <;> exact String.toList_inj.mp (by rw [String.toList_map]; decide)

theorem parseStandardDeck_id_roundtrip (d : Mtg.Demo.StandardDeck) :
    Mtg.Demo.parseStandardDeck d.id = .ok d := by
  unfold Mtg.Demo.parseStandardDeck
  rw [standardDeck_id_lower d]
  cases d <;> rfl

theorem parseDemoDeck_standard_id_roundtrip (d : Mtg.Demo.StandardDeck) :
    parseDemoDeck d.id = .ok (.standard d) := by
  unfold parseDemoDeck parseWelcomeDeck
  rw [standardDeck_id_lower d, parseStandardDeck_id_roundtrip d]
  cases d <;> rfl

theorem standardDeck_id_not_file (d : Mtg.Demo.StandardDeck) :
    looksLikeDeckFile d.id = false := by
  unfold looksLikeDeckFile
  cases d <;> simp [Mtg.Demo.StandardDeck.id] <;> decide

/-! ### 6. Azorius Momo vs. 4c Control Matchup Strategy Contracts -/

private local instance instLawfulBEqPlayerIdDemo : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

theorem chooseAzoriusMomoAction_some_pre (g : Game) (actor : PlayerId) (a : Action)
    (h : Mtg.Demo.chooseAzoriusMomoAction g actor = some a) :
    g.over = false ∧ g.actor = some actor := by
  unfold Mtg.Demo.chooseAzoriusMomoAction at h
  cases hover : g.over with
  | true => simp [hover] at h
  | false =>
    simp only [hover, Bool.false_eq_true, ↓reduceIte] at h
    cases hact : (g.actor != some actor) with
    | true => simp [hact] at h
    | false =>
      have hEq : g.actor = some actor := by
        simp only [bne_eq_false_iff_eq] at hact
        exact hact
      exact ⟨rfl, hEq⟩

theorem chooseFourColorControlAction_some_pre (g : Game) (actor : PlayerId) (a : Action)
    (h : Mtg.Demo.chooseFourColorControlAction g actor = some a) :
    g.over = false ∧ g.actor = some actor := by
  unfold Mtg.Demo.chooseFourColorControlAction at h
  cases hover : g.over with
  | true => simp [hover] at h
  | false =>
    simp only [hover, Bool.false_eq_true, ↓reduceIte] at h
    cases hact : (g.actor != some actor) with
    | true => simp [hact] at h
    | false =>
      have hEq : g.actor = some actor := by
        simp only [bne_eq_false_iff_eq] at hact
        exact hact
      exact ⟨rfl, hEq⟩

theorem azoriusMomoVs4cControlStrategy_other_seat (momoSeat ctrlSeat actor : PlayerId) (g : Game)
    (hnm : actor ≠ momoSeat) (hnc : actor ≠ ctrlSeat) :
    Agent.chooseWith (Mtg.Demo.azoriusMomoVs4cControlStrategy momoSeat ctrlSeat) g actor =
      Agent.choose g actor := by
  apply Agent.bySeat_none_falls_back
  have h1 : (actor == momoSeat) = false := beq_eq_false_iff_ne.mpr hnm
  have h2 : (actor == ctrlSeat) = false := beq_eq_false_iff_ne.mpr hnc
  simp [h1, h2]

theorem azoriusMomoVs4cControlSeats?_size_ne_two (players : Array DemoPlayer) (seats : Array Seat)
    (h : players.size ≠ 2) :
    azoriusMomoVs4cControlSeats? players seats = none := by
  unfold azoriusMomoVs4cControlSeats?
  have hnot : ¬(players.size = 2 ∧ seats.size = 2) := fun hc => h hc.1
  simp [hnot]

theorem azoriusMomoVs4cControlSeats?_distinct (players : Array DemoPlayer) (seats : Array Seat)
    (m c : PlayerId) (h : azoriusMomoVs4cControlSeats? players seats = some (m, c)) :
    m ≠ c := by
  unfold azoriusMomoVs4cControlSeats? at h
  split at h
  · split at h <;> cases h <;> decide
  · cases h

theorem azoriusMomoVs4cControlSeats?_welcome (n0 n1 : String) (c0 c1 : Color) (s0 s1 : Seat) :
    azoriusMomoVs4cControlSeats?
      #[{ name := n0, deck := .welcome c0 }, { name := n1, deck := .welcome c1 }] #[s0, s1] =
      none := by
  rfl

theorem azoriusMomoVs4cControlSeats?_mirror_momo (n0 n1 : String) (s0 s1 : Seat) :
    azoriusMomoVs4cControlSeats?
      #[{ name := n0, deck := .standard .azoriusMomo },
        { name := n1, deck := .standard .azoriusMomoVs4cControl }] #[s0, s1] =
      none := by
  rfl

theorem azoriusMomoVs4cControlSeats?_mirror_ctrl (n0 n1 : String) (s0 s1 : Seat) :
    azoriusMomoVs4cControlSeats?
      #[{ name := n0, deck := .standard .fourColorControl },
        { name := n1, deck := .standard .fourColorControlVsAzoriusMomo }] #[s0, s1] =
      none := by
  rfl

end Mtg.Engine.Proofs.DemoAgent
