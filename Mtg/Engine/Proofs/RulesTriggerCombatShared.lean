import Mtg.Engine.Game.TriggerMatch.Patterns

/-!
# Shared Trigger-Matching, Doubling, Layer-7 & Team Proofs (`Mtg.Engine.Proofs.RulesTriggerCombatShared`)

Non-precompiled Tier-B shared proof library consolidating common infrastructure across the
behavioral keyword proof suites (`RulesBushido`, `RulesFlanking`, `RulesRampage`, `RulesProwess`,
`RulesFrenzy`, `RulesAfflict`, `RulesPoisonous`):

- `BatchEventMask.ofBatch` exact iff characterizations for `hasBlock`, `hasBecameBlocked`,
  `hasRemainedUnblocked`, `hasCast`, and `hasDamage`.
- Parametric `Game.extraTriggerCopies` theorems (non-battlefield/non-emblem exclusion, active
  `.gameRule (.extraTrigger ..)` effect addition, and singleton doubler evaluation factored through
  `extraTriggerEvOk`).
- `LayerSummary`, `Game.pumpOf`, and Layer 7c–7d `Game.snapshotPT` / `power` / `toughness`
  theorems for `.objects`-scoped `.untilEndOfTurn` P/T-modify and P/T-switch effects.
- `Game.teamMembers` invariance under player-array updates preserving `id` and `teammate`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdTCS : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdTCS : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdTCS : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

namespace Game
namespace TriggerCombatShared

/-! ### 1. `BatchEventMask` Exact Flag Characterizations -/

private def maskAddZoneSpec (m : BatchEventMask) : ZoneEvent → BatchEventMask
  | .created obj _ =>
    if obj.zone == .battlefield && !obj.phasedOut then
      { m with hasZoneEnter := true, hasCreate := true, hasZoneMove := true,
               hasAttach := m.hasAttach || obj.attachedTo.isSome }
    else m
  | .moved before after fromZ toZ verb _ _ _ _ =>
    let isEnter := fromZ != .battlefield && toZ == .battlefield
    let isAttach := isEnter && !after.phasedOut && after.attachedTo.isSome
    let isLeave := fromZ == .battlefield && toZ != .battlefield && !before.phasedOut
    let isSac := isLeave && verb == .sacrifice
    let isDraw := match fromZ, toZ, verb with | .library _, .hand _, .draw _ _ => true | _, _, _ => false
    let isDisc := match fromZ, verb with | .hand p, .discard => toZ != .hand p | _, _ => false
    let isCtr := fromZ == .stack && verb == .counter
    let isPlayLand := isEnter && verb == .playLand
    { m with
      hasZoneMove := true
      hasZoneEnter := m.hasZoneEnter || isEnter
      hasZoneLeave := m.hasZoneLeave || isLeave
      hasAttach := m.hasAttach || isAttach
      hasSacrifice := m.hasSacrifice || isSac
      hasDraw := m.hasDraw || isDraw
      hasDiscard := m.hasDiscard || isDisc
      hasCountered := m.hasCountered || isCtr
      hasPlayLand := m.hasPlayLand || isPlayLand }
  | .ceasedToExist snap =>
    if snap.zone == .battlefield && !snap.phasedOut then
      { m with hasZoneLeave := true, hasZoneMove := true }
    else m

private def maskAddPermanentSpec (m : BatchEventMask) : PermanentEvent → BatchEventMask
  | .tapped _ _ _ => { m with hasTap := true }
  | .untapped _ => { m with hasUntap := true }
  | .transformed _ _ => { m with hasTransform := true }
  | .exerted _ _ => { m with hasExert := true }
  | .connived _ _ => { m with hasConnive := true }
  | .explored .. => { m with hasExplore := true }
  | .exiledWhileActivating .. => { m with hasExiledWhileActivating := true }
  | .evolved _ _ => { m with hasEvolve := true }
  | .trained _ _ => { m with hasTrain := true }
  | .mentored _ _ _ => { m with hasMentor := true }
  | .exploited _ _ _ => { m with hasExploit := true }
  | .phasedOut _ _ => { m with hasPhaseOut := true }
  | .phasedIn _ _ => { m with hasPhaseIn := true }
  | .unattached _ _ => { m with hasUnattach := true }
  | .attached _ host (some prev) => { m with hasAttach := true, hasUnattach := m.hasUnattach || (prev != host) }
  | .attached _ _ none => { m with hasAttach := true }
  | .becamePlotted .. => { m with hasPlotted := true }
  | .designation .. => { m with hasDesignation := true }
  | .counters .. => { m with hasCounters := true }
  | .turnedFaceUp _ _ => { m with hasTurnedFaceUp := true }
  | .doorChanged .. => { m with hasDoorChange := true }
  | .mutated .. => { m with hasMutate := true }
  | _ => m

private def maskAddPlayerSpec (m : BatchEventMask) : PlayerEvent → BatchEventMask
  | .lost _ _ => { m with hasPlayerLost := true, hasPlayerAction := true }
  | .scried .. | .surveilled .. | .proliferated .. | .timeTraveled ..
  | .ringTempted .. | .manaAdded .. | .facedDilemma ..
  | .randomAction .. | .searched .. | .bent ..
  | .committedCrime .. | .becameMonarch .. | .coinFlipped ..
  | .manifestedDread .. | .schemeSetInMotion .. | .schemeAbandoned ..
  | .expended .. | .foraged .. | .collectedEvidence .. | .gaveGift ..
  | .investigated .. | .wonClash .. | .discovered .. | .finishedVoting ..
  | .planeswalked .. | .chaosEnsued .. | .rolledPlanarDie .. | .encounteredPhenomenon .. =>
    { m with hasPlayerAction := true }
  | .manaSpent .. => { m with hasManaSpent := true }
  | .dieRolled .. => { m with hasDieRoll := true }
  | _ => m

private def maskAddRuleSpec (m : BatchEventMask) : RulesEvent → BatchEventMask
  | .zone z => maskAddZoneSpec m z
  | .permanent p => maskAddPermanentSpec m p
  | .combat (.attackersDeclared _ _) => { m with hasAttack := true }
  | .combat (.remainedUnblocked _) => { m with hasRemainedUnblocked := true }
  | .combat (.blockersDeclared _ _) => { m with hasBlock := true }
  | .combat (.becameBlocked _ _ _) => { m with hasBecameBlocked := true }
  | .combat (.addedBlockers _ _ _ _ _) => { m with hasAddedBlockers := true }
  | .combat _ => m
  | .damage (.dealt _) => { m with hasDamage := true }
  | .damage (.prevented _ _ _) => { m with hasDamagePrevented := true }
  | .damage _ => m
  | .life (.gained _ _) => { m with hasLifeGain := true }
  | .life (.lost _ _ _ _) => { m with hasLifeLoss := true }
  | .cast (.spellCast _ _ _) => { m with hasCast := true, hasTarget := true }
  | .cast (.abilityActivated _ _ _ _) => { m with hasActivate := true, hasTarget := true }
  | .cast (.targeted _ _ _ _) => { m with hasTarget := true }
  | .cast _ => m
  | .player p => maskAddPlayerSpec m p
  | .turn (.stepBegan _ _) => { m with hasStep := true }
  | .turn _ => m
  | .stackObject (.resolved ..) => { m with hasStackResolve := true }
  | .stackObject (.copied ..) => { m with hasCopySpell := true }
  | .stackObject _ => m
  | .triggerQueue (.triggered ..) | .triggerQueue (.putOnStack ..) => { m with hasTriggered := true }
  | .triggerQueue _ => m
  | .continuousEffect _ | .delayedTrigger _ => m

private def maskStepSpec (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m :=
    if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then
      { m with hasCounters := true }
    else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpec m r

private theorem maskAddRuleSpec_eq_ofBatch_addRule (m : BatchEventMask) (r : RulesEvent) :
    maskAddRuleSpec m r =
      (match r with
      | .zone z =>
        match z with
        | .created obj _ =>
          if obj.zone == .battlefield && !obj.phasedOut then
            { m with hasZoneEnter := true, hasCreate := true, hasZoneMove := true,
                     hasAttach := m.hasAttach || obj.attachedTo.isSome }
          else m
        | .moved before after fromZ toZ verb _ _ _ _ =>
          let isEnter := fromZ != .battlefield && toZ == .battlefield
          let isAttach := isEnter && !after.phasedOut && after.attachedTo.isSome
          let isLeave := fromZ == .battlefield && toZ != .battlefield && !before.phasedOut
          let isSac := isLeave && verb == .sacrifice
          let isDraw := match fromZ, toZ, verb with | .library _, .hand _, .draw _ _ => true | _, _, _ => false
          let isDisc := match fromZ, verb with | .hand p, .discard => toZ != .hand p | _, _ => false
          let isCtr := fromZ == .stack && verb == .counter
          let isPlayLand := isEnter && verb == .playLand
          { m with
            hasZoneMove := true
            hasZoneEnter := m.hasZoneEnter || isEnter
            hasZoneLeave := m.hasZoneLeave || isLeave
            hasAttach := m.hasAttach || isAttach
            hasSacrifice := m.hasSacrifice || isSac
            hasDraw := m.hasDraw || isDraw
            hasDiscard := m.hasDiscard || isDisc
            hasCountered := m.hasCountered || isCtr
            hasPlayLand := m.hasPlayLand || isPlayLand }
        | .ceasedToExist snap =>
          if snap.zone == .battlefield && !snap.phasedOut then
            { m with hasZoneLeave := true, hasZoneMove := true }
          else m
      | .permanent p =>
        match p with
        | .tapped _ _ _ => { m with hasTap := true }
        | .untapped _ => { m with hasUntap := true }
        | .transformed _ _ => { m with hasTransform := true }
        | .exerted _ _ => { m with hasExert := true }
        | .connived _ _ => { m with hasConnive := true }
        | .explored .. => { m with hasExplore := true }
        | .exiledWhileActivating .. => { m with hasExiledWhileActivating := true }
        | .evolved _ _ => { m with hasEvolve := true }
        | .trained _ _ => { m with hasTrain := true }
        | .mentored _ _ _ => { m with hasMentor := true }
        | .exploited _ _ _ => { m with hasExploit := true }
        | .phasedOut _ _ => { m with hasPhaseOut := true }
        | .phasedIn _ _ => { m with hasPhaseIn := true }
        | .unattached _ _ => { m with hasUnattach := true }
        | .attached _ host (some prev) => { m with hasAttach := true, hasUnattach := m.hasUnattach || (prev != host) }
        | .attached _ _ none => { m with hasAttach := true }
        | .becamePlotted .. => { m with hasPlotted := true }
        | .designation .. => { m with hasDesignation := true }
        | .counters .. => { m with hasCounters := true }
        | .turnedFaceUp _ _ => { m with hasTurnedFaceUp := true }
        | .doorChanged .. => { m with hasDoorChange := true }
        | .mutated .. => { m with hasMutate := true }
        | _ => m
      | .combat (.attackersDeclared _ _) => { m with hasAttack := true }
      | .combat (.remainedUnblocked _) => { m with hasRemainedUnblocked := true }
      | .combat (.blockersDeclared _ _) => { m with hasBlock := true }
      | .combat (.becameBlocked _ _ _) => { m with hasBecameBlocked := true }
      | .combat (.addedBlockers _ _ _ _ _) => { m with hasAddedBlockers := true }
      | .combat _ => m
      | .damage (.dealt _) => { m with hasDamage := true }
      | .damage (.prevented _ _ _) => { m with hasDamagePrevented := true }
      | .damage _ => m
      | .life (.gained _ _) => { m with hasLifeGain := true }
      | .life (.lost _ _ _ _) => { m with hasLifeLoss := true }
      | .cast (.spellCast _ _ _) => { m with hasCast := true, hasTarget := true }
      | .cast (.abilityActivated _ _ _ _) => { m with hasActivate := true, hasTarget := true }
      | .cast (.targeted _ _ _ _) => { m with hasTarget := true }
      | .cast _ => m
      | .player (.lost _ _) => { m with hasPlayerLost := true, hasPlayerAction := true }
      | .player (.scried ..) | .player (.surveilled ..) | .player (.proliferated ..)
      | .player (.timeTraveled ..)
      | .player (.ringTempted ..) | .player (.manaAdded ..) | .player (.facedDilemma ..)
      | .player (.randomAction ..) | .player (.searched ..) | .player (.bent ..)
      | .player (.committedCrime ..) | .player (.becameMonarch ..) | .player (.coinFlipped ..)
      | .player (.manifestedDread ..) | .player (.schemeSetInMotion ..) | .player (.schemeAbandoned ..)
      | .player (.expended ..) | .player (.foraged ..) | .player (.collectedEvidence ..) | .player (.gaveGift ..)
      | .player (.investigated ..) | .player (.wonClash ..) | .player (.discovered ..)
      | .player (.finishedVoting ..) | .player (.planeswalked ..) | .player (.chaosEnsued ..)
      | .player (.rolledPlanarDie ..) | .player (.encounteredPhenomenon ..) =>
        { m with hasPlayerAction := true }
      | .player (.manaSpent ..) => { m with hasManaSpent := true }
      | .player (.dieRolled ..) => { m with hasDieRoll := true }
      | .player _ => m
      | .turn (.stepBegan _ _) => { m with hasStep := true }
      | .turn _ => m
      | .stackObject (.resolved ..) => { m with hasStackResolve := true }
      | .stackObject (.copied ..) => { m with hasCopySpell := true }
      | .stackObject _ => m
      | .triggerQueue (.triggered ..) | .triggerQueue (.putOnStack ..) => { m with hasTriggered := true }
      | .triggerQueue _ => m
      | .continuousEffect _ | .delayedTrigger _ => m) := by
  cases r with
  | zone z => cases z <;> rfl
  | permanent p =>
    cases p with
    | attached _ _ prev => cases prev <;> rfl
    | _ => rfl
  | combat c => cases c <;> rfl
  | damage d => cases d <;> rfl
  | life l => cases l <;> rfl
  | cast c => cases c <;> rfl
  | player p => cases p <;> rfl
  | turn t => cases t <;> rfl
  | stackObject s => cases s <;> rfl
  | triggerQueue t => cases t <;> rfl
  | continuousEffect _ => rfl
  | delayedTrigger _ => rfl

private theorem batchEventMask_ofBatch_eq_foldl (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpec { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  congr 1
  funext m e
  unfold maskStepSpec
  cases e.change with
  | engine _ => rfl
  | rules r =>
    dsimp only
    exact (maskAddRuleSpec_eq_ofBatch_addRule _ r).symm

private theorem iff_of_eq_false_right {b c : Bool} {P : Prop} (h : b = c) (hp : ¬P) :
    b = true ↔ c = true ∨ P :=
  ⟨fun hb => Or.inl (h ▸ hb), fun h' => h'.elim (fun hc => h ▸ hc) (fun p => absurd p hp)⟩

private theorem maskAddZoneSpec_preserves_flag (flag : BatchEventMask → Bool)
    (h1 : ∀ m a, flag { m with hasZoneEnter := true, hasCreate := true, hasZoneMove := true, hasAttach := a } = flag m)
    (h2 : ∀ m a b c d e f g h,
      flag { m with
        hasZoneMove := true
        hasZoneEnter := a
        hasZoneLeave := b
        hasAttach := c
        hasSacrifice := d
        hasDraw := e
        hasDiscard := f
        hasCountered := g
        hasPlayLand := h } = flag m)
    (h3 : ∀ m, flag { m with hasZoneLeave := true, hasZoneMove := true } = flag m)
    (m : BatchEventMask) : ∀ (z : ZoneEvent), flag (maskAddZoneSpec m z) = flag m
  | .created _ _ => by dsimp only [maskAddZoneSpec]; split <;> first | exact h1 m _ | rfl
  | .moved .. => h2 m _ _ _ _ _ _ _ _
  | .ceasedToExist _ => by dsimp only [maskAddZoneSpec]; split <;> first | exact h3 m | rfl

private theorem maskAddPermanentSpec_preserves_flag (flag : BatchEventMask → Bool)
    (h1 : ∀ m, flag { m with hasTap := true } = flag m)
    (h2 : ∀ m, flag { m with hasUntap := true } = flag m)
    (h3 : ∀ m, flag { m with hasTransform := true } = flag m)
    (h4 : ∀ m, flag { m with hasExert := true } = flag m)
    (h5 : ∀ m, flag { m with hasConnive := true } = flag m)
    (h6 : ∀ m, flag { m with hasEvolve := true } = flag m)
    (h7 : ∀ m, flag { m with hasTrain := true } = flag m)
    (h8 : ∀ m, flag { m with hasExploit := true } = flag m)
    (h9 : ∀ m, flag { m with hasPhaseOut := true } = flag m)
    (h10 : ∀ m, flag { m with hasUnattach := true } = flag m)
    (h10b : ∀ m a, flag { m with hasAttach := true, hasUnattach := a } = flag m)
    (h10c : ∀ m, flag { m with hasAttach := true } = flag m)
    (h10d : ∀ m, flag { m with hasPlotted := true } = flag m)
    (h11 : ∀ m, flag { m with hasDesignation := true } = flag m)
    (h12 : ∀ m, flag { m with hasCounters := true } = flag m)
    (h13 : ∀ m, flag { m with hasTurnedFaceUp := true } = flag m)
    (h14 : ∀ m, flag { m with hasDoorChange := true } = flag m)
    (h15 : ∀ m, flag { m with hasMutate := true } = flag m)
    (h7b : ∀ m, flag { m with hasMentor := true } = flag m)
    (h5b : ∀ m, flag { m with hasExplore := true } = flag m)
    (h5c : ∀ m, flag { m with hasExiledWhileActivating := true } = flag m)
    (h9b : ∀ m, flag { m with hasPhaseIn := true } = flag m)
    (m : BatchEventMask) (p : PermanentEvent) :
    flag (maskAddPermanentSpec m p) = flag m := by
  cases p with
  | tapped _ _ _ => exact h1 m
  | untapped _ => exact h2 m
  | transformed _ _ => exact h3 m
  | exerted _ _ => exact h4 m
  | connived _ _ => exact h5 m
  | explored _ _ _ => exact h5b m
  | exiledWhileActivating _ _ _ _ => exact h5c m
  | evolved _ _ => exact h6 m
  | trained _ _ => exact h7 m
  | mentored _ _ _ => exact h7b m
  | exploited _ _ _ => exact h8 m
  | phasedOut _ _ => exact h9 m
  | phasedIn _ _ => exact h9b m
  | unattached _ _ => exact h10 m
  | attached _ _ prev =>
    cases prev with
    | none => exact h10c m
    | some _ => exact h10b m _
  | becamePlotted _ _ => exact h10d m
  | designation _ _ _ => exact h11 m
  | counters _ _ _ _ => exact h12 m
  | turnedFaceUp _ _ => exact h13 m
  | doorChanged _ _ _ _ _ => exact h14 m
  | mutated _ _ => exact h15 m
  | _ => rfl

private theorem maskAddPlayerSpec_preserves_flag (flag : BatchEventMask → Bool)
    (h1 : ∀ m, flag { m with hasPlayerLost := true, hasPlayerAction := true } = flag m)
    (h2 : ∀ m, flag { m with hasPlayerAction := true } = flag m)
    (h3 : ∀ m, flag { m with hasManaSpent := true } = flag m)
    (h4 : ∀ m, flag { m with hasDieRoll := true } = flag m)
    (m : BatchEventMask) (p : PlayerEvent) :
    flag (maskAddPlayerSpec m p) = flag m := by
  cases p <;> first | exact h1 m | exact h2 m | exact h3 m | exact h4 m | rfl

private theorem batchEventMask_ofBatch_flag_iff (flag : BatchEventMask → Bool)
    (P : RulesEvent → Prop) (hcl : Bool)
    (hinit : flag { hasControlLost := hcl } = false)
    (hcnt : ∀ m, flag { m with hasCounters := true } = flag m)
    (hrule : ∀ m r, flag (maskAddRuleSpec m r) = true ↔ flag m = true ∨ P r)
    (batch : Array GameEvent) :
    flag (BatchEventMask.ofBatch batch hcl) = true ↔
      ∃ e ∈ batch, ∃ r, e.change = .rules r ∧ P r := by
  rw [batchEventMask_ofBatch_eq_foldl]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      flag (xs.foldl maskStepSpec m) = true ↔
        flag m = true ∨ ∃ e ∈ xs, ∃ r, e.change = .rules r ∧ P r by
    have h := this batch.toList { hasControlLost := hcl }
    rw [hinit] at h
    simpa [Array.mem_toList_iff] using h
  intro xs
  induction xs with
  | nil => intro m; simp
  | cons e rest ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih]
    have hstep : flag (maskStepSpec m e) = true ↔
        flag m = true ∨ ∃ r, e.change = .rules r ∧ P r := by
      unfold maskStepSpec
      have hm : flag (if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then
          { m with hasCounters := true } else m) = flag m := by
        split
        · exact hcnt m
        · rfl
      cases hch : e.change with
      | engine _ =>
        dsimp only
        rw [hm]
        exact ⟨Or.inl, fun h => h.elim id (fun ⟨_, h, _⟩ => nomatch h)⟩
      | rules r =>
        dsimp only
        rw [hrule, hm]
        constructor
        · rintro (h | hp)
          · exact Or.inl h
          · exact Or.inr ⟨r, rfl, hp⟩
        · rintro (h | ⟨r', hr', hp⟩)
          · exact Or.inl h
          · cases hr'; exact Or.inr hp
    rw [hstep]
    constructor
    · rintro ((hm | ⟨r, hr, hp⟩) | ⟨e', he', r, hr, hp⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨e, List.mem_cons_self, r, hr, hp⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', r, hr, hp⟩
    · rintro (hm | ⟨e', he', r, hr, hp⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp he' with rfl | hmem'
        · exact Or.inl (Or.inr ⟨r, hr, hp⟩)
        · exact Or.inr ⟨e', hmem', r, hr, hp⟩

theorem batchEventMask_ofBatch_hasBlock_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasBlock = true ↔
      ∃ e ∈ batch, ∃ p decls, e.change = .rules (.combat (.blockersDeclared p decls)) := by
  have h := batchEventMask_ofBatch_flag_iff (·.hasBlock)
    (fun r => ∃ p decls, r = .combat (.blockersDeclared p decls)) hcl rfl (fun _ => rfl)
    (fun m r => by
      cases r with
      | zone z =>
        exact iff_of_eq_false_right (maskAddZoneSpec_preserves_flag (·.hasBlock) (fun _ _ => rfl)
          (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ => rfl) m z) (by rintro ⟨_, _, h⟩; cases h)
      | permanent p =>
        exact iff_of_eq_false_right (maskAddPermanentSpec_preserves_flag (·.hasBlock)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, _, h⟩; cases h)
      | player p =>
        exact iff_of_eq_false_right (maskAddPlayerSpec_preserves_flag (·.hasBlock)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, _, h⟩; cases h)
      | combat c =>
        cases c with
        | blockersDeclared p decls => exact ⟨fun _ => Or.inr ⟨p, decls, rfl⟩, fun _ => rfl⟩
        | _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | damage d => cases d <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | life l => cases l <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | cast c => cases c <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | turn t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | stackObject s => cases s <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | triggerQueue t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | continuousEffect _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | delayedTrigger _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)) batch
  rw [h]
  constructor
  · rintro ⟨e, he, _, hch, p, decls, rfl⟩; exact ⟨e, he, p, decls, hch⟩
  · rintro ⟨e, he, p, decls, hch⟩; exact ⟨e, he, _, hch, p, decls, rfl⟩

theorem batchEventMask_ofBatch_hasBecameBlocked_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasBecameBlocked = true ↔
      ∃ e ∈ batch, ∃ eo blks blkSnaps, e.change = .rules (.combat (.becameBlocked eo blks blkSnaps)) := by
  have h := batchEventMask_ofBatch_flag_iff (·.hasBecameBlocked)
    (fun r => ∃ eo blks blkSnaps, r = .combat (.becameBlocked eo blks blkSnaps)) hcl rfl (fun _ => rfl)
    (fun m r => by
      cases r with
      | zone z =>
        exact iff_of_eq_false_right (maskAddZoneSpec_preserves_flag (·.hasBecameBlocked) (fun _ _ => rfl)
          (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ => rfl) m z) (by rintro ⟨_, _, _, h⟩; cases h)
      | permanent p =>
        exact iff_of_eq_false_right (maskAddPermanentSpec_preserves_flag (·.hasBecameBlocked)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, _, _, h⟩; cases h)
      | player p =>
        exact iff_of_eq_false_right (maskAddPlayerSpec_preserves_flag (·.hasBecameBlocked)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, _, _, h⟩; cases h)
      | combat c =>
        cases c with
        | becameBlocked eo blks blkSnaps => exact ⟨fun _ => Or.inr ⟨eo, blks, blkSnaps, rfl⟩, fun _ => rfl⟩
        | _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | damage d => cases d <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | life l => cases l <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | cast c => cases c <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | turn t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | stackObject s => cases s <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | triggerQueue t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | continuousEffect _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | delayedTrigger _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)) batch
  rw [h]
  constructor
  · rintro ⟨e, he, _, hch, eo, blks, blkSnaps, rfl⟩; exact ⟨e, he, eo, blks, blkSnaps, hch⟩
  · rintro ⟨e, he, eo, blks, blkSnaps, hch⟩; exact ⟨e, he, _, hch, eo, blks, blkSnaps, rfl⟩

theorem batchEventMask_ofBatch_hasRemainedUnblocked_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasRemainedUnblocked = true ↔
      ∃ e ∈ batch, ∃ eo, e.change = .rules (.combat (.remainedUnblocked eo)) := by
  have h := batchEventMask_ofBatch_flag_iff (·.hasRemainedUnblocked)
    (fun r => ∃ eo, r = .combat (.remainedUnblocked eo)) hcl rfl (fun _ => rfl)
    (fun m r => by
      cases r with
      | zone z =>
        exact iff_of_eq_false_right (maskAddZoneSpec_preserves_flag (·.hasRemainedUnblocked) (fun _ _ => rfl)
          (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ => rfl) m z) (by rintro ⟨_, h⟩; cases h)
      | permanent p =>
        exact iff_of_eq_false_right (maskAddPermanentSpec_preserves_flag (·.hasRemainedUnblocked)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, h⟩; cases h)
      | player p =>
        exact iff_of_eq_false_right (maskAddPlayerSpec_preserves_flag (·.hasRemainedUnblocked)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, h⟩; cases h)
      | combat c =>
        cases c with
        | remainedUnblocked eo => exact ⟨fun _ => Or.inr ⟨eo, rfl⟩, fun _ => rfl⟩
        | _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | damage d => cases d <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | life l => cases l <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | cast c => cases c <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | turn t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | stackObject s => cases s <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | triggerQueue t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | continuousEffect _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | delayedTrigger _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)) batch
  rw [h]
  constructor
  · rintro ⟨e, he, _, hch, eo, rfl⟩; exact ⟨e, he, eo, hch⟩
  · rintro ⟨e, he, eo, hch⟩; exact ⟨e, he, _, hch, eo, rfl⟩

theorem batchEventMask_ofBatch_hasCast_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasCast = true ↔
      ∃ e ∈ batch, ∃ eo p fz, e.change = .rules (.cast (.spellCast eo p fz)) := by
  have h := batchEventMask_ofBatch_flag_iff (·.hasCast)
    (fun r => ∃ eo p fz, r = .cast (.spellCast eo p fz)) hcl rfl (fun _ => rfl)
    (fun m r => by
      cases r with
      | zone z =>
        exact iff_of_eq_false_right (maskAddZoneSpec_preserves_flag (·.hasCast) (fun _ _ => rfl)
          (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ => rfl) m z) (by rintro ⟨_, _, _, h⟩; cases h)
      | permanent p =>
        exact iff_of_eq_false_right (maskAddPermanentSpec_preserves_flag (·.hasCast)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, _, _, h⟩; cases h)
      | player p =>
        exact iff_of_eq_false_right (maskAddPlayerSpec_preserves_flag (·.hasCast)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, _, _, h⟩; cases h)
      | combat c => cases c <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | damage d => cases d <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | life l => cases l <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | cast c =>
        cases c with
        | spellCast eo p fz => exact ⟨fun _ => Or.inr ⟨eo, p, fz, rfl⟩, fun _ => rfl⟩
        | _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | turn t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | stackObject s => cases s <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | triggerQueue t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | continuousEffect _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)
      | delayedTrigger _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, _, h⟩; cases h)) batch
  rw [h]
  constructor
  · rintro ⟨e, he, _, hch, eo, p, fz, rfl⟩; exact ⟨e, he, eo, p, fz, hch⟩
  · rintro ⟨e, he, eo, p, fz, hch⟩; exact ⟨e, he, _, hch, eo, p, fz, rfl⟩

theorem batchEventMask_ofBatch_hasDamage_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasDamage = true ↔
      ∃ e ∈ batch, ∃ pkts, e.change = .rules (.damage (.dealt pkts)) := by
  have h := batchEventMask_ofBatch_flag_iff (·.hasDamage)
    (fun r => ∃ pkts, r = .damage (.dealt pkts)) hcl rfl (fun _ => rfl)
    (fun m r => by
      cases r with
      | zone z =>
        exact iff_of_eq_false_right (maskAddZoneSpec_preserves_flag (·.hasDamage) (fun _ _ => rfl)
          (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ => rfl) m z) (by rintro ⟨_, h⟩; cases h)
      | permanent p =>
        exact iff_of_eq_false_right (maskAddPermanentSpec_preserves_flag (·.hasDamage)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, h⟩; cases h)
      | player p =>
        exact iff_of_eq_false_right (maskAddPlayerSpec_preserves_flag (·.hasDamage)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, h⟩; cases h)
      | combat c => cases c <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | damage d =>
        cases d with
        | dealt pkts => exact ⟨fun _ => Or.inr ⟨pkts, rfl⟩, fun _ => rfl⟩
        | _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | life l => cases l <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | cast c => cases c <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | turn t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | stackObject s => cases s <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | triggerQueue t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | continuousEffect _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)
      | delayedTrigger _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, h⟩; cases h)) batch
  rw [h]
  constructor
  · rintro ⟨e, he, _, hch, pkts, rfl⟩; exact ⟨e, he, pkts, hch⟩
  · rintro ⟨e, he, pkts, hch⟩; exact ⟨e, he, _, hch, pkts, rfl⟩

theorem batchEventMask_ofBatch_hasAttack_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasAttack = true ↔
      ∃ e ∈ batch, ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) := by
  have h := batchEventMask_ofBatch_flag_iff (·.hasAttack)
    (fun r => ∃ p decls, r = .combat (.attackersDeclared p decls)) hcl rfl (fun _ => rfl)
    (fun m r => by
      cases r with
      | zone z =>
        exact iff_of_eq_false_right (maskAddZoneSpec_preserves_flag (·.hasAttack) (fun _ _ => rfl)
          (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ => rfl) m z) (by rintro ⟨_, _, h⟩; cases h)
      | permanent p =>
        exact iff_of_eq_false_right (maskAddPermanentSpec_preserves_flag (·.hasAttack)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, _, h⟩; cases h)
      | player p =>
        exact iff_of_eq_false_right (maskAddPlayerSpec_preserves_flag (·.hasAttack)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, _, h⟩; cases h)
      | combat c =>
        cases c with
        | attackersDeclared p decls => exact ⟨fun _ => Or.inr ⟨p, decls, rfl⟩, fun _ => rfl⟩
        | _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | damage d => cases d <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | life l => cases l <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | cast c => cases c <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | turn t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | stackObject s => cases s <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | triggerQueue t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | continuousEffect _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | delayedTrigger _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)) batch
  rw [h]
  constructor
  · rintro ⟨e, he, _, hch, p, decls, rfl⟩; exact ⟨e, he, p, decls, hch⟩
  · rintro ⟨e, he, p, decls, hch⟩; exact ⟨e, he, _, hch, p, decls, rfl⟩

theorem batchEventMask_ofBatch_hasTrain_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasTrain = true ↔
      ∃ e ∈ batch, ∃ eo ctrl, e.change = .rules (.permanent (.trained eo ctrl)) := by
  have h := batchEventMask_ofBatch_flag_iff (·.hasTrain)
    (fun r => ∃ eo ctrl, r = .permanent (.trained eo ctrl)) hcl rfl (fun _ => rfl)
    (fun m r => by
      cases r with
      | zone z =>
        exact iff_of_eq_false_right (maskAddZoneSpec_preserves_flag (·.hasTrain) (fun _ _ => rfl)
          (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ => rfl) m z) (by rintro ⟨_, _, h⟩; cases h)
      | permanent p =>
        cases p with
        | trained eo ctrl => exact ⟨fun _ => Or.inr ⟨eo, ctrl, rfl⟩, fun _ => rfl⟩
        | attached _ _ prev =>
          cases prev <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
        | _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | player p =>
        exact iff_of_eq_false_right (maskAddPlayerSpec_preserves_flag (·.hasTrain)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m p) (by rintro ⟨_, _, h⟩; cases h)
      | combat c => cases c <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | damage d => cases d <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | life l => cases l <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | cast c => cases c <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | turn t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | stackObject s => cases s <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | triggerQueue t => cases t <;> exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | continuousEffect _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)
      | delayedTrigger _ => exact iff_of_eq_false_right rfl (by rintro ⟨_, _, h⟩; cases h)) batch
  rw [h]
  constructor
  · rintro ⟨e, he, _, hch, eo, ctrl, rfl⟩; exact ⟨e, he, eo, ctrl, hch⟩
  · rintro ⟨e, he, eo, ctrl, hch⟩; exact ⟨e, he, _, hch, eo, ctrl, rfl⟩

/-! ### 2. Parametric `extraTriggerCopies` Lemmas -/

theorem extraTriggerCopies_nonBattlefield_nonEmblem (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 := by
  unfold extraTriggerCopies
  simp only [hnotBf, hnotEmb, hnotSpell, Bool.not_false, Bool.and_self, ↓reduceIte]

theorem activeEffects_extraTrigger_zero (g : Game) (source : GameObject)
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.activeEffects.foldl (fun acc x =>
      match x.2 with
      | .gameRule (.extraTrigger oid ex) d =>
        if oid == source.id && g.durationActive d then acc + ex else acc
      | _ => acc) 0 = 0 := by
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List (EffectId × ContinuousEffect)),
      (∀ p ∈ xs, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) →
      xs.foldl (fun acc x =>
        match x.2 with
        | .gameRule (.extraTrigger oid ex) d =>
          if oid == source.id && g.durationActive d then acc + ex else acc
        | _ => acc) 0 = 0 by
    exact this g.activeEffects.toList (fun p hp => hnoEff p (Array.mem_toList_iff.mp hp))
  intro xs hxs
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    have hp := hxs p List.mem_cons_self
    have hstep :
        (match p.2 with
         | .gameRule (.extraTrigger oid ex) d =>
           if oid == source.id && g.durationActive d then 0 + ex else 0
         | _ => 0) = 0 := by
      cases h2 : p.2 with
      | gameRule r d =>
        cases r with
        | extraTrigger oid ex => exact absurd h2 (hp oid ex d)
        | _ => rfl
      | _ => rfl
    rw [hstep]
    exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))

/-- Event-pattern filter matching the inner `evOk` test of `Game.extraTriggerCopies`. -/
def extraTriggerEvOk (g : Game) (o : GameObject) (controller : PlayerId)
    (evPat? : Option EventPattern) (causeEv? : Option GameEvent)
    (matchedPat? : Option TriggerPattern) : Bool :=
  match evPat?, causeEv? with
  | none, _ => true
  | some _, none => false
  | some pat, some ev =>
    match pat, ev.change with
    | .gainedLife minAmt, .rules (.life (.gained _ amt)) => amt ≥ minAmt
    | .lostLife minAmt, .rules (.life (.lost _ amt _ _)) => amt ≥ minAmt
    | .permanentEntered pred _, .rules (.zone (.moved _ after fromZ .battlefield ..)) =>
      fromZ != .battlefield && !after.phasedOut &&
        g.evalStaticPredFull o controller (lkiEventObjectAsGameObject after) pred
    | .permanentEntered pred _, .rules (.zone (.created obj _)) =>
      obj.zone == .battlefield && !obj.phasedOut &&
        g.evalStaticPredFull o controller (lkiEventObjectAsGameObject obj) pred
    | .permanentDied pred _, .rules (.zone (.moved before _ .battlefield (.graveyard _) ..)) =>
      let patOk :=
        match matchedPat? with
        | none | some (.zoneChange ..) => true
        | _ => false
      patOk && !before.phasedOut &&
        g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
    | .permanentLeftBattlefield pred, .rules (.zone (.moved before _ .battlefield toZ ..)) =>
      toZ != .battlefield && !before.phasedOut &&
        g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
    | .permanentEnteredOrLeft pred, .rules (.zone (.moved _ after fromZ .battlefield ..)) =>
      let patOk :=
        match matchedPat? with
        | none | some (.zoneChange ..) | some .entersViaEscapeReplacement => true
        | _ => false
      patOk && fromZ != .battlefield && !after.phasedOut &&
        g.evalStaticPredFull o controller (lkiEventObjectAsGameObject after) pred
    | .permanentEnteredOrLeft pred, .rules (.zone (.created obj _)) =>
      let patOk :=
        match matchedPat? with
        | none | some (.zoneChange ..) => true
        | _ => false
      patOk && obj.zone == .battlefield && !obj.phasedOut &&
        g.evalStaticPredFull o controller (lkiEventObjectAsGameObject obj) pred
    | .permanentEnteredOrLeft pred, .rules (.zone (.moved before _ .battlefield toZ ..)) =>
      let patOk :=
        match matchedPat? with
        | none | some (.zoneChange ..) => true
        | _ => false
      patOk && toZ != .battlefield && !before.phasedOut &&
        g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
    | .permanentReturnedToHand pred intoMatchingHand, .rules (.zone (.moved before _ .battlefield (.hand handOwner) ..)) =>
      !before.phasedOut &&
        (!intoMatchingHand || handOwner == controller) &&
        g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
    | .castSpell pred, .rules (.cast (.spellCast eo _ _)) =>
      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred
    | .castOrCopySpell pred, .rules (.cast (.spellCast eo casterP _)) =>
      casterP == controller && g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred
    | .castOrCopySpell pred, .rules (.stackObject (.copied _ copy copier)) =>
      copier == controller && g.evalStaticPredFull o controller (lkiEventObjectAsGameObject copy) pred
    | .drewCard _, .rules (.zone (.moved _ _ (.library _) (.hand _) (.draw _) ..)) => true
    | .discardedCard pred, .rules (.zone (.moved before _ (.hand _) _ .discard ..)) =>
      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
    | .milledCard _, .rules (.zone (.moved _ _ (.library _) _ .mill ..)) => true
    | .proliferated, .rules (.player (.proliferated ..)) => true
    | .facedDilemma _, .rules (.player (.facedDilemma _)) => true
    | .attackedWith pred _, .rules (.combat (.attackersDeclared _ decls)) =>
      decls.any (fun (eo, _) => g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred)
    | .dealtDamage combatOnly noncombatOnly minAmt srcPred? toPlayerOnly, .rules (.damage (.dealt pkts)) =>
      let patOk :=
        match matchedPat? with
        | none | some (.damageDealt ..) => true
        | _ => false
      patOk && pkts.any fun pkt =>
        pkt.amount ≥ minAmt && (!combatOnly || pkt.combat) && (!noncombatOnly || !pkt.combat) &&
          (!toPlayerOnly || match pkt.recipient with | .player _ => true | _ => false) &&
          srcPred?.all (fun sp => g.evalStaticPredFull o controller (lkiEventObjectAsGameObject pkt.source) sp)
    | .permanentDealtDamage pred, .rules (.damage (.dealt pkts)) =>
      let patOk :=
        match matchedPat? with
        | none | some (.damageDealt ..) => true
        | _ => false
      patOk && pkts.any fun pkt =>
        pkt.amount > 0 &&
          match pkt.recipient with
          | .permanent eo => g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred
          | _ => false
    | .turnedFaceUp pred, .rules (.permanent (.turnedFaceUp eo _)) =>
      let patOk :=
        match matchedPat? with
        | none | some (.turnedFaceUp ..) => true
        | _ => false
      patOk && !eo.phasedOut &&
        g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred
    | _, _ => false

private theorem foldl_singleton_array {α β : Type} (f : β → α → β) (init : β) (a : α) :
    (#[a] : Array α).foldl f init = f init a := rfl

theorem extraTriggerCopies_singleton_doubler_eq (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (evPat? : Option EventPattern) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra evPat? incEmb))]) :
    let srcIsEmblem := source.zone == .command && (g.baseCard source).types.isEmpty
    let scopeOk :=
      if srcIsEmblem then incEmb && source.owner == controller
      else g.matchesStaticScopeFull doubler controller source sc
    g.extraTriggerCopies controller source causeEv? matchedPat? =
      (if extraTriggerEvOk g doubler controller evPat? causeEv? matchedPat? && scopeOk then extra else 0) +
      g.activeEffects.foldl (fun acc (_, eff) =>
        match eff with
        | .gameRule (.extraTrigger oid ex) d =>
          if oid == source.id && g.durationActive d then acc + ex else acc
        | _ => acc) 0 := by
  unfold extraTriggerCopies
  have hnotStack : (source.zone == .stack) = false := by
    cases hz : source.zone <;> simp only [GameObject.isOnBattlefield, hz, Bool.and_eq_true] at hsrcBf <;>
      first | rfl | exact Bool.noConfusion hsrcBf.1
  simp only [hsrcBf, hnotStack, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hperms]
  rw [foldl_singleton_array]
  rw [hstat, foldl_singleton_array]
  simp only [↓reduceIte, RuleModification.flatten]
  rw [foldl_singleton_array]
  simp only [Nat.zero_add]
  rfl

theorem extraTriggerCopies_singleton_doubler_evFalse_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (evPat? : Option EventPattern) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra evPat? incEmb))])
    (hevFalse : extraTriggerEvOk g doubler controller evPat? causeEv? matchedPat? = false)
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 := by
  rw [extraTriggerCopies_singleton_doubler_eq g controller source doubler causeEv? matchedPat?
    sc extra evPat? incEmb hsrcBf hperms hstat]
  simp only [hevFalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  exact activeEffects_extraTrigger_zero g source hnoEff

theorem extraTriggerCopies_singleton_doubler_evTrue_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (evPat? : Option EventPattern) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra evPat? incEmb))])
    (hevTrue : extraTriggerEvOk g doubler controller evPat? causeEv? matchedPat? = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source causeEv? matchedPat? ≥ extra := by
  rw [extraTriggerCopies_singleton_doubler_eq g controller source doubler causeEv? matchedPat?
    sc extra evPat? incEmb hsrcBf hperms hstat]
  simp only [hevTrue, hnotEmb, Bool.false_eq_true, ↓reduceIte, hscope, Bool.and_self]
  exact Nat.le_add_right _ _

theorem extraTriggerCopies_unfilteredDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source causeEv? matchedPat? ≥ extra :=
  extraTriggerCopies_singleton_doubler_evTrue_adds g controller source doubler causeEv? matchedPat?
    sc extra none incEmb hsrcBf hnotEmb hperms hstat rfl hscope

theorem extraTriggerCopies_activeEffect_adds (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source causeEv? matchedPat? ≥ extra := by
  have hge :
      g.activeEffects.foldl (fun acc (_, eff) =>
        match eff with
        | .gameRule (.extraTrigger oid ex) d' =>
          if oid == source.id && g.durationActive d' then acc + ex else acc
        | _ => acc) 0 ≥ extra := by
    rw [← Array.foldl_toList]
    have hmem : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈
        g.activeEffects.toList := Array.mem_toList_iff.mpr heff
    have hstepMono : ∀ (p : EffectId × ContinuousEffect) (acc : Nat),
        (match p.2 with
         | .gameRule (.extraTrigger oid ex) d' =>
           if oid == source.id && g.durationActive d' then acc + ex else acc
         | _ => acc) ≥ acc := fun p acc => by
      cases p.2 with
      | gameRule r d' =>
        cases r with
        | extraTrigger oid ex =>
          dsimp only
          split
          · exact Nat.le_add_right acc ex
          · exact Nat.le_refl acc
        | _ => exact Nat.le_refl acc
      | _ => exact Nat.le_refl acc
    have hmono : ∀ (xs : List (EffectId × ContinuousEffect)) (acc : Nat),
        xs.foldl (fun a (_, eff) =>
          match eff with
          | .gameRule (.extraTrigger oid ex) d' =>
            if oid == source.id && g.durationActive d' then a + ex else a
          | _ => a) acc ≥ acc := by
      intro xs
      induction xs with
      | nil => intro acc; exact Nat.le_refl _
      | cons p rest ih =>
        intro acc
        simp only [List.foldl_cons]
        exact Nat.le_trans (hstepMono p acc) (ih _)
    suffices haux : ∀ (xs : List (EffectId × ContinuousEffect)) (acc : Nat),
        (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ xs →
        xs.foldl (fun a (_, eff) =>
          match eff with
          | .gameRule (.extraTrigger oid ex) d' =>
            if oid == source.id && g.durationActive d' then a + ex else a
          | _ => a) acc ≥ acc + extra by
      have h0 := haux g.activeEffects.toList 0 hmem
      rw [Nat.zero_add] at h0
      exact h0
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons p rest ih =>
      intro acc hy
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hy with rfl | hrest
      · simp only [beq_self_eq_true, hdur, Bool.and_self, ↓reduceIte]
        exact hmono rest (acc + extra)
      · exact Nat.le_trans (Nat.add_le_add_right (hstepMono p acc) extra) (ih _ hrest)
  have hgeSum : g.extraTriggerCopies controller source causeEv? matchedPat? ≥
      g.activeEffects.foldl (fun acc (_, eff) =>
        match eff with
        | .gameRule (.extraTrigger oid ex) d' =>
          if oid == source.id && g.durationActive d' then acc + ex else acc
        | _ => acc) 0 := by
    unfold extraTriggerCopies
    simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_add_left _ _
  exact Nat.le_trans hge hgeSum

theorem extraTriggerEvOk_attackedWith_blockersDeclared (g : Game) (o : GameObject)
    (controller : PlayerId) (pred : ObjectPred) (minCount : Nat) (thisCombatOnly : Bool)
    (turn : Nat) (p : PlayerId) (decls : Array (EventObject × ObjectId))
    (cause : Option EventCause) (matchedPat? : Option TriggerPattern) :
    extraTriggerEvOk g o controller (some (.attackedWith pred minCount thisCombatOnly))
      (some (GameEvent.blockersDeclared turn p decls cause)) matchedPat? = false := by
  unfold extraTriggerEvOk GameEvent.blockersDeclared; dsimp only [GameEvent.change]
  cases thisCombatOnly <;> rfl

theorem extraTriggerEvOk_attackedWith_becameBlocked (g : Game) (o : GameObject)
    (controller : PlayerId) (pred : ObjectPred) (minCount : Nat) (thisCombatOnly : Bool)
    (turn : Nat) (eo : EventObject) (blockers : Array ObjectId)
    (cause : Option EventCause) (matchedPat? : Option TriggerPattern) :
    extraTriggerEvOk g o controller (some (.attackedWith pred minCount thisCombatOnly))
      (some (GameEvent.becameBlocked turn eo blockers cause)) matchedPat? = false := by
  unfold extraTriggerEvOk GameEvent.becameBlocked; dsimp only [GameEvent.change]
  cases thisCombatOnly <;> rfl

theorem extraTriggerEvOk_attackedWith_remainedUnblocked (g : Game) (o : GameObject)
    (controller : PlayerId) (pred : ObjectPred) (minCount : Nat) (thisCombatOnly : Bool)
    (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (matchedPat? : Option TriggerPattern) :
    extraTriggerEvOk g o controller (some (.attackedWith pred minCount thisCombatOnly))
      (some (GameEvent.remainedUnblocked turn eo cause)) matchedPat? = false := by
  unfold extraTriggerEvOk GameEvent.remainedUnblocked; dsimp only [GameEvent.change]
  cases thisCombatOnly <;> rfl

theorem extraTriggerEvOk_attackedWith_spellCast (g : Game) (o : GameObject)
    (controller : PlayerId) (pred : ObjectPred) (minCount : Nat) (thisCombatOnly : Bool)
    (turn : Nat) (caster : PlayerId) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (matchedPat? : Option TriggerPattern) :
    extraTriggerEvOk g o controller (some (.attackedWith pred minCount thisCombatOnly))
      (some (GameEvent.spellCast turn caster eo fromZ cause)) matchedPat? = false := by
  unfold extraTriggerEvOk GameEvent.spellCast; dsimp only [GameEvent.change]
  cases thisCombatOnly <;> rfl

theorem extraTriggerEvOk_dealtDamage_spellCast (g : Game) (o : GameObject)
    (controller : PlayerId) (combatOnly noncombatOnly : Bool) (minAmt : Nat)
    (srcPred? : Option ObjectPred) (turn : Nat) (caster : PlayerId) (eo : EventObject)
    (fromZ : Zone) (cause : Option EventCause) (matchedPat? : Option TriggerPattern) :
    extraTriggerEvOk g o controller (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?))
      (some (GameEvent.spellCast turn caster eo fromZ cause)) matchedPat? = false := rfl

theorem extraTriggerEvOk_attackedWith_damagedPlayer (g : Game) (o : GameObject)
    (controller : PlayerId) (pred : ObjectPred) (minCount : Nat) (thisCombatOnly : Bool)
    (turn : Nat) (srcEo : EventObject) (d : PlayerId) (amt : Nat) (combat : Bool)
    (cause : EventCause) (matchedPat? : Option TriggerPattern) :
    extraTriggerEvOk g o controller (some (.attackedWith pred minCount thisCombatOnly))
      (some (GameEvent.damagedPlayer turn srcEo d amt combat cause)) matchedPat? = false := by
  unfold extraTriggerEvOk GameEvent.damagedPlayer; dsimp only [GameEvent.change]
  cases thisCombatOnly <;> rfl

theorem extraTriggerEvOk_dealtDamage_noncombat_damagedPlayer_combat (g : Game) (o : GameObject)
    (controller : PlayerId) (minAmt : Nat) (srcPred? : Option ObjectPred)
    (turn : Nat) (srcEo : EventObject) (d : PlayerId) (amt : Nat)
    (cause : EventCause) (matchedPat? : Option TriggerPattern) :
    extraTriggerEvOk g o controller (some (.dealtDamage false true minAmt srcPred?))
      (some (GameEvent.damagedPlayer turn srcEo d amt true cause)) matchedPat? = false := by
  unfold extraTriggerEvOk GameEvent.damagedPlayer
  dsimp only [GameEvent.change]
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.not_true, Bool.or_self, Bool.and_false,
    Bool.false_and]

theorem extraTriggerEvOk_dealtDamage_combat_damagedPlayer_combat (g : Game) (o : GameObject)
    (controller : PlayerId) (minAmt : Nat) (srcPred? : Option ObjectPred)
    (turn : Nat) (srcEo : EventObject) (d : PlayerId) (amt : Nat)
    (cause : EventCause) (matchedPat? : Option TriggerPattern)
    (hamt : amt ≥ minAmt)
    (hsrcPred : srcPred?.all (fun sp =>
      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject srcEo) sp) = true)
    (hpat : (match matchedPat? with | none | some (.damageDealt ..) => true | _ => false) = true := by rfl) :
    extraTriggerEvOk g o controller (some (.dealtDamage true false minAmt srcPred?))
      (some (GameEvent.damagedPlayer turn srcEo d amt true cause)) matchedPat? = true := by
  unfold extraTriggerEvOk GameEvent.damagedPlayer
  dsimp only [GameEvent.change]
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true hamt, Bool.not_true,
    Bool.false_or, Bool.not_false, Bool.true_or, Bool.true_and, hsrcPred, hpat]

theorem extraTriggerEvOk_castSpell (g : Game) (o : GameObject)
    (controller caster : PlayerId) (pred : ObjectPred)
    (turn : Nat) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (matchedPat? : Option TriggerPattern)
    (hpred : g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred = true) :
    extraTriggerEvOk g o controller (some (.castSpell pred))
      (some (GameEvent.spellCast turn caster eo fromZ cause)) matchedPat? = true := hpred

theorem extraTriggerEvOk_castOrCopySpell_cast (g : Game) (o : GameObject)
    (controller : PlayerId) (pred : ObjectPred)
    (turn : Nat) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (matchedPat? : Option TriggerPattern)
    (hpred : g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred = true) :
    extraTriggerEvOk g o controller (some (.castOrCopySpell pred))
      (some (GameEvent.spellCast turn controller eo fromZ cause)) matchedPat? = true := by
  unfold extraTriggerEvOk GameEvent.spellCast
  dsimp only [GameEvent.change]
  simp only [beq_self_eq_true, hpred, Bool.and_self]

theorem extraTriggerEvOk_attackedWith_attackersDeclared (g : Game) (o : GameObject)
    (controller : PlayerId) (pred : ObjectPred) (minCount : Nat)
    (turn : Nat) (p : PlayerId) (decls : Array (EventObject × AttackTarget))
    (cause : Option EventCause) (matchedPat? : Option TriggerPattern)
    (hatkMatch : decls.any (fun (eo, _) =>
      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred) = true) :
    extraTriggerEvOk g o controller (some (.attackedWith pred minCount false))
      (some (GameEvent.attackersDeclared turn p decls cause)) matchedPat? = true := hatkMatch

theorem extraTriggerEvOk_dealtDamage_attackersDeclared (g : Game) (o : GameObject)
    (controller : PlayerId) (combatOnly noncombatOnly : Bool) (minAmt : Nat)
    (srcPred? : Option ObjectPred) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (matchedPat? : Option TriggerPattern) :
    extraTriggerEvOk g o controller (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?))
      (some (GameEvent.attackersDeclared turn p decls cause)) matchedPat? = false := rfl

theorem extraTriggerEvOk_attackedWith_trained (g : Game) (o : GameObject)
    (controller : PlayerId) (pred : ObjectPred) (minCount : Nat) (thisCombatOnly : Bool)
    (turn : Nat) (eo : EventObject) (ctrl : PlayerId) (cause : EventCause)
    (matchedPat? : Option TriggerPattern) :
    extraTriggerEvOk g o controller (some (.attackedWith pred minCount thisCombatOnly))
      (some (GameEvent.rules turn (.permanent (.trained eo ctrl)) cause)) matchedPat? = false := by
  unfold extraTriggerEvOk; dsimp only [GameEvent.change]
  cases thisCombatOnly <;> rfl

/-! ### 3. `LayerSummary`, `pumpOf` & Layer 7c–7d `snapshotPT` -/

/-- Predicate for active effects whose `scopeMatches` and `durationActive` are purely object-locked
and `.untilEndOfTurn` (covering `.pump` and `.ptSwitch` effects). -/
def isEotObjectPtOrSwitchEffect : ContinuousEffectSpec → Bool
  | .layered (.objects _) (.ptModify _ _) .untilEndOfTurn => true
  | .layered (.objects _) .ptSwitch .untilEndOfTurn => true
  | _ => false

def layerSummaryStep (ls : LayerSummary) (s : ContinuousEffectSpec) : LayerSummary :=
  match s with
  | .layered sc eff _ =>
    match eff with
    | .copy _ => { ls with hasCopy := true }
    | .control _ => { ls with hasControl := true }
    | .text _ => { ls with hasText := true }
    | .setName _ => { ls with hasSetName := true }
    | .types mode _ subs _ _ remSubs _ _ _ =>
      let isBasicSet :=
        mode == .set &&
          let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
          !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
      { ls with hasType := true, hasBasicLandSet := ls.hasBasicLandSet || isBasicSet }
    | .colors .. => { ls with hasColor := true }
    | .abilities add rem =>
      let hasGrantStat := !add.staticAbilities.isEmpty
      let isRemAll := rem == .all
      let hasStat := isRemAll || hasGrantStat
      let hasBasic := add.staticAbilities.any (staticIsBasicLandSet 3)
      let isCw := match sc with | .creaturesWithout _ => true | _ => false
      { ls with
        hasAbilities := true
        hasAbilityRemovalAll := ls.hasAbilityRemovalAll || isRemAll
        hasStaticAbilities := ls.hasStaticAbilities || hasStat
        hasGrantedStaticAbilities := ls.hasGrantedStaticAbilities || hasGrantStat
        hasCwAbilities := ls.hasCwAbilities || isCw
        hasIronFist := ls.hasIronFist || add.ironFistTapGrants > 0
        hasBasicLandSet := ls.hasBasicLandSet || hasBasic }
    | .ptSet .. | .powerSet _ | .toughnessSet _ | .ptCda .cardsInHandPower =>
      { ls with hasPtSet := true }
    | .ptModify .. | .ptCda .pumpPerArtifact =>
      { ls with hasPtModify := true }
    | .ptSwitch =>
      { ls with hasPtSwitch := true }
  | .permission _ (.colorlessGrant ..) _ =>
    { ls with hasColorlessGrant := true }
  | .gameRule (.cantHaveKeywords _ _ kws) _ =>
    if !kws.isEmpty then { ls with hasCantHaveKeywords := true } else ls
  | .gameRule (.mergedPermanent _) _ =>
    { ls with hasCopy := true }
  | _ => ls

private theorem forIn_list_foldl_id {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem forIn_array_foldl_id {α β : Type} (xs : Array α) (init : β) (f : β → α → β) :
    (forIn xs init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (xs.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id xs.toList init f

theorem layerSummary_eq_foldl (g : Game) :
    g.layerSummary = g.activeEffects.foldl (fun ls (_, s) => layerSummaryStep ls s) {} := by
  unfold Game.layerSummary
  by_cases hemp : g.activeEffects.isEmpty = true
  · have hnil : g.activeEffects = #[] := Array.isEmpty_iff.mp hemp
    simp [hnil]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hf : (forIn g.activeEffects ({} : LayerSummary)
        (fun p ls => pure (ForInStep.yield (layerSummaryStep ls p.2))) : Id LayerSummary) =
        pure (g.activeEffects.foldl (fun ls (_, s) => layerSummaryStep ls s) {}) :=
      forIn_array_foldl_id g.activeEffects {} (fun ls p => layerSummaryStep ls p.2)
    have hbody :
        ∀ (p : EffectId × ContinuousEffectSpec) (ls : LayerSummary),
          (match p with
           | (_, s) =>
             match s with
             | .layered sc eff _ =>
               match eff with
               | .copy _ => pure (ForInStep.yield { ls with hasCopy := true })
               | .control _ => pure (ForInStep.yield { ls with hasControl := true })
               | .text _ => pure (ForInStep.yield { ls with hasText := true })
               | .setName _ => pure (ForInStep.yield { ls with hasSetName := true })
               | .types mode _ subs _ _ remSubs _ _ _ =>
                 let isBasicSet :=
                   mode == .set &&
                     let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
                     !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
                 pure (ForInStep.yield { ls with hasType := true, hasBasicLandSet := ls.hasBasicLandSet || isBasicSet })
               | .colors .. => pure (ForInStep.yield { ls with hasColor := true })
               | .abilities add rem =>
                 let hasGrantStat := !add.staticAbilities.isEmpty
                 let isRemAll := rem == .all
                 let hasStat := isRemAll || hasGrantStat
                 let hasBasic := add.staticAbilities.any (staticIsBasicLandSet 3)
                 let isCw := match sc with | .creaturesWithout _ => true | _ => false
                 pure (ForInStep.yield { ls with
                   hasAbilities := true
                   hasAbilityRemovalAll := ls.hasAbilityRemovalAll || isRemAll
                   hasStaticAbilities := ls.hasStaticAbilities || hasStat
                   hasGrantedStaticAbilities := ls.hasGrantedStaticAbilities || hasGrantStat
                   hasCwAbilities := ls.hasCwAbilities || isCw
                   hasIronFist := ls.hasIronFist || add.ironFistTapGrants > 0
                   hasBasicLandSet := ls.hasBasicLandSet || hasBasic })
               | .ptSet .. | .powerSet _ | .toughnessSet _ | .ptCda .cardsInHandPower =>
                 pure (ForInStep.yield { ls with hasPtSet := true })
               | .ptModify .. | .ptCda .pumpPerArtifact =>
                 pure (ForInStep.yield { ls with hasPtModify := true })
               | .ptSwitch =>
                 pure (ForInStep.yield { ls with hasPtSwitch := true })
             | .permission _ (.colorlessGrant ..) _ =>
               pure (ForInStep.yield { ls with hasColorlessGrant := true })
             | .gameRule (.cantHaveKeywords _ _ kws) _ =>
               if !kws.isEmpty then pure (ForInStep.yield { ls with hasCantHaveKeywords := true })
               else pure (ForInStep.yield ls)
             | .gameRule (.mergedPermanent _) _ =>
               pure (ForInStep.yield { ls with hasCopy := true })
             | _ => pure (ForInStep.yield ls) : Id _) =
          pure (ForInStep.yield (layerSummaryStep ls p.2)) := by
      rintro ⟨_, s⟩ ls
      cases s with
      | layered sc eff d =>
        cases eff with
        | ptCda c => cases c <;> rfl
        | _ => rfl
      | permission _ pr _ =>
        cases pr <;> rfl
      | gameRule gr _ =>
        cases gr with
        | cantHaveKeywords _ _ kws =>
          dsimp only [layerSummaryStep]
          split <;> rfl
        | _ => rfl
      | _ => rfl
    dsimp only [Id.run, bind, pure] at hf ⊢
    rw [← hf]
    congr 1
    funext p ls
    exact hbody p ls

theorem layerSummary_push_pump (g : Game) (eid : EffectId) (oid : ObjectId) (dp dt : Int) :
    ({ g with activeEffects := g.activeEffects.push (eid, .pump oid dp dt) }).layerSummary =
      { g.layerSummary with hasPtModify := true } := by
  rw [layerSummary_eq_foldl, layerSummary_eq_foldl, Array.foldl_push]
  rfl

theorem layerSummaryStep_hasPtModify_mono (ls : LayerSummary) (s : ContinuousEffectSpec)
    (h : ls.hasPtModify = true) :
    (layerSummaryStep ls s).hasPtModify = true := by
  cases s with
  | layered sc eff d =>
    cases eff with
    | ptCda c => cases c <;> simp [layerSummaryStep, h]
    | _ => simp [layerSummaryStep, h]
  | permission _ pr _ =>
    cases pr <;> simp [layerSummaryStep, h]
  | gameRule gr _ =>
    cases gr with
    | cantHaveKeywords _ _ kws =>
      dsimp only [layerSummaryStep]
      split <;> simp [h]
    | _ => simp [layerSummaryStep, h]
  | _ => simp [layerSummaryStep, h]

theorem layerSummaryStep_hasPtSwitch_mono (ls : LayerSummary) (s : ContinuousEffectSpec)
    (h : ls.hasPtSwitch = true) :
    (layerSummaryStep ls s).hasPtSwitch = true := by
  cases s with
  | layered sc eff d =>
    cases eff with
    | ptCda c => cases c <;> simp [layerSummaryStep, h]
    | _ => simp [layerSummaryStep, h]
  | permission _ pr _ =>
    cases pr <;> simp [layerSummaryStep, h]
  | gameRule gr _ =>
    cases gr with
    | cantHaveKeywords _ _ kws =>
      dsimp only [layerSummaryStep]
      split <;> simp [h]
    | _ => simp [layerSummaryStep, h]
  | _ => simp [layerSummaryStep, h]

private theorem scopeMatches_objects_singleton (g : Game) (oid : ObjectId) (o : GameObject)
    (eid? : Option EffectId := none) (dur? : Option EffectDuration := none) :
    g.scopeMatches (.objects #[oid]) o eid? dur? = (oid == o.id) := by
  unfold scopeMatches Array.contains
  dsimp only
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact eq_comm

private theorem durationActive_untilEndOfTurn (g : Game) :
    g.durationActive .untilEndOfTurn = true := rfl

theorem pumpOf_push_eotPump_of_ptOrSwitch (g : Game) (eid : EffectId) (oid : ObjectId)
    (o : GameObject) (dp dt : Int) (hnotLki : o.isLkiSnapshot = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffect p.2 = true) :
    let g' := { g with activeEffects := g.activeEffects.push (eid, .pump oid dp dt) }
    g'.pumpOf o =
      if oid == o.id then
        ((g.pumpOf o).1 + dp, (g.pumpOf o).2 + dt)
      else g.pumpOf o := by
  dsimp only
  let g' : Game := { g with activeEffects := g.activeEffects.push (eid, .pump oid dp dt) }
  have hpt' : g'.layerSummary.hasPtModify = true := by
    change ({ g with activeEffects := g.activeEffects.push (eid, .pump oid dp dt) }).layerSummary.hasPtModify = true
    rw [layerSummary_push_pump]
  have hstepEq : ∀ (acc : Int × Int) (p : EffectId × ContinuousEffectSpec),
      p ∈ g.activeEffects →
      (match p.2 with
       | .layered scope (.ptModify pw tg) d =>
         let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
         if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
             g'.durationActive d then
           (acc.1 + pw, acc.2 + tg)
         else acc
       | _ => acc) =
      (match p.2 with
       | .layered scope (.ptModify pw tg) d =>
         let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
         if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
             g.durationActive d then
           (acc.1 + pw, acc.2 + tg)
         else acc
       | _ => acc) := by
    intro acc p hp
    have hok := honly p hp
    cases h2 : p.2 with
    | layered sc eff d =>
      cases sc with
      | objects ids =>
        cases eff with
        | ptModify pw tg =>
          cases d with
          | untilEndOfTurn =>
            simp [scopeMatches, durationActive_untilEndOfTurn]
          | _ => simp [h2, isEotObjectPtOrSwitchEffect] at hok
        | ptSwitch => rfl
        | _ => simp [h2, isEotObjectPtOrSwitchEffect] at hok
      | _ => simp [h2, isEotObjectPtOrSwitchEffect] at hok
    | _ => simp [h2, isEotObjectPtOrSwitchEffect] at hok
  have hfoldEq :
      g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
        match p.2 with
        | .layered scope (.ptModify pw tg) d =>
          let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
          if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
              g'.durationActive d then
            (acc.1 + pw, acc.2 + tg)
          else acc
        | _ => acc) (0, 0) = g.pumpOf o := by
    have hfoldSame :
        g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
          match p.2 with
          | .layered scope (.ptModify pw tg) d =>
            let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
            if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                g'.durationActive d then
              (acc.1 + pw, acc.2 + tg)
            else acc
          | _ => acc) (0, 0) =
        g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
          match p.2 with
          | .layered scope (.ptModify pw tg) d =>
            let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
            if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                g.durationActive d then
              (acc.1 + pw, acc.2 + tg)
            else acc
          | _ => acc) (0, 0) := by
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (acc : Int × Int),
          (∀ p ∈ xs, p ∈ g.activeEffects) →
          xs.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
            match p.2 with
            | .layered scope (.ptModify pw tg) d =>
              let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
              if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                  g'.durationActive d then
                (acc.1 + pw, acc.2 + tg)
              else acc
            | _ => acc) acc =
          xs.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
            match p.2 with
            | .layered scope (.ptModify pw tg) d =>
              let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
              if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                  g.durationActive d then
                (acc.1 + pw, acc.2 + tg)
              else acc
            | _ => acc) acc by
        exact this g.activeEffects.toList (0, 0) (fun p hp => Array.mem_toList_iff.mp hp)
      intro xs
      induction xs with
      | nil => intro _ _; simp only [List.foldl_nil]
      | cons p rest ih =>
        intro acc hxs
        simp only [List.foldl_cons]
        rw [hstepEq acc p (hxs p List.mem_cons_self)]
        exact ih _ (fun q hq => hxs q (List.mem_cons_of_mem p hq))
    rw [hfoldSame]
    by_cases hpt : g.layerSummary.hasPtModify = true
    · unfold pumpOf
      simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have hnoPt : ∀ p ∈ g.activeEffects, ∀ sc pw tg d, p.2 ≠ .layered sc (.ptModify pw tg) d := by
        intro p hp sc pw tg d hEq
        have hhas : g.layerSummary.hasPtModify = true := by
          rw [layerSummary_eq_foldl, ← Array.foldl_toList]
          have hmemL := Array.mem_toList_iff.mpr hp
          suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              p ∈ xs →
              (xs.foldl (fun acc (_, s) => layerSummaryStep acc s) ls).hasPtModify = true from
            this g.activeEffects.toList {} hmemL
          have hkeep : ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              ls.hasPtModify = true →
              (xs.foldl (fun acc (_, s) => layerSummaryStep acc s) ls).hasPtModify = true := by
            intro xs
            induction xs with
            | nil => intro _ h; exact h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              exact ih _ (layerSummaryStep_hasPtModify_mono ls q.2 h)
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons q rest ih =>
            intro ls h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | hrest
            · exact hkeep rest _ (by simp [hEq, layerSummaryStep])
            · exact ih _ hrest
        exact hpt hhas
      have hzero :
          g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
            match p.2 with
            | .layered scope (.ptModify pw tg) d =>
              let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
              if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                  g.durationActive d then
                (acc.1 + pw, acc.2 + tg)
              else acc
            | _ => acc) (0, 0) = (0, 0) := by
        rw [← Array.foldl_toList]
        suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
            (∀ p ∈ xs, ∀ sc pw tg d, p.2 ≠ .layered sc (.ptModify pw tg) d) →
            xs.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
              match p.2 with
              | .layered scope (.ptModify pw tg) d =>
                let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
                if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                    g.durationActive d then
                  (acc.1 + pw, acc.2 + tg)
                else acc
              | _ => acc) (0, 0) = (0, 0) by
          exact this g.activeEffects.toList (fun p hp => hnoPt p (Array.mem_toList_iff.mp hp))
        intro xs
        induction xs with
        | nil => intro _; simp only [List.foldl_nil]
        | cons p rest ih =>
          intro hxs
          simp only [List.foldl_cons]
          have hstep :
              (match p.2 with
               | .layered scope (.ptModify pw tg) d =>
                 let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
                 if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                     g.durationActive d then
                   (0 + pw, 0 + tg)
                 else (0, 0)
               | _ => (0, 0)) = (0, 0) := by
            cases h2 : p.2 with
            | layered sc eff d =>
              cases eff with
              | ptModify pw tg => exact absurd h2 (hxs p List.mem_cons_self sc pw tg d)
              | _ => rfl
            | _ => rfl
          rw [hstep]
          exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
      rw [hzero]
      unfold pumpOf
      simp [hnotLki, hpt]
  change g'.pumpOf o = _
  conv => lhs; unfold pumpOf
  simp only [hnotLki, hpt', Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  change (g.activeEffects.push (eid, .pump oid dp dt)).foldl
      (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
        match p.2 with
        | .layered scope (.ptModify pw tg) d =>
          let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
          if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
              g'.durationActive d then
            (acc.1 + pw, acc.2 + tg)
          else acc
        | _ => acc) (0, 0) = _
  rw [Array.foldl_push, hfoldEq]
  simp only [ContinuousEffectSpec.pump, scopeMatches_objects_singleton,
    durationActive_untilEndOfTurn, Bool.not_false, Bool.true_and, Bool.and_true]

private theorem mem_battlefieldAndEmblems_of_mem_battlefield (g : Game) (src : GameObject)
    (hbf : src ∈ g.battlefield) : src ∈ g.battlefieldAndEmblems := by
  unfold Game.battlefieldAndEmblems
  by_cases hemp : (g.zoneObjects .command).isEmpty = true
  · simp [hemp, hbf]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    suffices ∀ (xs : List GameObject) (acc : Array GameObject),
        src ∈ acc →
        src ∈ xs.foldl (fun acc o => if Game.isCommandActiveCard o (g.baseCard o) then acc.push o else acc) acc from
      this (g.zoneObjects .command).toList g.battlefield hbf
    intro xs
    induction xs with
    | nil => intro _ h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · exact Array.mem_push.mpr (Or.inl hacc)
      · exact hacc

private theorem mem_battlefieldAndEmblems_of_mem_command_emblem (g : Game) (src : GameObject)
    (hcmd : src ∈ g.zoneObjects .command) (hemb : Game.isCommandActiveCard src (g.baseCard src) = true) :
    src ∈ g.battlefieldAndEmblems := by
  unfold Game.battlefieldAndEmblems
  have hne : (g.zoneObjects .command).isEmpty = false := by
    by_cases hemp : (g.zoneObjects .command).isEmpty = true
    · rw [Array.isEmpty_iff.mp hemp] at hcmd
      simp at hcmd
    · exact Bool.eq_false_iff.mpr hemp
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList]
  have hkeep : ∀ (xs : List GameObject) (acc : Array GameObject),
      src ∈ acc →
      src ∈ xs.foldl (fun acc o => if Game.isCommandActiveCard o (g.baseCard o) then acc.push o else acc) acc := by
    intro xs
    induction xs with
    | nil => intro _ h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · exact Array.mem_push.mpr (Or.inl hacc)
      · exact hacc
  suffices ∀ (xs : List GameObject) (acc : Array GameObject),
      src ∈ xs →
      src ∈ xs.foldl (fun acc o => if Game.isCommandActiveCard o (g.baseCard o) then acc.push o else acc) acc from
    this (g.zoneObjects .command).toList g.battlefield (Array.mem_toList_iff.mpr hcmd)
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    intro acc hmem
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp only [hemb, ↓reduceIte]
      exact hkeep rest _ Array.mem_push_self
    · exact ih _ hrest

private theorem zoneKind_beq_command_iff (zk : ZoneKind) :
    (zk == ZoneKind.command) = true ↔ zk = .command := by
  cases zk <;> decide

private theorem zone_eq_command_of_mem_zoneObjects_command (g : Game) (src : GameObject)
    (hsrc : src ∈ g.zoneObjects .command) : src.zone = .command := by
  have hkind : src.zone.kind = .command := by
    dsimp only [Game.zoneObjects] at hsrc
    split at hsrc
    · split at hsrc
      · rcases Array.mem_filterMap.mp hsrc with ⟨id, _, hmap⟩
        split at hmap
        · split at hmap
          next hk =>
            cases Option.some.inj hmap
            exact (zoneKind_beq_command_iff _).mp hk
          next => cases hmap
        · cases hmap
      · exact (zoneKind_beq_command_iff _).mp (Array.mem_filter.mp hsrc).2
    · exact (zoneKind_beq_command_iff _).mp (Array.mem_filter.mp hsrc).2
  cases hz : src.zone <;> simp [hz, Zone.kind] at hkind ⊢

theorem snapshotPT_eotObjectPtOrSwitch_layer7c_7d (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hnoOffBfPt : o.isOnBattlefield = true ∨ o.printed.staticAbilities = #[])
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0) ∧
      src.printed.isRoomCard = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffect p.2 = true) :
    let baseP := o.printed.powerValue.getD 0
    let baseT := o.printed.toughnessValue.getD 0
    let cN : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
    let m01 : Int := (o.status.counters.count .minusZeroMinusOne : Int)
    let preP := baseP + (g.pumpOf o).1 + cN
    let preT := baseT + (g.pumpOf o).2 + (cN - m01)
    let switchCnt :=
      g.activeEffects.foldl (fun cnt (_, s) =>
        match s with
        | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
          if ids.contains o.id then cnt + 1 else cnt
        | _ => cnt) 0
    g.snapshotPT o = (if switchCnt % 2 == 1 then (preT, preP) else (preP, preT)) ∧
    g.power o = (if switchCnt % 2 == 1 then preT else preP) ∧
    g.toughness o = (if switchCnt % 2 == 1 then preP else preT) := by
  have hnoPeerBase : ∀ (pred : StaticAbility → Bool),
      g.hasPeerOrEmblemStaticLayer6 o pred (some false) = false := by
    intro pred
    unfold Game.hasPeerOrEmblemStaticLayer6
    by_cases hst : isStackAbilityObj o = true
    · simp [hst]
    · simp only [hst, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
      have hbf : g.battlefield.any (fun src =>
          !src.status.faceDown &&
            let bc := g.fastBaseCard false src
            !bc.staticAbilities.isEmpty &&
              bc.staticAbilities.any (staticMayAffectTargetLayer6 src o pred)) = false := by
        rw [← Array.any_toList]
        simp only [List.any_eq_false]
        intro src hsrc
        have hmem := mem_battlefieldAndEmblems_of_mem_battlefield g src (Array.mem_toList_iff.mp hsrc)
        have ⟨hpr, _, _, hnr⟩ := hnoBfStatic src hmem
        cases hfd : src.status.faceDown
        · simp [Game.fastBaseCard, hfd, hnr, hpr]
        · simp
      have hcmd : (g.zoneObjects .command).any (fun src =>
          !src.printed.staticAbilities.isEmpty &&
            Game.isCommandActiveCard src src.printed &&
            src.printed.staticAbilities.any fun ab =>
              if o.isOnBattlefield then
                pred ab || staticTransitivelyGrants pred 3 ab
              else
                (staticMayAffectZone o.zone.kind ab && pred ab) ||
                  staticTransitivelyGrants (fun s => staticMayAffectZone o.zone.kind s && pred s) 3 ab) = false := by
        rw [← Array.any_toList]
        simp only [List.any_eq_false]
        intro src hsrc
        by_cases hty : Game.isCommandActiveCard src src.printed = true
        · have hsrcCmd : src ∈ g.zoneObjects .command := Array.mem_toList_iff.mp hsrc
          have hbcSrc : Game.isCommandActiveCard src (g.baseCard src) = true := by
            have hbcEq : g.baseCard src = src.printed := by
              unfold Game.baseCard Game.copiableValues Game.unmaskedCopiableValues Game.isFaceDownMasked Game.isFaceDownExiled
              have hz := zone_eq_command_of_mem_zoneObjects_command g src hsrcCmd
              have hnotFd : (src.status.faceDown && (src.zone == .battlefield || src.zone == .stack)) = false := by
                rw [hz]
                cases src.status.faceDown <;> rfl
              have hnotFdEx : (src.status.faceDown && (src.zone == .exile)) = false := by
                rw [hz]
                cases src.status.faceDown <;> rfl
              simp only [hnotFd, hnotFdEx, Bool.false_eq_true, ↓reduceIte]
              have hcmdNeBf : (Zone.command == Zone.battlefield) = false := rfl
              cases src.isLkiSnapshot <;> simp [hz, hcmdNeBf, hnoCopy]
            rw [hbcEq]
            exact hty
          have hmem := mem_battlefieldAndEmblems_of_mem_command_emblem g src hsrcCmd hbcSrc
          have ⟨hpr, _, _, _⟩ := hnoBfStatic src hmem
          simp [hpr]
        · simp [hty]
      have hor0 : ∀ (a b : Bool), a = false → b = false → (a || b) = false := by
        intro a b ha hb; simp [ha, hb]
      exact hor0 _ _ hbf hcmd
  have hart : g.artifactCountPump o = (0, 0) := by
    unfold artifactCountPump
    by_cases hskip : (!o.isOnBattlefield || o.isLkiSnapshot || !g.layerSummary.hasPtModify) = true
    · simp [hskip]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      have hmult : g.activeEffects.foldl (fun cnt x =>
          match x.2 with
          | .layered sc (.ptCda .pumpPerArtifact) d =>
            if g.scopeMatches sc o (eid? := some x.1) (dur? := some d) && g.durationActive d then
              cnt + 1
            else cnt
          | _ => cnt) 0 = 0 := by
        rw [← Array.foldl_toList]
        suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
            (∀ p ∈ xs, isEotObjectPtOrSwitchEffect p.2 = true) →
            xs.foldl (fun cnt x =>
              match x.2 with
              | .layered sc (.ptCda .pumpPerArtifact) d =>
                if g.scopeMatches sc o (eid? := some x.1) (dur? := some d) && g.durationActive d then
                  cnt + 1
                else cnt
              | _ => cnt) 0 = 0 by
          exact this g.activeEffects.toList (fun p hp => honly p (Array.mem_toList_iff.mp hp))
        intro xs
        induction xs with
        | nil => intro _; simp only [List.foldl_nil]
        | cons p rest ih =>
          intro hxs
          simp only [List.foldl_cons]
          have hok := hxs p List.mem_cons_self
          have hstep :
              (match p.2 with
               | .layered sc (.ptCda .pumpPerArtifact) d =>
                 if g.scopeMatches sc o (eid? := some p.1) (dur? := some d) && g.durationActive d then
                   0 + 1
                 else 0
               | _ => 0) = 0 := by
            cases h2 : p.2 with
            | layered sc eff d =>
              cases eff with
              | ptCda _ => simp [h2, isEotObjectPtOrSwitchEffect] at hok
              | _ => rfl
            | _ => rfl
          rw [hstep]
          exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
      have hite : ∀ (k : Nat) (b : Int × Int), k = 0 →
          (if (k == 0) = true then ((0 : Int), (0 : Int)) else b) = (0, 0) := by
        intro k b hk; subst hk; rfl
      exact hite _ _ hmult
  have huntilTurn : g.activeEffects.foldl (fun acc (eid, s) =>
      match s with
      | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
        if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
          addStats acc (pw, tg)
        else acc
      | _ => acc) (0, 0) = (0, 0) := by
    rw [← Array.foldl_toList]
    suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
        (∀ p ∈ xs, isEotObjectPtOrSwitchEffect p.2 = true) →
        xs.foldl (fun acc (eid, s) =>
          match s with
          | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
            if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
              addStats acc (pw, tg)
            else acc
          | _ => acc) (0, 0) = (0, 0) by
      exact this g.activeEffects.toList (fun p hp => honly p (Array.mem_toList_iff.mp hp))
    intro xs
    induction xs with
    | nil => intro _; simp only [List.foldl_nil]
    | cons p rest ih =>
      intro hxs
      simp only [List.foldl_cons]
      have hok := hxs p List.mem_cons_self
      have hstep :
          (match p.2 with
           | .layered scope (.ptModify pw tg) (.untilNextTurnOf q) =>
             if g.scopeMatches scope o (eid? := some p.1) (dur? := some (.untilNextTurnOf q)) then
               addStats (0, 0) (pw, tg)
             else (0, 0)
           | _ => (0, 0)) = (0, 0) := by
        cases h2 : p.2 with
        | layered sc eff d =>
          cases eff with
          | ptModify _ _ =>
            cases d with
            | untilNextTurnOf _ => simp [h2, isEotObjectPtOrSwitchEffect] at hok
            | _ => rfl
          | _ => rfl
        | _ => rfl
      rw [hstep]
      exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
  have hswitchEq :
      (if !g.layerSummary.hasPtSwitch then 0
       else
         g.activeEffects.foldl (fun cnt (eid, s) =>
           match s with
           | .layered scope .ptSwitch d =>
             if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
               cnt + 1
             else cnt
           | _ => cnt) 0) =
      g.activeEffects.foldl (fun cnt (_, s) =>
        match s with
        | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
          if ids.contains o.id then cnt + 1 else cnt
        | _ => cnt) 0 := by
    have hfoldSame :
        g.activeEffects.foldl (fun cnt (eid, s) =>
          match s with
          | .layered scope .ptSwitch d =>
            if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
              cnt + 1
            else cnt
          | _ => cnt) 0 =
        g.activeEffects.foldl (fun cnt (_, s) =>
          match s with
          | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
            if ids.contains o.id then cnt + 1 else cnt
          | _ => cnt) 0 := by
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (acc : Nat),
          (∀ p ∈ xs, isEotObjectPtOrSwitchEffect p.2 = true) →
          xs.foldl (fun cnt (eid, s) =>
            match s with
            | .layered scope .ptSwitch d =>
              if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
                cnt + 1
              else cnt
            | _ => cnt) acc =
          xs.foldl (fun cnt (_, s) =>
            match s with
            | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
              if ids.contains o.id then cnt + 1 else cnt
            | _ => cnt) acc by
        exact this g.activeEffects.toList 0 (fun p hp => honly p (Array.mem_toList_iff.mp hp))
      intro xs
      induction xs with
      | nil => intro _ _; simp only [List.foldl_nil]
      | cons p rest ih =>
        intro acc hxs
        simp only [List.foldl_cons]
        have hok := hxs p List.mem_cons_self
        have hstep :
            (match p.2 with
             | .layered scope .ptSwitch d =>
               if g.scopeMatches scope o (eid? := some p.1) (dur? := some d) && g.durationActive d then
                 acc + 1
               else acc
             | _ => acc) =
            (match p.2 with
             | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
               if ids.contains o.id then acc + 1 else acc
             | _ => acc) := by
          cases h2 : p.2 with
          | layered sc eff d =>
            cases eff with
            | ptSwitch =>
              cases sc with
              | objects ids =>
                cases d with
                | untilEndOfTurn =>
                  simp [scopeMatches, durationActive_untilEndOfTurn]
                | _ => simp [h2, isEotObjectPtOrSwitchEffect] at hok
              | _ => simp [h2, isEotObjectPtOrSwitchEffect] at hok
            | _ => cases sc <;> rfl
          | _ => rfl
        rw [hstep]
        exact ih _ (fun q hq => hxs q (List.mem_cons_of_mem p hq))
    by_cases hsw : g.layerSummary.hasPtSwitch = true
    · simp only [hsw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hfoldSame
    · simp only [hsw, Bool.not_false, ↓reduceIte]
      have hnoSw : ∀ p ∈ g.activeEffects, ∀ ids, p.2 ≠ .layered (.objects ids) .ptSwitch .untilEndOfTurn := by
        intro p hp ids hEq
        have hhas : g.layerSummary.hasPtSwitch = true := by
          rw [layerSummary_eq_foldl, ← Array.foldl_toList]
          have hmemL := Array.mem_toList_iff.mpr hp
          have hkeepSw : ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              ls.hasPtSwitch = true →
              (xs.foldl (fun acc (_, s) => layerSummaryStep acc s) ls).hasPtSwitch = true := by
            intro xs
            induction xs with
            | nil => intro _ h; exact h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              exact ih _ (layerSummaryStep_hasPtSwitch_mono ls q.2 h)
          suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              p ∈ xs →
              (xs.foldl (fun acc (_, s) => layerSummaryStep acc s) ls).hasPtSwitch = true from
            this g.activeEffects.toList {} hmemL
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons q rest ih =>
            intro ls h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | hrest
            · exact hkeepSw rest _ (by simp [hEq, layerSummaryStep])
            · exact ih _ hrest
        exact hsw hhas
      symm
      rw [← Array.foldl_toList]
      suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
          (∀ p ∈ xs, ∀ ids, p.2 ≠ .layered (.objects ids) .ptSwitch .untilEndOfTurn) →
          xs.foldl (fun cnt (_, s) =>
            match s with
            | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
              if ids.contains o.id then cnt + 1 else cnt
            | _ => cnt) 0 = 0 by
        exact this g.activeEffects.toList (fun p hp => hnoSw p (Array.mem_toList_iff.mp hp))
      intro xs
      induction xs with
      | nil => intro _; simp only [List.foldl_nil]
      | cons p rest ih =>
        intro hxs
        simp only [List.foldl_cons]
        have hstep :
            (match p.2 with
             | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
               if ids.contains o.id then 0 + 1 else 0
             | _ => 0) = 0 := by
          cases h2 : p.2 with
          | layered sc eff d =>
            cases sc with
            | objects ids =>
              cases eff with
              | ptSwitch =>
                cases d with
                | untilEndOfTurn => exact absurd h2 (hxs p List.mem_cons_self ids)
                | _ => rfl
              | _ => rfl
            | _ => rfl
          | _ => rfl
        rw [hstep]
        exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
  have hmain0 :=
    snapshotPT_of_clean_layer7 g o hnotLki hfaceUp hnoCopy hnoPtSet hnoGrantStat hnoCda
      hnoPeerBase hart huntilTurn
      (fun src h => let ⟨a, b, c, _⟩ := hnoBfStatic src h; ⟨a, b, c⟩)
      (hnotRoom := hnotRoom) (hnoOffBfPt := hnoOffBfPt)
  let baseP := o.printed.powerValue.getD 0
  let baseT := o.printed.toughnessValue.getD 0
  let cN : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
  let m01 : Int := (o.status.counters.count .minusZeroMinusOne : Int)
  let preP := baseP + (g.pumpOf o).1 + cN
  let preT := baseT + (g.pumpOf o).2 + (cN - m01)
  have hmain := hmain0.trans
    (congrArg (fun k => if k % 2 == 1 then (preT, preP) else (preP, preT)) hswitchEq)
  refine ⟨hmain, ?_, ?_⟩
  · unfold power snapshotPower
    rw [hmain]
    split <;> rfl
  · unfold toughness snapshotToughness
    rw [hmain]
    split <;> rfl

/-! ### 4. `Game.teamMembers` Invariance Under Teammate-Preserving Player Updates -/

private theorem array_forIn_eq_of_map_eq {α β γ : Type} (xs ys : Array α) (f : α → β)
    (init : γ) (step : β → γ → Id (ForInStep γ))
    (hmap : xs.map f = ys.map f) :
    (forIn (m := Id) xs init (fun x acc => step (f x) acc)) =
      (forIn (m := Id) ys init (fun y acc => step (f y) acc)) := by
  have hlist : xs.toList.map f = ys.toList.map f := by
    have := congrArg Array.toList hmap
    simpa [Array.toList_map] using this
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  have hcomp : ∀ (l : List α) (s : γ),
      (forIn (m := Id) l s (fun x acc => step (f x) acc)) =
        (forIn (m := Id) (l.map f) s step) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro s
      simp only [List.map_cons, List.forIn_cons, Bind.bind]
      cases step (f x) s with
      | done d => rfl
      | yield y => exact ih y
  rw [hcomp xs.toList init, hcomp ys.toList init, hlist]

private theorem array_filterMap_eq_of_map_eq {α β γ : Type} (xs ys : Array α) (f : α → β)
    (g : β → Option γ) (hmap : xs.map f = ys.map f) :
    xs.filterMap (fun x => g (f x)) = ys.filterMap (fun y => g (f y)) := by
  apply Array.ext'
  rw [Array.toList_filterMap, Array.toList_filterMap]
  have hlist : xs.toList.map f = ys.toList.map f := by
    have := congrArg Array.toList hmap
    simpa [Array.toList_map] using this
  have hcomp : ∀ (l : List α),
      l.filterMap (fun x => g (f x)) = (l.map f).filterMap g := by
    intro l
    induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons, List.filterMap_cons]
      cases g (f x) <;> simp [ih]
  rw [hcomp xs.toList, hcomp ys.toList, hlist]

private def teamMembersLoop (pls : Array Player) (link : PlayerId → PlayerId → Bool) (q : PlayerId) :
    Array PlayerId × Nat :=
  (forIn (m := Id) Lean.Loop.mk (#[q], 0) fun _ (s : Array PlayerId × Nat) =>
    if s.2 < s.1.size then
      if h : s.2 < s.1.size then
        let cur := s.1[s.2]'h
        ForInStep.yield
          (forIn (m := Id) pls s.1 fun pl (acc : Array PlayerId) =>
            if (!acc.contains pl.id && link cur pl.id) = true then
              ForInStep.yield (acc.push pl.id)
            else ForInStep.yield acc,
            s.2 + 1)
      else ForInStep.yield (s.1, s.2 + 1)
    else ForInStep.done (s.1, s.2)).run

private theorem teamMembersLoop_congr (pls1 pls2 : Array Player)
    (link1 link2 : PlayerId → PlayerId → Bool) (q : PlayerId)
    (hmap : pls1.map (·.id) = pls2.map (·.id))
    (hlink : ∀ a b, link1 a b = link2 a b) :
    teamMembersLoop pls1 link1 q = teamMembersLoop pls2 link2 q := by
  have hlinkEq : link1 = link2 := funext fun a => funext fun b => hlink a b
  subst hlinkEq
  unfold teamMembersLoop
  congr 1
  congr 1
  funext _ s
  by_cases hlt : s.2 < s.1.size
  · simp only [hlt, ↓reduceIte, ↓reduceDIte]
    have hstep := array_forIn_eq_of_map_eq pls1 pls2 (·.id) s.1
      (fun pid (acc : Array PlayerId) =>
        if (!acc.contains pid && link1 (s.1[s.2]'hlt) pid) = true then
          ForInStep.yield (acc.push pid)
        else ForInStep.yield acc) hmap
    exact congrArg (fun c => ForInStep.yield (c, s.2 + 1)) hstep
  · simp only [hlt, ↓reduceIte]

theorem teamMembers_eq_of_same_teammates (g1 g2 : Game) (q : PlayerId)
    (hsz : g1.players.size = g2.players.size)
    (hid : ∀ (i : Nat) (h1 : i < g1.players.size),
      (g1.players[i]'h1).id = (g2.players[i]'(hsz ▸ h1)).id)
    (htm : ∀ (i : Nat) (h1 : i < g1.players.size),
      (g1.players[i]'h1).teammate = (g2.players[i]'(hsz ▸ h1)).teammate) :
    g1.teamMembers q = g2.teamMembers q := by
  have hmapId : g1.players.map (·.id) = g2.players.map (·.id) := by
    apply Array.ext
    · simp [hsz]
    · intro i h1 h2
      simp only [Array.getElem_map]
      exact hid i (by simpa using h1)
  have hany : g1.players.any (·.teammate.isSome) = g2.players.any (·.teammate.isSome) := by
    rw [← Array.any_toList, ← Array.any_toList]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_iff_getElem]
    constructor
    · rintro ⟨pl, ⟨i, hi, rfl⟩, h⟩
      have hi1 : i < g1.players.size := by simpa using hi
      have hi2 : i < g2.players.size := hsz ▸ hi1
      refine ⟨g2.players[i]'hi2, ⟨i, by simpa using hi2, by simp⟩, ?_⟩
      simpa [htm i hi1] using h
    · rintro ⟨pl, ⟨i, hi, rfl⟩, h⟩
      have hi2 : i < g2.players.size := by simpa using hi
      have hi1 : i < g1.players.size := hsz.symm ▸ hi2
      refine ⟨g1.players[i]'hi1, ⟨i, by simpa using hi1, by simp⟩, ?_⟩
      simpa [← htm i hi1] using h
  let link1 : PlayerId → PlayerId → Bool := fun a b =>
    if ha : a.idx < g1.players.size then
      if hb : b.idx < g1.players.size then
        a != b && (g1.players[a.idx].teammate == some b || g1.players[b.idx].teammate == some a)
      else false
    else false
  let link2 : PlayerId → PlayerId → Bool := fun a b =>
    if ha : a.idx < g2.players.size then
      if hb : b.idx < g2.players.size then
        a != b && (g2.players[a.idx].teammate == some b || g2.players[b.idx].teammate == some a)
      else false
    else false
  have hlink : ∀ a b, link1 a b = link2 a b := by
    intro a b
    dsimp only [link1, link2]
    by_cases ha : a.idx < g1.players.size
    · have ha2 : a.idx < g2.players.size := hsz ▸ ha
      by_cases hb : b.idx < g1.players.size
      · have hb2 : b.idx < g2.players.size := hsz ▸ hb
        simp only [ha, hb, ha2, hb2, ↓reduceDIte]
        rw [htm a.idx ha, htm b.idx hb]
      · have hb2 : ¬(b.idx < g2.players.size) := fun h => hb (hsz.symm ▸ h)
        simp [ha, hb, ha2, hb2]
    · have ha2 : ¬(a.idx < g2.players.size) := fun h => ha (hsz.symm ▸ h)
      simp [ha, ha2]
  by_cases hq : q.idx ≥ g1.players.size
  · have hq2 : q.idx ≥ g2.players.size := hsz ▸ hq
    unfold teamMembers
    simp [hq, hq2]
  · have hq2 : ¬(q.idx ≥ g2.players.size) := fun h => hq (hsz.symm ▸ h)
    cases ha1 : g1.players.any (·.teammate.isSome) with
    | false =>
      have ha2 : g2.players.any (·.teammate.isSome) = false := hany.symm.trans ha1
      unfold teamMembers
      simp [hq, hq2, ha1, ha2]
    | true =>
      have ha2 : g2.players.any (·.teammate.isSome) = true := hany.symm.trans ha1
      unfold teamMembers
      simp only [hq, hq2, ha1, ha2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change g1.players.filterMap (fun pl =>
          if (teamMembersLoop g1.players link1 q).1.contains pl.id then some pl.id else none) =
        g2.players.filterMap (fun pl =>
          if (teamMembersLoop g2.players link2 q).1.contains pl.id then some pl.id else none)
      rw [teamMembersLoop_congr g1.players g2.players link1 link2 q hmapId hlink]
      exact array_filterMap_eq_of_map_eq g1.players g2.players (·.id)
        (fun pid => if (teamMembersLoop g2.players link2 q).1.contains pid then some pid else none)
        hmapId

end TriggerCombatShared
end Game
end Mtg.Engine
