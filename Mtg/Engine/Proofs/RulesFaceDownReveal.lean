import Mtg.Engine.Game.Movement
import Mtg.Engine.Game.Interpreter.Common
import Mtg.Engine.Proofs.RulesCoreBatchSba
import Mtg.Engine.Proofs.RulesTargetingInterp

/-!
# CR 708.9 Face-Down Reveal Contracts (`Mtg.Engine.Proofs.RulesFaceDownReveal`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 708.9**
(*"If a face-down permanent or a face-down component of a merged permanent moves
from the battlefield to any other zone, its owner must reveal it to all players
as they move it. If a face-down spell moves from the stack to any zone other
than the battlefield, its owner must reveal it to all players as they move it.
If a player leaves the game, all face-down permanents, face-down components of
merged permanents, and face-down spells owned by that player must be revealed
to all players. At the end of each game, all face-down permanents, face-down
components of merged permanents, and face-down spells must be revealed to all
players."*) and companion **CR 731.2e–f** merged-component face-down tracking:

- **Object & Zone Eligibility (`Game.isFaceDownRevealableObject`, CR 708.9 / 111.1 / 111.6 / 707.10 / 406.3 / 314)**:
  - `isFaceDownRevealableObject_iff`, `isFaceDownRevealableObject_battlefield`
    (covering nontoken cards, tokens, phased-in, and phased-out permanents),
    `isFaceDownRevealableObject_battlefield_token`, `isFaceDownRevealableObject_stack_spell`,
    `isFaceDownRevealableObject_false_of_faceUp`,
    `isFaceDownRevealableObject_false_of_stack_copy`, `isFaceDownRevealableObject_false_of_ability`,
    `isFaceDownRevealableObject_false_of_triggered`, `isFaceDownRevealableObject_false_of_exile`,
    `isFaceDownRevealableObject_false_of_command`, `isFaceDownRevealableObject_false_of_hand`,
    `isFaceDownRevealableObject_false_of_library`, `isFaceDownRevealableObject_false_of_graveyard`.
- **Zone-Move Reveal Predicates (`Game.needsFaceDownRevealOnMove`, `Game.mergedCompNeedsFaceDownRevealOnMove`)**:
  - `needsFaceDownRevealOnMove_battlefield_iff`,
    `needsFaceDownRevealOnMove_battlefield_token`,
    `needsFaceDownRevealOnMove_battlefield_to_battlefield_false`,
    `needsFaceDownRevealOnMove_stack_iff`,
    `needsFaceDownRevealOnMove_stack_to_battlefield_false`,
    `needsFaceDownRevealOnMove_stack_to_graveyard`,
    `needsFaceDownRevealOnMove_stack_to_exile`,
    `needsFaceDownRevealOnMove_stack_to_hand`,
    `needsFaceDownRevealOnMove_stack_to_library`,
    `needsFaceDownRevealOnMove_false_of_exile`,
    `needsFaceDownRevealOnMove_false_of_faceUp`,
    `mergedCompNeedsFaceDownRevealOnMove_iff`,
    `mergedCompNeedsFaceDownRevealOnMove_token`,
    `mergedCompNeedsFaceDownRevealOnMove_false_of_faceUp`,
    `mergedCompNeedsFaceDownRevealOnMove_false_of_to_battlefield`.
- **CR 731.2e–f Merged Component Status & Face-Turn Reducers**:
  - `applyChange_clearFaceDownStatus_faceDown`,
    `applyChange_clearFaceDownStatus_manifested`,
    `applyChange_clearFaceDownStatus_faceDownForest`,
    `applyChange_clearFaceDownStatus_faceDownWard`,
    `applyChange_clearFaceDownStatus_mergedUnder`,
    `applyPermanentFaceEvent_turnedFaceUp_mergedUnder_all_faceUp`,
    `applyPermanentFaceEvent_turnedFaceDown_mergedUnder_all_faceDown`.
- **CR 708.9 / CR 608.2c Non-Interference (`stepOutcomeCauseMatches`, `applyPlayerEvent`)**:
  - `stepOutcomeCauseMatches_faceDownReveal`,
    `applyPlayerEvent_revealed_eq`.
- **Move-Reveal, Collection, Player-Leave, & End-of-Game Reveal Contracts**:
  - `recordFaceDownRevealOnMove_preserves_coreInv`,
    `recordFaceDownRevealOnMove_inBatch_preserves_objects`,
    `recordFaceDownRevealOnMove_inBatch_preserves_players`,
    `collectFaceDownRevealEntries_owner_eq`,
    `collectFaceDownRevealEntries_mem_of_eligible`,
    `collectFaceDownRevealEntries_mem_of_mergedComp`,
    `collectFaceDownRevealEntries_empty_of_all_ineligible`,
    `revealFaceDownObjects_eq_self_of_empty`,
    `revealFaceDownObjects_inBatch_preserves_objects`,
    `revealFaceDownObjects_inBatch_preserves_players`,
    `revealFaceDownObjects_inBatch_owner_events_only_target_owner`.
-/

namespace Mtg.Engine
namespace Game

private local instance instLawfulBEqPlayerIdFdr : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqZoneFdr : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | (rename_i x y; change (x == y) = true at h; exact congrArg _ (beq_iff_eq.mp h))
      | (change false = true at h; cases h)
  rfl {a} := by
    cases a <;> first | rfl | (rename_i x; exact beq_self_eq_true x)

/-! ### 1. `isFaceDownRevealableObject` Exact Characterizations -/

theorem isFaceDownRevealableObject_iff (o : GameObject) :
    isFaceDownRevealableObject o = true ↔
      o.status.faceDown = true ∧
        (o.zone = .battlefield ∨
          (o.zone = .stack ∧ o.isCopy = false ∧
            o.abilityEffect.isNone = true ∧ o.triggeredAbility.isNone = true)) := by
  unfold isFaceDownRevealableObject
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc]

/-- CR 708.9 / 111.1 / 111.6: Any face-down permanent on the battlefield
(card or token, phased in or phased out) is subject to CR 708.9 reveals. -/
theorem isFaceDownRevealableObject_battlefield (o : GameObject)
    (hfd : o.status.faceDown = true) (hz : o.zone = .battlefield) :
    isFaceDownRevealableObject o = true :=
  (isFaceDownRevealableObject_iff o).mpr ⟨hfd, Or.inl hz⟩

/-- CR 708.9 / 111.1 / 111.6: A face-down token on the battlefield is subject
to CR 708.9 reveals. -/
theorem isFaceDownRevealableObject_battlefield_token (o : GameObject)
    (hfd : o.status.faceDown = true) (_htok : o.printed.isToken = true)
    (hz : o.zone = .battlefield) :
    isFaceDownRevealableObject o = true :=
  isFaceDownRevealableObject_battlefield o hfd hz

/-- CR 708.9: Any face-down non-copy spell on the stack is subject to CR 708.9 reveals. -/
theorem isFaceDownRevealableObject_stack_spell (o : GameObject)
    (hfd : o.status.faceDown = true) (hcopy : o.isCopy = false) (hz : o.zone = .stack)
    (hab : o.abilityEffect = none) (htrig : o.triggeredAbility = none) :
    isFaceDownRevealableObject o = true :=
  (isFaceDownRevealableObject_iff o).mpr ⟨hfd, Or.inr ⟨hz, hcopy, by simp [hab], by simp [htrig]⟩⟩

theorem isFaceDownRevealableObject_false_of_faceUp (o : GameObject)
    (hfu : o.status.faceDown = false) :
    isFaceDownRevealableObject o = false := by
  simp [isFaceDownRevealableObject, hfu]

theorem isFaceDownRevealableObject_false_of_stack_copy (o : GameObject)
    (hz : o.zone = .stack) (hcopy : o.isCopy = true) :
    isFaceDownRevealableObject o = false := by
  simp [isFaceDownRevealableObject, hz, hcopy]

theorem isFaceDownRevealableObject_false_of_ability (o : GameObject) (eff : Effect)
    (hz : o.zone = .stack) (hab : o.abilityEffect = some eff) :
    isFaceDownRevealableObject o = false := by
  simp [isFaceDownRevealableObject, hz, hab]

theorem isFaceDownRevealableObject_false_of_triggered (o : GameObject) (trig : TriggeredAbility)
    (hz : o.zone = .stack) (htrig : o.triggeredAbility = some trig) :
    isFaceDownRevealableObject o = false := by
  simp [isFaceDownRevealableObject, hz, htrig]

theorem isFaceDownRevealableObject_false_of_exile (o : GameObject)
    (hz : o.zone = .exile) :
    isFaceDownRevealableObject o = false := by
  simp [isFaceDownRevealableObject, hz]

theorem isFaceDownRevealableObject_false_of_command (o : GameObject)
    (hz : o.zone = .command) :
    isFaceDownRevealableObject o = false := by
  simp [isFaceDownRevealableObject, hz]

theorem isFaceDownRevealableObject_false_of_hand (o : GameObject) (p : PlayerId)
    (hz : o.zone = .hand p) :
    isFaceDownRevealableObject o = false := by
  simp [isFaceDownRevealableObject, hz]

theorem isFaceDownRevealableObject_false_of_library (o : GameObject) (p : PlayerId)
    (hz : o.zone = .library p) :
    isFaceDownRevealableObject o = false := by
  simp [isFaceDownRevealableObject, hz]

theorem isFaceDownRevealableObject_false_of_graveyard (o : GameObject) (p : PlayerId)
    (hz : o.zone = .graveyard p) :
    isFaceDownRevealableObject o = false := by
  simp [isFaceDownRevealableObject, hz]

/-! ### 2. `needsFaceDownRevealOnMove` & `mergedCompNeedsFaceDownRevealOnMove` -/

/-- CR 708.9 sentence 1: A face-down permanent (card or token) moving from the
battlefield must be revealed if and only if its destination zone is not the battlefield. -/
theorem needsFaceDownRevealOnMove_battlefield_iff (old : GameObject) (dest : Zone)
    (hfd : old.status.faceDown = true) (hz : old.zone = .battlefield) :
    needsFaceDownRevealOnMove old dest = true ↔ dest ≠ .battlefield := by
  unfold needsFaceDownRevealOnMove
  have helig := isFaceDownRevealableObject_battlefield old hfd hz
  simp [helig, hz]

/-- CR 708.9 / 111.1 / 111.6: A face-down token moving from the battlefield to
any other zone must be revealed. -/
theorem needsFaceDownRevealOnMove_battlefield_token (old : GameObject) (dest : Zone)
    (hfd : old.status.faceDown = true) (_htok : old.printed.isToken = true)
    (hz : old.zone = .battlefield) (hne : dest ≠ .battlefield) :
    needsFaceDownRevealOnMove old dest = true :=
  (needsFaceDownRevealOnMove_battlefield_iff old dest hfd hz).mpr hne

theorem needsFaceDownRevealOnMove_battlefield_to_battlefield_false (old : GameObject) :
    needsFaceDownRevealOnMove old .battlefield = false := by
  unfold needsFaceDownRevealOnMove
  cases h : isFaceDownRevealableObject old with
  | false => rfl
  | true =>
    split <;> simp

/-- CR 708.9 sentence 2: A face-down spell moving from the stack must be
revealed if and only if its destination is neither the battlefield nor the stack. -/
theorem needsFaceDownRevealOnMove_stack_iff (old : GameObject) (dest : Zone)
    (hfd : old.status.faceDown = true) (hcopy : old.isCopy = false) (hz : old.zone = .stack)
    (hab : old.abilityEffect = none) (htrig : old.triggeredAbility = none) :
    needsFaceDownRevealOnMove old dest = true ↔ dest ≠ .battlefield ∧ dest ≠ .stack := by
  unfold needsFaceDownRevealOnMove
  have helig := isFaceDownRevealableObject_stack_spell old hfd hcopy hz hab htrig
  simp [helig, hz]

/-- CR 708.9 sentence 2 (negative): A face-down spell resolving from the stack
onto the battlefield is not revealed. -/
theorem needsFaceDownRevealOnMove_stack_to_battlefield_false (old : GameObject) :
    needsFaceDownRevealOnMove old .battlefield = false :=
  needsFaceDownRevealOnMove_battlefield_to_battlefield_false old

theorem needsFaceDownRevealOnMove_stack_to_graveyard (old : GameObject) (p : PlayerId)
    (hfd : old.status.faceDown = true) (hcopy : old.isCopy = false) (hz : old.zone = .stack)
    (hab : old.abilityEffect = none) (htrig : old.triggeredAbility = none) :
    needsFaceDownRevealOnMove old (.graveyard p) = true :=
  (needsFaceDownRevealOnMove_stack_iff old (.graveyard p) hfd hcopy hz hab htrig).mpr
    ⟨(by intro h; cases h), (by intro h; cases h)⟩

theorem needsFaceDownRevealOnMove_stack_to_exile (old : GameObject)
    (hfd : old.status.faceDown = true) (hcopy : old.isCopy = false) (hz : old.zone = .stack)
    (hab : old.abilityEffect = none) (htrig : old.triggeredAbility = none) :
    needsFaceDownRevealOnMove old .exile = true :=
  (needsFaceDownRevealOnMove_stack_iff old .exile hfd hcopy hz hab htrig).mpr
    ⟨(by intro h; cases h), (by intro h; cases h)⟩

theorem needsFaceDownRevealOnMove_stack_to_hand (old : GameObject) (p : PlayerId)
    (hfd : old.status.faceDown = true) (hcopy : old.isCopy = false) (hz : old.zone = .stack)
    (hab : old.abilityEffect = none) (htrig : old.triggeredAbility = none) :
    needsFaceDownRevealOnMove old (.hand p) = true :=
  (needsFaceDownRevealOnMove_stack_iff old (.hand p) hfd hcopy hz hab htrig).mpr
    ⟨(by intro h; cases h), (by intro h; cases h)⟩

theorem needsFaceDownRevealOnMove_stack_to_library (old : GameObject) (p : PlayerId)
    (hfd : old.status.faceDown = true) (hcopy : old.isCopy = false) (hz : old.zone = .stack)
    (hab : old.abilityEffect = none) (htrig : old.triggeredAbility = none) :
    needsFaceDownRevealOnMove old (.library p) = true :=
  (needsFaceDownRevealOnMove_stack_iff old (.library p) hfd hcopy hz hab htrig).mpr
    ⟨(by intro h; cases h), (by intro h; cases h)⟩

theorem needsFaceDownRevealOnMove_false_of_exile (old : GameObject) (dest : Zone)
    (hz : old.zone = .exile) :
    needsFaceDownRevealOnMove old dest = false := by
  simp [needsFaceDownRevealOnMove, isFaceDownRevealableObject_false_of_exile old hz]

theorem needsFaceDownRevealOnMove_false_of_faceUp (old : GameObject) (dest : Zone)
    (hfu : old.status.faceDown = false) :
    needsFaceDownRevealOnMove old dest = false := by
  simp [needsFaceDownRevealOnMove, isFaceDownRevealableObject_false_of_faceUp old hfu]

theorem mergedCompNeedsFaceDownRevealOnMove_iff (comp : MergedComponent) (fromZone compDest : Zone) :
    mergedCompNeedsFaceDownRevealOnMove comp fromZone compDest = true ↔
      fromZone = .battlefield ∧ compDest ≠ .battlefield ∧ comp.faceDown = true := by
  unfold mergedCompNeedsFaceDownRevealOnMove
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc]

/-- CR 708.9 / 731.2: A face-down token component of a merged permanent moving
from the battlefield to any other zone must be revealed. -/
theorem mergedCompNeedsFaceDownRevealOnMove_token (comp : MergedComponent)
    (compDest : Zone) (hfd : comp.faceDown = true) (_htok : comp.isToken = true)
    (hne : compDest ≠ .battlefield) :
    mergedCompNeedsFaceDownRevealOnMove comp .battlefield compDest = true :=
  (mergedCompNeedsFaceDownRevealOnMove_iff comp .battlefield compDest).mpr ⟨rfl, hne, hfd⟩

theorem mergedCompNeedsFaceDownRevealOnMove_false_of_faceUp (comp : MergedComponent)
    (fromZone compDest : Zone) (hfu : comp.faceDown = false) :
    mergedCompNeedsFaceDownRevealOnMove comp fromZone compDest = false := by
  simp [mergedCompNeedsFaceDownRevealOnMove, hfu]

theorem mergedCompNeedsFaceDownRevealOnMove_false_of_to_battlefield (comp : MergedComponent)
    (fromZone : Zone) :
    mergedCompNeedsFaceDownRevealOnMove comp fromZone .battlefield = false := by
  simp [mergedCompNeedsFaceDownRevealOnMove]

/-! ### 3. CR 731.2e–f Merged Component Status & Face-Turn Reducers -/

theorem applyChange_clearFaceDownStatus_faceDown (o : GameObject) :
    (o.applyChange .clearFaceDownStatus).status.faceDown = false := rfl

theorem applyChange_clearFaceDownStatus_manifested (o : GameObject) :
    (o.applyChange .clearFaceDownStatus).status.manifested = false := rfl

theorem applyChange_clearFaceDownStatus_faceDownForest (o : GameObject) :
    (o.applyChange .clearFaceDownStatus).status.faceDownForest = false := rfl

theorem applyChange_clearFaceDownStatus_faceDownWard (o : GameObject) :
    (o.applyChange .clearFaceDownStatus).status.faceDownWard = false := rfl

theorem applyChange_clearFaceDownStatus_mergedUnder (o : GameObject) :
    (o.applyChange .clearFaceDownStatus).mergedUnder = o.mergedUnder := rfl

private theorem findEventObjectIdx?_lt_local (g : Game) (id? : Option ObjectId) (i : Nat)
    (h : findEventObjectIdx? g id? = some i) : i < g.objects.size := by
  cases id? with
  | none => simp [findEventObjectIdx?] at h
  | some id =>
    simp [findEventObjectIdx?] at h
    exact g.findObjectIdx?_lt id i h

/-- CR 731.2f: Turning a merged permanent face up clears `faceDown` on every
component in `mergedUnder`. -/
theorem applyPermanentFaceEvent_turnedFaceUp_mergedUnder_all_faceUp
    (g : Game) (eo : EventObject) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := applyPermanentFaceEvent g (.turnedFaceUp eo)
    have hi : i < g.objects.size := findEventObjectIdx?_lt_local g eo.id i hfind
    have hi' : i < g'.objects.size := by
      dsimp only [g', applyPermanentFaceEvent]
      split
      · simp [setObjectAt, hi]
      · exact hi
    ∀ c ∈ (g'.objects[i]'hi').mergedUnder, c.faceDown = false := by
  intro g' hi hi' c hc
  have hobj : g'.objects[i]'hi' =
      let o := g.objects[i]'hi
      let mergedUnder' :=
        if o.mergedUnder.any (·.faceDown) then
          o.mergedUnder.map fun comp => { comp with faceDown := false }
        else o.mergedUnder
      { o with
        mergedUnder := mergedUnder'
        status := { o.status with faceDown := false, manifested := false, faceDownForest := false, faceDownCyberman := false, faceDownWard := false } } := by
    have hsplit : g' =
        let o := g.objects[i]'hi
        let mergedUnder' :=
          if o.mergedUnder.any (·.faceDown) then
            o.mergedUnder.map fun comp => { comp with faceDown := false }
          else o.mergedUnder
        g.setObjectAt i { o with
          mergedUnder := mergedUnder'
          status := { o.status with faceDown := false, manifested := false, faceDownForest := false, faceDownCyberman := false, faceDownWard := false } } hi rfl rfl := by
      dsimp only [g', applyPermanentFaceEvent]
      split
      · rename_i j hj
        rw [hfind] at hj
        cases hj
        rfl
      · rename_i hnone
        rw [hfind] at hnone
        cases hnone
    simp only [hsplit, setObjectAt, Array.getElem_set_self]
  rw [hobj] at hc
  dsimp only at hc
  split at hc
  · rw [Array.mem_map] at hc
    rcases hc with ⟨orig, _, rfl⟩
    rfl
  · rename_i hnot
    cases hfd : c.faceDown with
    | false => rfl
    | true =>
      exfalso
      apply hnot
      rcases Array.mem_iff_getElem.mp hc with ⟨idx, hidx, rfl⟩
      exact Array.any_eq_true.mpr ⟨idx, hidx, hfd⟩

/-- CR 731.2f: Turning a merged permanent face down sets `faceDown = true` on
every component in `mergedUnder`. -/
theorem applyPermanentFaceEvent_turnedFaceDown_mergedUnder_all_faceDown
    (g : Game) (eo : EventObject) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := applyPermanentFaceEvent g (.turnedFaceDown eo)
    have hi : i < g.objects.size := findEventObjectIdx?_lt_local g eo.id i hfind
    have hi' : i < g'.objects.size := by
      dsimp only [g', applyPermanentFaceEvent]
      split
      · simp [setObjectAt, hi]
      · exact hi
    ∀ c ∈ (g'.objects[i]'hi').mergedUnder, c.faceDown = true := by
  intro g' hi hi' c hc
  have hobj : g'.objects[i]'hi' =
      let o := g.objects[i]'hi
      let mergedUnder' :=
        if o.mergedUnder.any (!·.faceDown) then
          o.mergedUnder.map fun comp => { comp with faceDown := true }
        else o.mergedUnder
      { o with
        mergedUnder := mergedUnder'
        status := { o.status with
          faceDown := true
          manifested := false
          faceDownForest := false
          faceDownCyberman := false
          faceDownWard := false
          transformed := false } } := by
    have hsplit : g' =
        let o := g.objects[i]'hi
        let mergedUnder' :=
          if o.mergedUnder.any (!·.faceDown) then
            o.mergedUnder.map fun comp => { comp with faceDown := true }
          else o.mergedUnder
        g.setObjectAt i { o with
          mergedUnder := mergedUnder'
          status := { o.status with
            faceDown := true
            manifested := false
            faceDownForest := false
            faceDownCyberman := false
            faceDownWard := false
            transformed := false } } hi rfl rfl := by
      dsimp only [g', applyPermanentFaceEvent]
      split
      · rename_i j hj
        rw [hfind] at hj
        cases hj
        rfl
      · rename_i hnone
        rw [hfind] at hnone
        cases hnone
    simp only [hsplit, setObjectAt, Array.getElem_set_self]
  rw [hobj] at hc
  dsimp only at hc
  split at hc
  · rw [Array.mem_map] at hc
    rcases hc with ⟨orig, _, rfl⟩
    rfl
  · rename_i hnot
    cases hfd : c.faceDown with
    | true => rfl
    | false =>
      exfalso
      apply hnot
      rcases Array.mem_iff_getElem.mp hc with ⟨idx, hidx, rfl⟩
      exact Array.any_eq_true.mpr ⟨idx, hidx, by simp [hfd]⟩

/-! ### 4. Non-Interference with `StepOutcome` & Game State -/

/-- CR 708.9 / 608.2c: Administrative CR 708.9 face-down reveals are excluded
from `StepOutcome` summarization so they never pollute a resolving spell or
ability's `objects`, `players`, or `succeeded` flags. -/
theorem stepOutcomeCauseMatches_faceDownReveal (eid : EffectId) (e : GameEvent)
    (h : e.cause? = some (.gameRule .faceDownReveal)) :
    stepOutcomeCauseMatches eid e = false := by
  simp [stepOutcomeCauseMatches, h, EventCause.oneShotEffectId?]

/-- Recording `PlayerEvent.revealed` never mutates game state (objects, zones,
or `status.faceDown`). -/
theorem applyPlayerEvent_revealed_eq (g : Game) (p : PlayerId) (ids : Array ObjectId) :
    g.applyPlayerEvent (.revealed p ids) = g := rfl

/-! ### 5. Move-Reveal, Collection, Player-Leave, & End-of-Game Reveal Contracts -/

private theorem logMsg_objects (g : Game) (msg : String) :
    (g.logMsg msg).objects = g.objects := by
  unfold Game.logMsg Game.change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.logMsg msg) none (fun _ _ _ h => nomatch h)]
  rfl

private theorem logMsg_players (g : Game) (msg : String) :
    (g.logMsg msg).players = g.players := by
  unfold Game.logMsg Game.change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.logMsg msg) none (fun _ _ _ h => nomatch h)]
  rfl

private theorem logMsg_currentBatch (g : Game) (msg : String) :
    (g.logMsg msg).currentBatch = g.currentBatch := by
  unfold Game.logMsg Game.change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.logMsg msg) none (fun _ _ _ h => nomatch h)]
  rfl

private theorem applyChange_player_revealed_eq (g : Game) (p : PlayerId)
    (ids : Array ObjectId) (evIdx? : Option Nat) :
    g.applyChange (.rules (.player (.revealed p ids))) evIdx? = g := rfl

private theorem record_revealed_inBatch_objects (g : Game) (t : Nat) (p : PlayerId)
    (ids : Array ObjectId) (cause : Option EventCause)
    (hb : g.currentBatch.isSome = true) :
    (g.record (GameEvent.revealed t p ids cause)).objects = g.objects := by
  cases hcb : g.currentBatch with
  | none => simp [hcb] at hb
  | some pair =>
    rcases pair with ⟨bid, bc⟩
    unfold Game.record Game.applyEvent GameEvent.revealed
    rw [hcb]
    dsimp only [applySingleRulesEventInBatch]
    rw [hcb]
    dsimp only [Option.map, Option.join, Option.bind, id, GameEvent.change]
    rcases hrc : g.resolveCauseInBatch bc (cause.getD (.oneShotEffect none none (some p))) with
      ⟨cause', bumpId?, nextBc⟩
    rw [applyChange_player_revealed_eq]
    cases bumpId? <;> rfl

private theorem record_revealed_inBatch_players (g : Game) (t : Nat) (p : PlayerId)
    (ids : Array ObjectId) (cause : Option EventCause)
    (hb : g.currentBatch.isSome = true) :
    (g.record (GameEvent.revealed t p ids cause)).players = g.players := by
  cases hcb : g.currentBatch with
  | none => simp [hcb] at hb
  | some pair =>
    rcases pair with ⟨bid, bc⟩
    unfold Game.record Game.applyEvent GameEvent.revealed
    rw [hcb]
    dsimp only [applySingleRulesEventInBatch]
    rw [hcb]
    dsimp only [Option.map, Option.join, Option.bind, id, GameEvent.change]
    rcases hrc : g.resolveCauseInBatch bc (cause.getD (.oneShotEffect none none (some p))) with
      ⟨cause', bumpId?, nextBc⟩
    rw [applyChange_player_revealed_eq]
    cases bumpId? <;> rfl

private theorem record_revealed_inBatch_currentBatch_isSome (g : Game) (t : Nat) (p : PlayerId)
    (ids : Array ObjectId) (cause : Option EventCause)
    (hb : g.currentBatch.isSome = true) :
    (g.record (GameEvent.revealed t p ids cause)).currentBatch.isSome = true := by
  cases hcb : g.currentBatch with
  | none => simp [hcb] at hb
  | some pair =>
    rcases pair with ⟨bid, bc⟩
    unfold Game.record Game.applyEvent GameEvent.revealed
    rw [hcb]
    dsimp only [applySingleRulesEventInBatch]
    rw [hcb]
    dsimp only [Option.map, Option.join, Option.bind, id, GameEvent.change]
    rcases hrc : g.resolveCauseInBatch bc (cause.getD (.oneShotEffect none none (some p))) with
      ⟨cause', bumpId?, nextBc⟩
    rw [applyChange_player_revealed_eq]
    simp only [pushEvent, hcb]
    cases bumpId? <;> rfl

private theorem record_revealed_inBatch_events (g : Game) (t : Nat) (p : PlayerId)
    (ids : Array ObjectId) (cause : Option EventCause)
    (hb : g.currentBatch.isSome = true) :
    ∃ cause' bid,
      (g.record (GameEvent.revealed t p ids cause)).events =
        g.events.push (.rules t (.player (.revealed p ids)) cause' (some bid)) := by
  cases hcb : g.currentBatch with
  | none => simp [hcb] at hb
  | some pair =>
    rcases pair with ⟨bid, bc⟩
    unfold Game.record Game.applyEvent GameEvent.revealed
    rw [hcb]
    dsimp only [applySingleRulesEventInBatch]
    rw [hcb]
    dsimp only [Option.map, Option.join, Option.bind, id, GameEvent.change]
    rcases hrc : g.resolveCauseInBatch bc (cause.getD (.oneShotEffect none none (some p))) with
      ⟨cause', bumpId?, nextBc⟩
    rw [applyChange_player_revealed_eq]
    refine ⟨cause', bid, ?_⟩
    cases bumpId? <;> rfl

theorem recordFaceDownRevealOnMove_preserves_coreInv {g : Game}
    (owner : PlayerId) (id : ObjectId) (cardName : String)
    (cause : EventCause := .gameRule .faceDownReveal) (hinv : g.CoreInv) :
    (g.recordFaceDownRevealOnMove owner id cardName cause).CoreInv := by
  unfold recordFaceDownRevealOnMove
  exact logMsg_preserves_coreInv _ (record_revealed_preserves_coreInv _ _ _ _ hinv)

theorem recordFaceDownRevealOnMove_inBatch_preserves_objects (g : Game)
    (owner : PlayerId) (id : ObjectId) (cardName : String)
    (cause : EventCause := .gameRule .faceDownReveal)
    (hb : g.currentBatch.isSome = true) :
    (g.recordFaceDownRevealOnMove owner id cardName cause).objects = g.objects := by
  unfold recordFaceDownRevealOnMove
  rw [logMsg_objects, record_revealed_inBatch_objects _ _ _ _ _ hb]

theorem recordFaceDownRevealOnMove_inBatch_preserves_players (g : Game)
    (owner : PlayerId) (id : ObjectId) (cardName : String)
    (cause : EventCause := .gameRule .faceDownReveal)
    (hb : g.currentBatch.isSome = true) :
    (g.recordFaceDownRevealOnMove owner id cardName cause).players = g.players := by
  unfold recordFaceDownRevealOnMove
  rw [logMsg_players, record_revealed_inBatch_players _ _ _ _ _ hb]

private theorem foldl_array_prop {α β : Type} (P : α → Prop) (xs : Array β) (f : α → β → α)
    (init : α) (hinit : P init) (hstep : ∀ acc x, x ∈ xs → P acc → P (f acc x)) :
    P (xs.foldl f init) := by
  rw [← Array.foldl_toList]
  have aux : ∀ (l : List β) (acc : α), P acc → (∀ a x, x ∈ l → P a → P (f a x)) → P (l.foldl f acc) := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons y ys ih =>
      intro acc ha hst
      exact ih (f acc y) (hst acc y (List.mem_cons_self ..) ha)
        (fun a x hx => hst a x (List.mem_cons_of_mem y hx))
  exact aux xs.toList init hinit (fun a x hx => hstep a x (Array.mem_def.mpr hx))

/-- CR 708.9 sentence 3: When filtered to a single leaving player `owner? = some p`,
every entry collected by `collectFaceDownRevealEntries` belongs to owner `p`. -/
theorem collectFaceDownRevealEntries_owner_eq (g : Game) (p : PlayerId) :
    ∀ e ∈ g.collectFaceDownRevealEntries (some p), e.1 = p := by
  unfold collectFaceDownRevealEntries
  apply foldl_array_prop (fun (arr : Array (PlayerId × ObjectId × String)) => ∀ e ∈ arr, e.1 = p)
  · intro e he; cases (Array.not_mem_empty e he)
  · intro acc o _ hacc
    have hacc1 : ∀ e ∈ (if isFaceDownRevealableObject o && (some p).all (· == o.owner) then
        acc.push (o.owner, o.id, unmaskedRevealName o) else acc), e.1 = p := by
      split
      · rename_i hcond
        have heq : p = o.owner := by
          simp only [Bool.and_eq_true, Option.all_some, beq_iff_eq] at hcond
          exact hcond.2
        intro e he
        rcases Array.mem_push.mp he with he | rfl
        · exact hacc e he
        · exact heq.symm
      · exact hacc
    dsimp only
    split
    · apply foldl_array_prop (fun (arr : Array (PlayerId × ObjectId × String)) => ∀ e ∈ arr, e.1 = p) _ _ _ hacc1
      intro acc2 comp _ hacc2
      split
      · rename_i hcond2
        have heq2 : p = comp.owner := by
          simp only [Bool.and_eq_true, Option.all_some, beq_iff_eq] at hcond2
          exact hcond2.2
        intro e he
        rcases Array.mem_push.mp he with he | rfl
        · exact hacc2 e he
        · exact heq2.symm
      · exact hacc2
    · exact hacc1

private theorem foldl_array_mem_of_step {α β : Type} (xs : Array β)
    (f : Array α → β → Array α) (init : Array α) (target : α)
    (hmono : ∀ acc x y, y ∈ acc → y ∈ f acc x)
    (hex : ∃ x ∈ xs, ∀ acc, target ∈ f acc x) :
    target ∈ xs.foldl f init := by
  rw [← Array.foldl_toList]
  rcases hex with ⟨x0, hx0, hx0step⟩
  have hx0' : x0 ∈ xs.toList := Array.mem_def.mp hx0
  have aux : ∀ (l : List β) (acc : Array α),
      (target ∈ acc ∨ ∃ x ∈ l, ∀ a, target ∈ f a x) →
      target ∈ l.foldl f acc := by
    intro l
    induction l with
    | nil =>
      intro acc h
      rcases h with h | ⟨x, hx, _⟩
      · exact h
      · cases hx
    | cons y ys ih =>
      intro acc h
      apply ih (f acc y)
      rcases h with h | ⟨x, hx, hxstep⟩
      · exact Or.inl (hmono acc y target h)
      · rcases List.mem_cons.mp hx with rfl | hys
        · exact Or.inl (hxstep acc)
        · exact Or.inr ⟨x, hys, hxstep⟩
  exact aux xs.toList init (Or.inr ⟨x0, hx0', hx0step⟩)

private theorem foldl_array_mem_mono {α β : Type} (xs : Array β)
    (f : Array α → β → Array α) (init : Array α) (y : α)
    (hmono : ∀ acc x z, z ∈ acc → z ∈ f acc x) (hy : y ∈ init) :
    y ∈ xs.foldl f init := by
  rw [← Array.foldl_toList]
  have aux : ∀ (l : List β) (acc : Array α), y ∈ acc → y ∈ l.foldl f acc := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x xs' ih => intro acc h; exact ih (f acc x) (hmono acc x y h)
  exact aux xs.toList init hy

/-- CR 708.9 sentences 3 & 4 (completeness for permanents incl. face-down tokens,
and face-down spells): Every eligible object in `g.objects` matching `owner?`
produces an entry in `g.collectFaceDownRevealEntries owner?`. -/
theorem collectFaceDownRevealEntries_mem_of_eligible (g : Game) (owner? : Option PlayerId)
    (o : GameObject) (ho : o ∈ g.objects)
    (helig : isFaceDownRevealableObject o = true)
    (hown : owner?.all (· == o.owner) = true) :
    (o.owner, o.id, unmaskedRevealName o) ∈ g.collectFaceDownRevealEntries owner? := by
  unfold collectFaceDownRevealEntries
  apply foldl_array_mem_of_step g.objects
  · intro acc obj y hy
    have hacc1 : y ∈ (if isFaceDownRevealableObject obj && owner?.all (· == obj.owner) then
        acc.push (obj.owner, obj.id, unmaskedRevealName obj) else acc) := by
      split
      · exact Array.mem_push.mpr (Or.inl hy)
      · exact hy
    dsimp only
    split
    · apply foldl_array_mem_mono
      · intro acc2 comp z hz
        split
        · exact Array.mem_push.mpr (Or.inl hz)
        · exact hz
      · exact hacc1
    · exact hacc1
  · refine ⟨o, ho, fun acc => ?_⟩
    have hcond : (isFaceDownRevealableObject o && owner?.all (· == o.owner)) = true := by
      simp [helig, hown]
    have hacc1 : (o.owner, o.id, unmaskedRevealName o) ∈
        acc.push (o.owner, o.id, unmaskedRevealName o) :=
      Array.mem_push.mpr (Or.inr rfl)
    dsimp only
    simp only [hcond, ↓reduceIte]
    split
    · apply foldl_array_mem_mono
      · intro acc2 comp z hz
        split
        · exact Array.mem_push.mpr (Or.inl hz)
        · exact hz
      · exact hacc1
    · exact hacc1

/-- CR 708.9 sentences 3 & 4 (completeness for face-down merged components,
including token components): Every face-down `MergedComponent` of a battlefield
object in `g.objects` matching `owner?` produces an entry in
`g.collectFaceDownRevealEntries owner?`. -/
theorem collectFaceDownRevealEntries_mem_of_mergedComp (g : Game) (owner? : Option PlayerId)
    (o : GameObject) (ho : o ∈ g.objects) (hz : o.zone = .battlefield)
    (comp : MergedComponent) (hcomp : comp ∈ o.mergedUnder)
    (hfd : comp.faceDown = true) (hown : owner?.all (· == comp.owner) = true) :
    (comp.owner, o.id,
      if comp.card.combinedName.isEmpty then
        (if comp.isToken then "a face-down token" else "a face-down card")
      else comp.card.combinedName) ∈ g.collectFaceDownRevealEntries owner? := by
  unfold collectFaceDownRevealEntries
  apply foldl_array_mem_of_step g.objects
  · intro acc obj y hy
    have hacc1 : y ∈ (if isFaceDownRevealableObject obj && owner?.all (· == obj.owner) then
        acc.push (obj.owner, obj.id, unmaskedRevealName obj) else acc) := by
      split
      · exact Array.mem_push.mpr (Or.inl hy)
      · exact hy
    dsimp only
    split
    · apply foldl_array_mem_mono
      · intro acc2 c z hz'
        split
        · exact Array.mem_push.mpr (Or.inl hz')
        · exact hz'
      · exact hacc1
    · exact hacc1
  · refine ⟨o, ho, fun acc => ?_⟩
    have hne : o.mergedUnder.isEmpty = false := by
      cases hsz : o.mergedUnder.isEmpty with
      | false => rfl
      | true =>
        exfalso
        have h0 : o.mergedUnder.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hsz
        rcases Array.mem_iff_getElem.mp hcomp with ⟨idx, hidx, _⟩
        omega
    have hbf : (o.zone == .battlefield && !o.mergedUnder.isEmpty) = true := by
      simp [hz, hne]
    dsimp only
    simp only [hbf, ↓reduceIte]
    apply foldl_array_mem_of_step o.mergedUnder
    · intro acc2 c z hz'
      split
      · exact Array.mem_push.mpr (Or.inl hz')
      · exact hz'
    · refine ⟨comp, hcomp, fun acc2 => ?_⟩
      have hcond2 : (comp.faceDown && owner?.all (· == comp.owner)) = true := by
        simp [hfd, hown]
      simp [hcond2]

/-- If no object in `g` is a matching face-down permanent/spell or contains a
matching face-down merged component, `collectFaceDownRevealEntries`
returns `#[]`. -/
theorem collectFaceDownRevealEntries_empty_of_all_ineligible (g : Game)
    (owner? : Option PlayerId)
    (hobj : ∀ o ∈ g.objects,
      (isFaceDownRevealableObject o && owner?.all (· == o.owner)) = false)
    (hmerged : ∀ o ∈ g.objects, o.zone = .battlefield →
      ∀ comp ∈ o.mergedUnder,
        (comp.faceDown && owner?.all (· == comp.owner)) = false) :
    g.collectFaceDownRevealEntries owner? = #[] := by
  unfold collectFaceDownRevealEntries
  apply foldl_array_prop (fun (arr : Array (PlayerId × ObjectId × String)) => arr = #[])
  · rfl
  · intro acc o ho hacc
    have h1 := hobj o ho
    simp only [h1, Bool.false_eq_true, ↓reduceIte, hacc]
    split
    · rename_i hbf
      have hz : o.zone = .battlefield := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hbf
        exact hbf.1
      apply foldl_array_prop (fun (arr : Array (PlayerId × ObjectId × String)) => arr = #[]) _ _ #[] rfl
      intro acc2 comp hcomp hacc2
      have h2 := hmerged o ho hz comp hcomp
      simp [h2, hacc2]
    · rfl

theorem revealFaceDownObjects_eq_self_of_empty (g : Game)
    (owner? : Option PlayerId := none) (cause : EventCause := .gameRule .faceDownReveal)
    (reason : String := "")
    (hempty : g.collectFaceDownRevealEntries owner? = #[]) :
    g.revealFaceDownObjects owner? cause reason = g := by
  simp [revealFaceDownObjects, hempty]

/-- CR 708.9 / 603.10a: When called inside an open batch (as in `playerLeavesGameCoreWith`),
`revealFaceDownObjects` never mutates `g.objects` (preserving `status.faceDown` for
look-back LTB triggers when a player leaves the game). -/
theorem revealFaceDownObjects_inBatch_preserves_objects (g : Game)
    (owner? : Option PlayerId := none) (cause : EventCause := .gameRule .faceDownReveal)
    (reason : String := "") (hb : g.currentBatch.isSome = true) :
    (g.revealFaceDownObjects owner? cause reason).objects = g.objects := by
  unfold revealFaceDownObjects
  dsimp only
  split
  · rfl
  · have hstep :
        (g.revealFaceDownObjects owner? cause reason).objects = g.objects ∧
        (g.revealFaceDownObjects owner? cause reason).currentBatch.isSome = true := by
      unfold revealFaceDownObjects
      dsimp only
      split
      · exact ⟨rfl, hb⟩
      · apply foldl_array_prop
            (fun (acc : Game) => acc.objects = g.objects ∧ acc.currentBatch.isSome = true)
        · apply foldl_array_prop
              (fun (acc : Game) => acc.objects = g.objects ∧ acc.currentBatch.isSome = true)
          · exact ⟨rfl, hb⟩
          · intro acc e _ ⟨hobj, hcb⟩
            exact ⟨by rw [logMsg_objects, hobj], by rw [logMsg_currentBatch]; exact hcb⟩
        · intro acc pl _ ⟨hobj, hcb⟩
          split
          · exact ⟨hobj, hcb⟩
          · exact ⟨by rw [record_revealed_inBatch_objects _ _ _ _ _ hcb, hobj],
                   record_revealed_inBatch_currentBatch_isSome _ _ _ _ _ hcb⟩
    unfold revealFaceDownObjects at hstep
    dsimp only at hstep
    split at hstep
    · contradiction
    · exact hstep.1

theorem revealFaceDownObjects_inBatch_preserves_players (g : Game)
    (owner? : Option PlayerId := none) (cause : EventCause := .gameRule .faceDownReveal)
    (reason : String := "") (hb : g.currentBatch.isSome = true) :
    (g.revealFaceDownObjects owner? cause reason).players = g.players := by
  have hstep :
      (g.revealFaceDownObjects owner? cause reason).players = g.players ∧
      (g.revealFaceDownObjects owner? cause reason).currentBatch.isSome = true := by
    unfold revealFaceDownObjects
    dsimp only
    split
    · exact ⟨rfl, hb⟩
    · apply foldl_array_prop
          (fun (acc : Game) => acc.players = g.players ∧ acc.currentBatch.isSome = true)
      · apply foldl_array_prop
            (fun (acc : Game) => acc.players = g.players ∧ acc.currentBatch.isSome = true)
        · exact ⟨rfl, hb⟩
        · intro acc e _ ⟨hpl, hcb⟩
          exact ⟨by rw [logMsg_players, hpl], by rw [logMsg_currentBatch]; exact hcb⟩
      · intro acc pl _ ⟨hpl, hcb⟩
        split
        · exact ⟨hpl, hcb⟩
        · exact ⟨by rw [record_revealed_inBatch_players _ _ _ _ _ hcb, hpl],
                 record_revealed_inBatch_currentBatch_isSome _ _ _ _ _ hcb⟩
  exact hstep.1

private theorem logMsg_events_eq (g : Game) (msg : String) :
    (g.logMsg msg).events = g.events.push (GameEvent.engine g.turnNumber (.logMsg msg)) := by
  unfold Game.logMsg Game.change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.logMsg msg) none (fun _ _ _ h => nomatch h)]
  rfl

/-- CR 708.9 sentence 3 (owner isolation): When `revealFaceDownObjects` runs
inside an open batch for a leaving player `owner? = some p`, every newly recorded
`PlayerEvent.revealed` event has player `p` (never revealing another player's
face-down objects). -/
theorem revealFaceDownObjects_inBatch_owner_events_only_target_owner (g : Game) (p : PlayerId)
    (cause : EventCause := .gameRule .faceDownReveal) (reason : String := "")
    (hb : g.currentBatch.isSome = true) :
    ∀ ev ∈ (g.revealFaceDownObjects (some p) cause reason).events,
      ev ∈ g.events ∨
        (match ev.change with
         | .rules (.player (.revealed q _)) => q = p
         | _ => True) := by
  have hallP := collectFaceDownRevealEntries_owner_eq g p
  have hmain :
      (∀ ev ∈ (g.revealFaceDownObjects (some p) cause reason).events,
        ev ∈ g.events ∨
          (match ev.change with
           | .rules (.player (.revealed q _)) => q = p
           | _ => True)) ∧
      (g.revealFaceDownObjects (some p) cause reason).currentBatch.isSome = true := by
    unfold revealFaceDownObjects
    dsimp only
    split
    · exact ⟨fun ev hev => Or.inl hev, hb⟩
    · let entries := g.collectFaceDownRevealEntries (some p)
      have hg1 :
          (∀ ev ∈ (entries.foldl (fun acc (e : PlayerId × ObjectId × String) =>
              acc.logMsg s!"{acc.playerName e.1} reveals {e.2.2}{reason} (CR 708.9)") g).events,
            ev ∈ g.events ∨
              (match ev.change with
               | .rules (.player (.revealed q _)) => q = p
               | _ => True)) ∧
          (entries.foldl (fun acc (e : PlayerId × ObjectId × String) =>
              acc.logMsg s!"{acc.playerName e.1} reveals {e.2.2}{reason} (CR 708.9)") g).currentBatch.isSome = true := by
        apply foldl_array_prop
            (fun (acc : Game) =>
              (∀ ev ∈ acc.events, ev ∈ g.events ∨
                (match ev.change with | .rules (.player (.revealed q _)) => q = p | _ => True)) ∧
              acc.currentBatch.isSome = true)
        · exact ⟨fun ev hev => Or.inl hev, hb⟩
        · intro acc e _ ⟨hacc, hcb⟩
          refine ⟨?_, by rw [logMsg_currentBatch]; exact hcb⟩
          intro ev hev
          rw [logMsg_events_eq] at hev
          rcases Array.mem_push.mp hev with hev | rfl
          · exact hacc ev hev
          · exact Or.inr trivial
      apply foldl_array_prop
          (fun (acc : Game) =>
            (∀ ev ∈ acc.events, ev ∈ g.events ∨
              (match ev.change with | .rules (.player (.revealed q _)) => q = p | _ => True)) ∧
            acc.currentBatch.isSome = true)
      · exact hg1
      · intro acc pl _ ⟨hacc, hcb⟩
        split
        · exact ⟨hacc, hcb⟩
        · rename_i hne
          have hidsEmptyOfNe : pl.id ≠ p →
              entries.foldl (fun accIds (e : PlayerId × ObjectId × String) =>
                if e.1 == pl.id && !accIds.contains e.2.1 then accIds.push e.2.1 else accIds) #[] = #[] := by
            intro hnePl
            apply foldl_array_prop (fun (accIds : Array ObjectId) => accIds = #[])
            · rfl
            · intro accIds e he haccIds
              have hep : e.1 = p := hallP e he
              have hbeq : (e.1 == pl.id) = false := by
                rw [hep]
                cases h : (p == pl.id) with
                | false => rfl
                | true => exact absurd (beq_iff_eq.mp h).symm hnePl
              simp [hbeq, haccIds]
          have hplEq : pl.id = p := by
            cases hdec : (pl.id == p) with
            | true => exact beq_iff_eq.mp hdec
            | false =>
              exfalso
              have hnePl : pl.id ≠ p := by
                intro heq; subst heq; simp at hdec
              have hemp := hidsEmptyOfNe hnePl
              exact hne (by
                have hemp' :
                    Array.foldl (fun (accIds : Array ObjectId) (x : PlayerId × ObjectId × String) =>
                      if (x.1 == pl.id && !accIds.contains x.2.1) = true then accIds.push x.2.1 else accIds)
                      #[] (g.collectFaceDownRevealEntries (some p)) = #[] := hemp
                rw [hemp']
                rfl)
          refine ⟨?_, record_revealed_inBatch_currentBatch_isSome _ _ _ _ _ hcb⟩
          intro ev hev
          rcases record_revealed_inBatch_events acc acc.turnNumber pl.id _ (some cause) hcb with
            ⟨cause', bid, hevs⟩
          rw [hevs] at hev
          rcases Array.mem_push.mp hev with hev | rfl
          · exact hacc ev hev
          · exact Or.inr hplEq
  exact hmain.1

end Game
end Mtg.Engine
