import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.Effect
import Mtg.Engine.Game.Interpreter.ContStep
import Mtg.Engine.Proofs.CardAstExprFold

/-!
# CR 701.48 Learn Contracts (`Mtg.Engine.Proofs.RulesLearn`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 701.48**
(sole subrule **CR 701.48a**: *"‘Learn’ means ‘You may discard a card. If you do,
draw a card. If you didn’t discard a card, you may reveal a Lesson card you own
from outside the game and put it into your hand.’"*), together with its
interactions with CR 108.2 / 707.10 (copy exclusion), CR 108.2b / 111.6
(token exclusion), CR 205.3k (Lesson spell subtype), CR 400.11b (outside the
game), CR 605.1a (mana-ability library-movement exclusion), CR 612.2 / 613.1c
(Layer-3 text changes), CR 614.1a / 614.4 / 614.6 (graveyard learn replacements,
e.g. *Retriever Phoenix*), CR 701.9c (discard replacement redirects), CR 701.20a
(revealing), CR 712.6a (front-face characteristics outside the game), CR 724.5b
(controlled-player outside-the-game prohibition), and CR 800.4a (departed-player
skipping):

- **Card AST, `AstTransform`, Layer-3 `HasTextChange`, & CR 605.1a**:
  - `learn_applyTextChanges`, `learn_applyTextChanges_empty`,
    `replaceLearnReturnSelf_applyTextChanges_empty`
  - `mapPlayerOp_learn`, `substX_mapPlayerOp_learn`, `mapStaticReplacementSpec_replaceLearnReturnSelf`
  - `movesToOrFromLibrary_learn_zero`, `movesToOrFromLibrary_learn_const_pos`,
    `movesToOrFromLibrary_learn_chosenX` (CR 605.1a)
  - `learn_doesNothing_false`
- **CR 701.48a / 108.2 / 108.2b / 111.6 / 205.3k / 400.11b / 707.10 / 712.6a Outside-the-Game Lesson Eligibility**:
  - `isOutsideLessonCard_iff`, `isOutsideLessonCard_false_of_ne_zone`,
    `isOutsideLessonCard_false_of_ne_owner`, `isOutsideLessonCard_false_of_token`,
    `isOutsideLessonCard_false_of_copy`, `isOutsideLessonCard_false_of_not_lesson`
  - `mem_outsideLessonCards_iff`, `mem_outsideLessonCardIds_iff`
- **CR 724.5b Controlled-Player Outside-the-Game Prohibition**:
  - `canLearnOutsideLesson_eq_true_of_not_controlled`,
    `canLearnOutsideLesson_eq_false_of_controlled`
- **CR 614.1a / 614.4 Graveyard Learn Replacement Discovery**:
  - `learnReplacementEntries_empty_of_no_player`,
    `learnReplacementEntries_empty_of_empty_graveyard`,
    `learnReplacementOptional?_replaceLearnReturnSelf_uncond_you`,
    `learnReplacementOptional?_none_of_cond_false`,
    `learnReplacementEntries_mem_sound`
- **Multi-Round Learn Queue Expansion (`Game.buildLearnQueue`)**:
  - `buildLearnQueue_zero`, `buildLearnQueue_empty`, `buildLearnQueue_singleton_one`,
    `buildLearnQueue_size`
- **CR 701.48a / 614.6 / 701.9c / 724.5b / 800.4a Continuation State Machine
  (`Game.stepLearnCont`, `Game.deliverObjectsChoice`, `Game.deliverInterpDecline`)**:
  - `stepLearnCont_done`, `stepLearnCont_departed_skips`
  - `stepLearnCont_phase0_no_replacements`, `stepLearnCont_phase0_with_replacements`
  - `stepLearnCont_phase1_decline`
  - `stepLearnCont_phase2_empty_hand_skips_discard`,
    `stepLearnCont_phase2_nonempty_hand_prompts_discard`
  - `stepLearnCont_phase3_decline_advances_to_lesson`,
    `stepLearnCont_phase3_chosen_discards_and_tracks_count`
  - `stepLearnCont_phase4_discarded_draws_and_skips_lesson`,
    `stepLearnCont_phase4_not_discarded_advances_to_lesson`
  - `stepLearnCont_phase5_controlled_blocks_outside`,
    `stepLearnCont_phase5_no_lessons`, `stepLearnCont_phase5_with_lessons`
  - `stepLearnCont_phase6_decline_preserves_state`,
    `stepLearnCont_phase6_ineligible_preserves_state`,
    `stepLearnCont_phase6_chosen_valid_reveals_and_moves`
  - `deliverObjectsChoice_learnStep`, `deliverInterpDecline_learnStep`
-/

namespace Mtg.Engine.Proofs.RulesLearn

open Mtg.Engine

private local instance instLawfulBEqObjectIdLN : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqPlayerIdLN : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqZoneLN : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | (rename_i x y; change (x == y) = true at h; exact congrArg _ (beq_iff_eq.mp h))
      | (change false = true at h; cases h)
  rfl {a} := by
    cases a <;> first | rfl | (rename_i x; exact beq_self_eq_true x)

/-! ### Card AST, `AstTransform`, Layer-3 `HasTextChange`, & CR 605.1a -/

/-- Layer-3 text changes propagate functorially into both `who` and `times` of
`PlayerOp.learn` (CR 612.2 / 613.1c). -/
theorem learn_applyTextChanges (tcs : Array TextChange)
    (who : PlayerExpr) (times : ValueExpr) :
    HasTextChange.applyTextChanges tcs (PlayerOp.learn who times) =
      PlayerOp.learn (HasTextChange.applyTextChanges tcs who)
        (HasTextChange.applyTextChanges tcs times) := by
  change (if tcs.isEmpty then PlayerOp.learn who times
    else PlayerOp.learn (HasTextChange.applyTextChanges tcs who)
      (HasTextChange.applyTextChanges tcs times)) = _
  split
  · rename_i h
    simp [HasTextChange.applyTextChanges, h]
  · rfl

/-- Empty Layer-3 text changes leave `PlayerOp.learn` unchanged. -/
theorem learn_applyTextChanges_empty (who : PlayerExpr) (times : ValueExpr) :
    HasTextChange.applyTextChanges #[] (PlayerOp.learn who times) =
      PlayerOp.learn who times := rfl

/-- Empty Layer-3 text changes leave `StaticReplacementSpec.replaceLearnReturnSelf` unchanged. -/
theorem replaceLearnReturnSelf_applyTextChanges_empty
    (who : PlayerFilter) (optional : Bool) :
    HasTextChange.applyTextChanges #[]
      (StaticReplacementSpec.replaceLearnReturnSelf who optional) =
      StaticReplacementSpec.replaceLearnReturnSelf who optional := rfl

/-- `AstTransform.mapPlayerOp` transforms `who` and `times` of `PlayerOp.learn` functorially. -/
theorem mapPlayerOp_learn (tr : AstTransform)
    (who : PlayerExpr) (times : ValueExpr) :
    tr.mapPlayerOp (.learn who times) =
      .learn (tr.expr.mapPlayerExpr who) (tr.expr.mapValueExpr times) := rfl

/-- Substituting `ValueExpr.chosenX` via `AstTransform` replaces `chosenX` inside `PlayerOp.learn`. -/
theorem substX_mapPlayerOp_learn (xVal : ValueExpr) :
    ({ expr := { onValueExpr := fun | .chosenX => xVal | v => v } } : AstTransform).mapPlayerOp
        (.learn .you .chosenX) =
      .learn .you xVal := by
  simp [AstTransform.mapPlayerOp, ExprTransform.mapPlayerExpr, ExprTransform.mapValueExpr,
    ExprTransform.mapPlayerExprLeaf, ExprTransform.mapValueExprLeaf, ExprFold.valueExprSingleObj?]

/-- `AstTransform.mapStaticReplacementSpec` transforms `who` of
`StaticReplacementSpec.replaceLearnReturnSelf` functorially. -/
theorem mapStaticReplacementSpec_replaceLearnReturnSelf (tr : AstTransform)
    (who : PlayerFilter) (optional : Bool) :
    tr.mapStaticReplacementSpec (.replaceLearnReturnSelf who optional) =
      .replaceLearnReturnSelf (tr.expr.mapPlayerFilter who) optional := by
  simp [AstTransform.mapStaticReplacementSpec, AstTransform.mapStaticReplacementSpecLeaf]

/-- CR 605.1a: Learning `0` times is a no-op and never moves a card to or from a library. -/
theorem movesToOrFromLibrary_learn_zero (who : PlayerExpr) :
    Instruction.movesToOrFromLibrary (.player (.learn who (.const 0))) = false := by
  have hpres : Instruction.movesToOrFromLibraryFold.expr.Preserves Eq :=
    { refl := fun _ => rfl
      trans := fun _ _ _ h1 h2 => h1.trans h2
      onVar := fun _ _ => rfl
      onObjectRef := fun _ _ => rfl
      onPlayerExpr := fun _ _ => rfl
      onObjectPred := fun _ _ => rfl
      onObjectExpr := fun _ _ => rfl
      onValueExpr := fun _ _ => rfl
      onManaSpentPred := fun _ _ => rfl
      onEventHistoryPred := fun _ _ => rfl
      onCondition := fun _ _ => rfl }
  unfold Instruction.movesToOrFromLibrary
  simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
    Instruction.movesToOrFromLibraryFold, AstFold.foldPlayerOp, Bool.false_or]
  have hw : false = ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false who :=
    ExprFold.foldPlayerExpr_rel hpres false who
  rw [← hw]
  change (if false then false else ({ shortCircuit := id } : ExprFold Bool).foldValueExpr false (.const 0)) = false
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact (ExprFold.foldValueExpr_rel hpres false (.const 0)).symm

/-- CR 605.1a: Because CR 701.48a Learn includes `"If you do, draw a card"`, learning a positive
constant number of times moves a card from a library and disqualifies an activated ability from
being a mana ability. -/
theorem movesToOrFromLibrary_learn_const_pos (who : PlayerExpr) (n : Nat) (hn : n ≠ 0) :
    Instruction.movesToOrFromLibrary (.player (.learn who (.const (Int.ofNat n)))) = true := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k =>
    simp only [Instruction.movesToOrFromLibrary, Instruction.movesToOrFromLibraryFold,
      AstFold.foldInstruction, AstFold.foldInstructionLeaf, Bool.false_or]
    change (if true then true else _) = true
    rfl

/-- CR 605.1a: Learning `X` times includes a card-draw instruction, so
`Instruction.movesToOrFromLibrary` returns `true`. -/
theorem movesToOrFromLibrary_learn_chosenX (who : PlayerExpr) :
    Instruction.movesToOrFromLibrary (.player (.learn who .chosenX)) = true := by
  simp [Instruction.movesToOrFromLibrary, Instruction.movesToOrFromLibraryFold,
    AstFold.foldInstruction, AstFold.foldInstructionLeaf]
  left; rfl

/-- `PlayerOp.learn` is not a structural no-op (`Instruction.doesNothing = false`). -/
theorem learn_doesNothing_false (who : PlayerExpr) (times : ValueExpr) :
    Instruction.doesNothing (.player (.learn who times)) = false := by
  simp [Instruction.doesNothing]

/-! ### CR 701.48a / 108.2 / 108.2b / 111.6 / 205.3k / 400.11b / 707.10 / 712.6a Outside-the-Game Lesson Eligibility -/

/-- Exact characterization of `Game.isOutsideLessonCard`: `o` is outside the game for `p`,
owned by `p`, a physical card (neither token per CR 108.2b / 111.6 nor copy per CR 108.2 / 707.10),
and has the `Lesson` spell subtype on its front face (CR 205.3k / 712.6a). -/
theorem isOutsideLessonCard_iff (p : PlayerId) (o : GameObject) :
    Game.isOutsideLessonCard p o = true ↔
      o.zone = .outside p ∧ o.owner = p ∧ Game.isDiscardableCard o = true ∧
        o.printed.subtypes.contains .lesson = true := by
  simp [Game.isOutsideLessonCard, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Any object not in `Zone.outside p` (including battlefield, hand, library, graveyard,
exile, stack, command, or another player's outside-the-game zone) is ineligible for Learn. -/
theorem isOutsideLessonCard_false_of_ne_zone (p : PlayerId) (o : GameObject)
    (hz : o.zone ≠ .outside p) :
    Game.isOutsideLessonCard p o = false := by
  cases h : Game.isOutsideLessonCard p o
  · rfl
  · exfalso; exact hz ((isOutsideLessonCard_iff p o).mp h).1

/-- Cards owned by another player `q ≠ p` are ineligible for `p` to learn (CR 701.48a:
*"a Lesson card you own from outside the game"*). -/
theorem isOutsideLessonCard_false_of_ne_owner (p : PlayerId) (o : GameObject)
    (ho : o.owner ≠ p) :
    Game.isOutsideLessonCard p o = false := by
  cases h : Game.isOutsideLessonCard p o
  · rfl
  · exfalso; exact ho ((isOutsideLessonCard_iff p o).mp h).2.1

/-- Tokens (`o.printed.isToken = true`, CR 108.2b / 111.6) cannot be chosen as Lesson cards from
outside the game. -/
theorem isOutsideLessonCard_false_of_token (p : PlayerId) (o : GameObject)
    (htok : o.printed.isToken = true) :
    Game.isOutsideLessonCard p o = false := by
  simp [Game.isOutsideLessonCard, Game.isDiscardableCard, htok]

/-- Copies (`o.isCopy = true`, CR 108.2 / 707.10) cannot be chosen as Lesson cards from outside the game. -/
theorem isOutsideLessonCard_false_of_copy (p : PlayerId) (o : GameObject)
    (hcopy : o.isCopy = true) :
    Game.isOutsideLessonCard p o = false := by
  simp [Game.isOutsideLessonCard, Game.isDiscardableCard, hcopy]

/-- Cards whose printed front face lacks `CardSubtype.lesson` (including Changeling creatures
per CR 205.3k and DFCs whose back face only is a Lesson per CR 712.6a) are excluded. -/
theorem isOutsideLessonCard_false_of_not_lesson (p : PlayerId) (o : GameObject)
    (hnot : o.printed.subtypes.contains .lesson = false) :
    Game.isOutsideLessonCard p o = false := by
  simp [Game.isOutsideLessonCard, hnot]

/-- Exact membership characterization of `Game.outsideLessonCards`. -/
theorem mem_outsideLessonCards_iff (g : Game) (p : PlayerId) (o : GameObject) :
    o ∈ g.outsideLessonCards p ↔ o ∈ g.objects ∧ Game.isOutsideLessonCard p o = true := by
  simp only [Game.outsideLessonCards, Game.outsideCards, Array.mem_filter]
  constructor
  · rintro ⟨⟨hmem, _⟩, hles⟩
    exact ⟨hmem, hles⟩
  · rintro ⟨hmem, hles⟩
    have hz : (o.zone == .outside p) = true := by
      have := ((isOutsideLessonCard_iff p o).mp hles).1
      simp [this]
    exact ⟨⟨hmem, hz⟩, hles⟩

/-- Exact membership characterization of `Game.outsideLessonCardIds`. -/
theorem mem_outsideLessonCardIds_iff (g : Game) (p : PlayerId) (id : ObjectId) :
    id ∈ g.outsideLessonCardIds p ↔
      ∃ o ∈ g.objects, o.id = id ∧ Game.isOutsideLessonCard p o = true := by
  simp only [Game.outsideLessonCardIds, Array.mem_map, mem_outsideLessonCards_iff]
  constructor
  · rintro ⟨o, ⟨hmem, hles⟩, rfl⟩
    exact ⟨o, hmem, rfl, hles⟩
  · rintro ⟨o, hmem, rfl, hles⟩
    exact ⟨o, ⟨hmem, hles⟩, rfl⟩

/-! ### CR 724.5b Controlled-Player Outside-the-Game Prohibition -/

/-- When no other player controls `p`, `p` may choose a Lesson card from outside the game
(CR 701.48a / 724.5b). -/
theorem canLearnOutsideLesson_eq_true_of_not_controlled (g : Game) (p : PlayerId)
    (hctrl : g.controllingPlayerOf? p = none) :
    g.canLearnOutsideLesson p = true := by
  simp [Game.canLearnOutsideLesson, Game.canChooseOutsideGame, hctrl]

/-- CR 724.5b: When another player `ctrl ≠ p` controls `p`, `ctrl` cannot have `p` choose a
Lesson card from outside the game during Learn. -/
theorem canLearnOutsideLesson_eq_false_of_controlled (g : Game) (p ctrl : PlayerId)
    (hctrl : g.controllingPlayerOf? p = some ctrl) (hne : ctrl ≠ p) :
    g.canLearnOutsideLesson p = false := by
  simp [Game.canLearnOutsideLesson, Game.canChooseOutsideGame, hctrl, hne]

/-! ### CR 614.1a / 614.4 Graveyard Learn Replacement Discovery -/

/-- A missing player has no graveyard learn-replacement entries. -/
theorem learnReplacementEntries_empty_of_no_player (g : Game) (p : PlayerId)
    (hnone : g.findPlayer? p = none) :
    g.learnReplacementEntries p = #[] := by
  simp [Game.learnReplacementEntries, hnone]

/-- A player with an empty graveyard has no graveyard learn-replacement entries (CR 614.4). -/
theorem learnReplacementEntries_empty_of_empty_graveyard (g : Game) (p : PlayerId)
    (pl : Player) (hpl : g.findPlayer? p = some pl) (hgy : pl.graveyard = #[]) :
    g.learnReplacementEntries p = #[] := by
  simp [Game.learnReplacementEntries, hpl, hgy]

/-- An unconditional `StaticReplacementSpec.replaceLearnReturnSelf .you optional` replacement
matches a living player `p` and returns `some optional` (CR 614.1a / 701.48a). -/
theorem learnReplacementOptional?_replaceLearnReturnSelf_uncond_you
    (g : Game) (p : PlayerId) (o : GameObject) (optional : Bool)
    (hlive : g.stillInGame p = true) :
    g.learnReplacementOptional? p o
      (.replacement none (.replaceLearnReturnSelf .you optional)) = some optional := by
  have hpf : EvalExpr.matchesPlayerFilter g { controller := p, sourceId := some o.id } .you p = true := by
    unfold EvalExpr.matchesPlayerFilter EvalExpr.matchesPlayerFilterWith EvalExpr.defaultEvalFuel
    rw [EvalExpr.matchesPlayerFilterFuel.eq_def]
    change ((false || (EvalExpr.boardState g { controller := p, sourceId := some o.id }).stillInGame p) &&
      EvalExpr.matchesPlayerRelation (EvalExpr.boardState g { controller := p, sourceId := some o.id })
        { controller := p, sourceId := some o.id } .you p false &&
      EvalExpr.evalPlayerPredFuel EvalExpr.fullOps g { controller := p, sourceId := some o.id } p .any false 4095) = true
    have hst : EvalExpr.boardState g { controller := p, sourceId := some o.id } = g := rfl
    rw [hst]
    rw [EvalExpr.evalPlayerPredFuel.eq_def]
    simp [EvalExpr.matchesPlayerRelation, EvalExpr.evalPlayerPredLeaf, hst, hlive]
  simp [Game.learnReplacementOptional?, StaticReplacementSpec.flatten, hpf]

/-- A conditional learn replacement whose condition evaluates to `false` (for example,
*Retriever Phoenix* while not in your graveyard) does not apply (CR 614.4). -/
theorem learnReplacementOptional?_none_of_cond_false
    (g : Game) (p : PlayerId) (o : GameObject) (cond : Condition)
    (spec : StaticReplacementSpec)
    (hfalse : EvalExpr.evalCondition g { controller := p, sourceId := some o.id } cond = false) :
    g.learnReplacementOptional? p o (.replacement (some cond) spec) = none := by
  simp [Game.learnReplacementOptional?, hfalse]

/-- Every `(cid, opt)` returned by `Game.learnReplacementEntries` is a real card in `p`'s
graveyard owned by `p` (CR 614.4). -/
theorem learnReplacementEntries_mem_sound (g : Game) (p : PlayerId)
    (cid : ObjectId) (opt : Bool)
    (hmem : (cid, opt) ∈ g.learnReplacementEntries p) :
    ∃ pl o, g.findPlayer? p = some pl ∧ cid ∈ pl.graveyard ∧
      g.findObject? cid = some o ∧ o.zone = .graveyard p ∧ o.owner = p ∧
      Game.isDiscardableCard o = true := by
  unfold Game.learnReplacementEntries at hmem
  cases hpl : g.findPlayer? p with
  | none => simp [hpl] at hmem
  | some pl =>
    simp only [hpl, Array.mem_filterMap] at hmem
    rcases hmem with ⟨cid', hcid_mem, hres⟩
    cases hobj : g.findObject? cid' with
    | none => simp [hobj] at hres
    | some o =>
      simp only [hobj] at hres
      split at hres
      · rename_i hcond
        split at hres
        · contradiction
        · injection hres with hpair
          have hcid_eq : cid' = cid := (Prod.mk.inj hpair).1
          subst hcid_eq
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          exact ⟨pl, o, rfl, hcid_mem, hobj, hcond.1.1, hcond.1.2, hcond.2⟩
      · contradiction

/-! ### Multi-Round Learn Queue Expansion (`Game.buildLearnQueue`) -/

private theorem foldl_push_size (acc : Array PlayerId) (p : PlayerId) (xs : List Nat) :
    (xs.foldl (fun a _ => a.push p) acc).size = acc.size + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (acc.push p), Array.size_push]
    omega

private theorem foldl_push_nil (acc : Array PlayerId) (p : PlayerId) :
    ((List.range 0).foldl (fun a _ => a.push p) acc) = acc := rfl

/-- Learning `0` times produces an empty learn queue. -/
theorem buildLearnQueue_zero (pids : Array PlayerId) :
    Game.buildLearnQueue pids 0 = #[] := by
  unfold Game.buildLearnQueue
  rw [← Array.foldl_toList]
  have h : ∀ (l : List PlayerId) (acc : Array PlayerId),
      l.foldl (fun a p => (List.range 0).foldl (fun x _ => x.push p) a) acc = acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons _ tl ih => intro acc; exact ih acc
  exact h pids.toList #[]

/-- An empty player list produces an empty learn queue for any `times`. -/
theorem buildLearnQueue_empty (times : Nat) :
    Game.buildLearnQueue #[] times = #[] := rfl

/-- Single player learning once produces the singleton queue `#[p]`. -/
theorem buildLearnQueue_singleton_one (p : PlayerId) :
    Game.buildLearnQueue #[p] 1 = #[p] := rfl

/-- Queue length equals `pids.size * times` (each player learns `times` consecutive times). -/
theorem buildLearnQueue_size (pids : Array PlayerId) (times : Nat) :
    (Game.buildLearnQueue pids times).size = pids.size * times := by
  unfold Game.buildLearnQueue
  rw [← Array.foldl_toList]
  have h : ∀ (l : List PlayerId) (acc : Array PlayerId),
      (l.foldl (fun a p => (List.range times).foldl (fun x _ => x.push p) a) acc).size =
        acc.size + l.length * times := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p tl ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, foldl_push_size, List.length_range]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  simpa using h pids.toList #[]

/-! ### CR 701.48a / 614.6 / 701.9c / 724.5b / 800.4a Continuation State Machine -/

private theorem logMsg_objects (g : Game) (msg : String) :
    (g.logMsg msg).objects = g.objects := rfl

private theorem logMsg_players (g : Game) (msg : String) :
    (g.logMsg msg).players = g.players := rfl

private theorem logMsg_pending (g : Game) (msg : String) :
    (g.logMsg msg).pending = g.pending := rfl

private theorem beginResolutionChoice_pending (g : Game) (p : PlayerId)
    (ch : ResolutionChoice) (msg : String) :
    (g.beginResolutionChoice p ch msg).pending = .resolutionChoice p ch := by
  unfold Game.beginResolutionChoice
  split
  · split
    · rfl
    · exact logMsg_pending _ msg
  · split
    · rfl
    · exact logMsg_pending _ msg

/-- When all entries in `learnQueue` have been processed (`learnQueue[idx]? = none`),
`stepLearnCont` delivers `{ succeeded := didLearn }` without pushing another learn frame. -/
theorem stepLearnCont_done (g : Game) (ctx : InterpCtx) (q : Array Instruction) (pc : Nat)
    (stack : Array InterpCont) (learnQueue : Array PlayerId) (idx phase discardsBefore : Nat)
    (didLearn : Bool) (cause : EventCause) (chosenIds? : Option (Array ObjectId))
    (hdone : learnQueue[idx]? = none) :
    g.stepLearnCont ctx q pc stack learnQueue idx phase discardsBefore didLearn cause chosenIds? =
      let r := Game.deliverStepOutcomeOverride g stack { succeeded := didLearn }
      (r.1, { ctx := ctx, queue := q, pc := pc, stack := r.2 }) := by
  simp [Game.stepLearnCont, hdone]

/-- CR 800.4a: If the queued player `p` has left the game, `stepLearnCont` leaves the game state
unchanged and advances cleanly to `idx + 1` at phase `0`. -/
theorem stepLearnCont_departed_skips (g : Game) (ctx : InterpCtx) (q : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx phase discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (chosenIds? : Option (Array ObjectId)) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hdead : g.stillInGame p = false) :
    g.stepLearnCont ctx q pc stack learnQueue idx phase discardsBefore didLearn cause chosenIds? =
      (g, { ctx := ctx, queue := q, pc := pc
            stack := stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 didLearn cause none)) }) := by
  simp [Game.stepLearnCont, hget, hdead]

/-- Phase `0` with no active graveyard learn replacements skips straight to phase `2`
(optional discard step) without modifying `g`. -/
theorem stepLearnCont_phase0_no_replacements (g : Game) (ctx : InterpCtx) (q : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (chosenIds? : Option (Array ObjectId)) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true)
    (hrepl : g.learnReplacementEntries p = #[]) :
    g.stepLearnCont ctx q pc stack learnQueue idx 0 discardsBefore didLearn cause chosenIds? =
      (g, { ctx := ctx, queue := q, pc := pc
            stack := stack.push (.ext (.learnStep learnQueue idx 2 0 didLearn cause none)) }) := by
  simp [Game.stepLearnCont, hget, hlive, hrepl]

/-- Phase `0` with non-empty graveyard learn replacements prompts `p` with a `.chooseObjects`
prompt scoped to `.graveyard` and advances to phase `1` (CR 614.1a / 614.4). -/
theorem stepLearnCont_phase0_with_replacements (g : Game) (ctx : InterpCtx) (q : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (chosenIds? : Option (Array ObjectId)) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true)
    (hrepl : (g.learnReplacementEntries p).isEmpty = false) :
    let res := g.stepLearnCont ctx q pc stack learnQueue idx 0 discardsBefore didLearn cause chosenIds?
    res.2.stack = stack.push (.ext (.learnStep learnQueue idx 1 0 didLearn cause none)) ∧
      ∃ spec, res.1.pending = .resolutionChoice p (.chooseObjects spec) ∧
        spec.candidates = (g.learnReplacementEntries p).map Prod.fst ∧
        spec.liveZone? = some .graveyard ∧
        spec.action = .resumeInterp := by
  simp only [Game.stepLearnCont, hget, hlive, hrepl, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true]
  refine ⟨trivial, _, beginResolutionChoice_pending _ _ _ _, rfl, rfl, rfl⟩

/-- Phase `1` decline (`chosenIds? = some #[]`) falls through to phase `2` (normal CR 701.48a
learn) without returning any card from the graveyard. -/
theorem stepLearnCont_phase1_decline (g : Game) (ctx : InterpCtx) (q : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true) :
    let res := g.stepLearnCont ctx q pc stack learnQueue idx 1 discardsBefore didLearn cause (some #[])
    res.1.objects = g.objects ∧ res.1.players = g.players ∧
      res.2.stack = stack.push (.ext (.learnStep learnQueue idx 2 0 didLearn cause none)) := by
  simp [Game.stepLearnCont, hget, hlive, logMsg_objects, logMsg_players]

/-- CR 701.48a: When `p` has no discardable cards in hand, phase `2` skips the discard prompt
and proceeds directly to phase `5` (optional Lesson from outside the game) without altering `g`. -/
theorem stepLearnCont_phase2_empty_hand_skips_discard (g : Game) (ctx : InterpCtx)
    (q : Array Instruction) (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (chosenIds? : Option (Array ObjectId)) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true)
    (hempty : g.discardableHandIds p = #[]) :
    g.stepLearnCont ctx q pc stack learnQueue idx 2 discardsBefore didLearn cause chosenIds? =
      (g, { ctx := ctx, queue := q, pc := pc
            stack := stack.push (.ext (.learnStep learnQueue idx 5 0 didLearn cause none)) }) := by
  simp [Game.stepLearnCont, hget, hlive, hempty]

/-- CR 701.48a: When `p` has at least one discardable card in hand, phase `2` opens an optional
`0..1` `.chooseObjects` discard prompt (`liveZone? = some .hand`, `acceptDiscardAlias = true`)
and transitions to phase `3`. -/
theorem stepLearnCont_phase2_nonempty_hand_prompts_discard (g : Game) (ctx : InterpCtx)
    (q : Array Instruction) (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (chosenIds? : Option (Array ObjectId)) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true)
    (hne : (g.discardableHandIds p).isEmpty = false) :
    let res := g.stepLearnCont ctx q pc stack learnQueue idx 2 discardsBefore didLearn cause chosenIds?
    res.2.stack = stack.push (.ext (.learnStep learnQueue idx 3 0 didLearn cause none)) ∧
      ∃ spec, res.1.pending = .resolutionChoice p (.chooseObjects spec) ∧
        spec.candidates = g.discardableHandIds p ∧
        spec.policy = .range 0 1 true ∧
        spec.acceptDiscardAlias = true ∧
        spec.liveZone? = some .hand ∧
        spec.action = .resumeInterp := by
  simp only [Game.stepLearnCont, hget, hlive, hne, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  refine ⟨trivial, _, beginResolutionChoice_pending _ _ _ _, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 701.48a: Declining to discard in phase `3` (`chosenIds? = some #[]`) does not draw a card,
preserves `objects`/`players`, and transitions directly to phase `5` (Lesson step). -/
theorem stepLearnCont_phase3_decline_advances_to_lesson (g : Game) (ctx : InterpCtx)
    (q : Array Instruction) (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true) :
    let res := g.stepLearnCont ctx q pc stack learnQueue idx 3 discardsBefore didLearn cause (some #[])
    res.1.objects = g.objects ∧ res.1.players = g.players ∧
      res.2.stack = stack.push (.ext (.learnStep learnQueue idx 5 0 didLearn cause none)) := by
  simp [Game.stepLearnCont, hget, hlive, logMsg_objects, logMsg_players]

/-- CR 701.48a / 701.9: Choosing a card `cid` in phase `3` invokes `discardFromHand p cid` and
records `discardsBefore` in phase `4` so post-replacement discard checks remain pause-safe. -/
theorem stepLearnCont_phase3_chosen_discards_and_tracks_count (g : Game) (ctx : InterpCtx)
    (q : Array Instruction) (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (p : PlayerId) (cid : ObjectId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true) :
    g.stepLearnCont ctx q pc stack learnQueue idx 3 discardsBefore didLearn cause (some #[cid]) =
      (g.discardFromHand p cid (cause := some cause),
        { ctx := ctx, queue := q, pc := pc
          stack := stack.push (.ext (.learnStep learnQueue idx 4
            (GameEvent.discards g.events g.turnNumber p) didLearn cause none)) }) := by
  simp [Game.stepLearnCont, hget, hlive]

/-- CR 701.48a / 701.9c: When `p` actually discarded a card (`discards > discardsBefore`,
including when a replacement redirected the discarded card), phase `4` draws 1 card and
advances straight to `idx + 1` (skipping the outside-the-game Lesson branch entirely). -/
theorem stepLearnCont_phase4_discarded_draws_and_skips_lesson (g : Game) (ctx : InterpCtx)
    (q : Array Instruction) (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (chosenIds? : Option (Array ObjectId)) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true)
    (hdisc : GameEvent.discards g.events g.turnNumber p > discardsBefore) :
    g.stepLearnCont ctx q pc stack learnQueue idx 4 discardsBefore didLearn cause chosenIds? =
      (g.draw p 1 (cause := some cause),
        { ctx := ctx, queue := q, pc := pc
          stack := stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none)) }) := by
  simp [Game.stepLearnCont, hget, hlive, hdisc]

/-- CR 701.48a: When no discard actually occurred (`discards ≤ discardsBefore`), phase `4`
does not draw a card and transitions to phase `5` (optional Lesson from outside the game). -/
theorem stepLearnCont_phase4_not_discarded_advances_to_lesson (g : Game) (ctx : InterpCtx)
    (q : Array Instruction) (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (chosenIds? : Option (Array ObjectId)) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true)
    (hnodisc : GameEvent.discards g.events g.turnNumber p ≤ discardsBefore) :
    g.stepLearnCont ctx q pc stack learnQueue idx 4 discardsBefore didLearn cause chosenIds? =
      (g, { ctx := ctx, queue := q, pc := pc
            stack := stack.push (.ext (.learnStep learnQueue idx 5 0 didLearn cause none)) }) := by
  have hnot : ¬ (GameEvent.discards g.events g.turnNumber p > discardsBefore) :=
    Nat.not_lt.mpr hnodisc
  simp [Game.stepLearnCont, hget, hlive, hnot]

/-- CR 724.5b: When another player controls `p` (`canLearnOutsideLesson p = false`), phase `5`
neither materializes `p`'s sideboard nor prompts for a Lesson, advancing directly to `idx + 1`. -/
theorem stepLearnCont_phase5_controlled_blocks_outside (g : Game) (ctx : InterpCtx)
    (q : Array Instruction) (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (chosenIds? : Option (Array ObjectId)) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true)
    (hctrl : g.canLearnOutsideLesson p = false) :
    let res := g.stepLearnCont ctx q pc stack learnQueue idx 5 discardsBefore didLearn cause chosenIds?
    res.1.objects = g.objects ∧ res.1.players = g.players ∧ res.1.pending = g.pending ∧
      res.2.stack = stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none)) := by
  simp [Game.stepLearnCont, hget, hlive, hctrl, logMsg_objects, logMsg_players, logMsg_pending]

/-- CR 701.48a: When `p` may choose from outside the game and has no Lesson cards after
materializing their sideboard, phase `5` completes this learn cleanly without prompting. -/
theorem stepLearnCont_phase5_no_lessons (g : Game) (ctx : InterpCtx)
    (q : Array Instruction) (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (chosenIds? : Option (Array ObjectId)) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true)
    (hcan : g.canLearnOutsideLesson p = true)
    (hnolesson : (g.materializeSideboard p).outsideLessonCardIds p = #[]) :
    let res := g.stepLearnCont ctx q pc stack learnQueue idx 5 discardsBefore didLearn cause chosenIds?
    res.1.pending = (g.materializeSideboard p).pending ∧
      res.2.stack = stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none)) := by
  simp [Game.stepLearnCont, hget, hlive, hcan, hnolesson, logMsg_pending]

/-- CR 701.48a / 400.11b: When `p` may choose from outside the game and has at least one Lesson
card after materializing their sideboard, phase `5` opens an optional `0..1` `.chooseObjects`
prompt (`liveZone? = some .outside`) over those exact Lesson card IDs and transitions to phase `6`. -/
theorem stepLearnCont_phase5_with_lessons (g : Game) (ctx : InterpCtx)
    (q : Array Instruction) (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (chosenIds? : Option (Array ObjectId)) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true)
    (hcan : g.canLearnOutsideLesson p = true)
    (hhas : ((g.materializeSideboard p).outsideLessonCardIds p).isEmpty = false) :
    let res := g.stepLearnCont ctx q pc stack learnQueue idx 5 discardsBefore didLearn cause chosenIds?
    res.2.stack = stack.push (.ext (.learnStep learnQueue idx 6 0 didLearn cause none)) ∧
      ∃ spec, res.1.pending = .resolutionChoice p (.chooseObjects spec) ∧
        spec.candidates = (g.materializeSideboard p).outsideLessonCardIds p ∧
        spec.policy = .range 0 1 true ∧
        spec.liveZone? = some .outside ∧
        spec.action = .resumeInterp := by
  simp only [Game.stepLearnCont, hget, hlive, hcan, hhas, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  refine ⟨trivial, _, beginResolutionChoice_pending _ _ _ _, rfl, rfl, rfl, rfl⟩

/-- CR 701.48a (2021-04-16 ruling): Declining to put a Lesson card into hand in phase `6`
leaves `objects` and `players` unchanged and completes this learn (`didLearn := true`). -/
theorem stepLearnCont_phase6_decline_preserves_state (g : Game) (ctx : InterpCtx)
    (q : Array Instruction) (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause) (p : PlayerId)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true) :
    let res := g.stepLearnCont ctx q pc stack learnQueue idx 6 discardsBefore didLearn cause (some #[])
    res.1.objects = g.objects ∧ res.1.players = g.players ∧
      res.2.stack = stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none)) := by
  simp [Game.stepLearnCont, hget, hlive, logMsg_objects, logMsg_players]

/-- CR 701.48a / 205.3k / 712.6a: Selecting an ineligible object (`isOutsideLessonCard p card = false`)
in phase `6` leaves `g` completely unchanged and completes this learn (`didLearn := true`). -/
theorem stepLearnCont_phase6_ineligible_preserves_state (g : Game) (ctx : InterpCtx)
    (q : Array Instruction) (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (p : PlayerId) (cid : ObjectId) (card : GameObject)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true)
    (hobj : g.findObject? cid = some card)
    (hinelig : Game.isOutsideLessonCard p card = false) :
    g.stepLearnCont ctx q pc stack learnQueue idx 6 discardsBefore didLearn cause (some #[cid]) =
      (g, { ctx := ctx, queue := q, pc := pc
            stack := stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none)) }) := by
  simp [Game.stepLearnCont, hget, hlive, hobj, hinelig]

/-- CR 701.48a / 701.20a: Selecting an eligible outside-the-game Lesson card `cid` in phase `6`
executes the CR 701.20a reveal + move-to-hand batch and advances `stack` to `idx + 1` with
`didLearn := true`. -/
theorem stepLearnCont_phase6_chosen_valid_reveals_and_moves (g : Game) (ctx : InterpCtx)
    (q : Array Instruction) (pc : Nat) (stack : Array InterpCont) (learnQueue : Array PlayerId)
    (idx discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (p : PlayerId) (cid : ObjectId) (card : GameObject)
    (hget : learnQueue[idx]? = some p) (hlive : g.stillInGame p = true)
    (hobj : g.findObject? cid = some card)
    (helig : Game.isOutsideLessonCard p card = true) :
    let res := g.stepLearnCont ctx q pc stack learnQueue idx 6 discardsBefore didLearn cause (some #[cid])
    let cardName := g.name card
    let g1 := g.withBatch (some cause) fun g =>
      let g := g.record (GameEvent.revealed g.turnNumber p #[cid] (cause := some cause))
      let g := g.logMsg s!"{g.playerName p} reveals {cardName} from outside the game"
      let (g, _) := g.move cid (.hand p) none (verb := some .put)
        (actor := some p) (cause := some cause)
      g
    res.1.objects = g1.objects ∧ res.1.players = g1.players ∧
      res.2.stack = stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none)) := by
  dsimp only
  rw [Game.stepLearnCont]
  simp only [hget, hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have h0 : (some #[cid]).bind (·[0]?) = some cid := rfl
  rw [h0]
  simp only [hobj, helig, ↓reduceIte]
  split
  · exact ⟨logMsg_objects _ _, logMsg_players _ _, trivial⟩
  · exact ⟨rfl, rfl, trivial⟩

/-- `Game.deliverObjectsChoice` delivers `ids` into a topmost `InterpContExt.learnStep` frame. -/
theorem deliverObjectsChoice_learnStep (g : Game) (st : InterpState)
    (base : Array InterpCont) (learnQueue : Array PlayerId)
    (idx phase discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (prev? : Option (Array ObjectId)) (ids : Array ObjectId)
    (htop : g.topInterp? = some st)
    (hstk : st.stack = base.push (.ext (.learnStep learnQueue idx phase discardsBefore didLearn cause prev?))) :
    g.deliverObjectsChoice ids =
      g.updateTopInterp { st with
        stack := base.push (.ext (.learnStep learnQueue idx phase discardsBefore didLearn cause (some ids))) } := by
  simp [Game.deliverObjectsChoice, Game.modifyTopInterpCont, htop, hstk]

/-- `Game.deliverInterpDecline` delivers `some #[]` into a topmost `InterpContExt.learnStep`
frame (keeping remaining queued players intact on CR 800.4a mid-prompt departure). -/
theorem deliverInterpDecline_learnStep (g : Game) (st : InterpState)
    (base : Array InterpCont) (learnQueue : Array PlayerId)
    (idx phase discardsBefore : Nat) (didLearn : Bool) (cause : EventCause)
    (prev? : Option (Array ObjectId)) (dep? : Option PlayerId)
    (htop : g.topInterp? = some st)
    (hstk : st.stack = base.push (.ext (.learnStep learnQueue idx phase discardsBefore didLearn cause prev?))) :
    g.deliverInterpDecline dep? =
      g.updateTopInterp { st with
        stack := base.push (.ext (.learnStep learnQueue idx phase discardsBefore didLearn cause (some #[]))) } := by
  simp [Game.deliverInterpDecline, htop, hstk]

end Mtg.Engine.Proofs.RulesLearn
