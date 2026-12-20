import Mtg.Engine.Card.ExprTraverse
import Mtg.Engine.Game.Layers.EvalExpr
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.CardAstExprTransform

/-!
# CR 700.11 Descended Contracts (`Mtg.Engine.Proofs.RulesDescended`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 700.11**
(*"Some cards refer to whether a player has 'descended this turn.' This means
that a permanent card has been put into that player's graveyard from anywhere
this turn. 'The number of times [a player] descended this turn' means 'the
number of permanent cards put into [that player's] graveyard from anywhere this
turn.' In both cases, no permanent cards put into the player's graveyard that
turn are required to still be in that graveyard."*):

- **Card AST, `ExprFold`, `ExprTransform`, & Layer-3 `HasTextChange` (CR 612.2 / 613.1c)**:
  - `descended_applyTextChanges`, `timesDescendedThisTurn_applyTextChanges_empty`,
    `eventOccurredThisTurn_descended_applyTextChanges`, `foldEventPattern_descended`,
    `mapEventPattern_descended`, `id_mapEventPattern_descended`.
- **CR 108.2 / 108.2b / 110.4a / 111.6 / 707.10 Permanent Card Characterizations (`EventObject.isPermanentCard`)**:
  - `EventObject.isPermanentCard_iff`, `EventObject.isPermanentCard_false_of_token`,
    `EventObject.isPermanentCard_false_of_isCopy`, `EventObject.isPermanentCard_false_of_empty_types`,
    `EventObject.isPermanentCard_false_of_instant`, `EventObject.isPermanentCard_false_of_sorcery`,
    `EventObject.isPermanentCard_false_of_kindred_instant`,
    `EventObject.isPermanentCard_false_of_kindred_sorcery`,
    `EventObject.isPermanentCard_of_permanent_type`.
- **CR 700.11 / 400.3 / 614.1 / 713.8e Single-Event Characterizations (`GameEvent.isPermanentCardToGraveyardFor`)**:
  - `isPermanentCardToGraveyardFor_iff`, `isPermanentCardToGraveyardFor_of_moved`,
    `isPermanentCardToGraveyardFor_false_of_other_owner`,
    `isPermanentCardToGraveyardFor_false_of_same_graveyard`,
    `isPermanentCardToGraveyardFor_false_of_non_graveyard_dest`,
    `isPermanentCardToGraveyardFor_false_of_token`,
    `isPermanentCardToGraveyardFor_false_of_copy`,
    `isPermanentCardToGraveyardFor_false_of_nonpermanent`,
    `isPermanentCardToGraveyardFor_false_of_created`,
    `isPermanentCardToGraveyardFor_false_of_ceasedToExist`.
- **Universal Turn-Range Recurrences, Persistence, & Equivalence (`GameEvent.timesDescended` / `descended`)**:
  - `timesDescended_empty`, `descended_empty`,
    `timesDescended_push`, `timesDescended_push_non_descend_eq`,
    `timesDescended_push_leave_graveyard_eq` (CR 700.11 sentence 4),
    `timesDescended_mono_push`, `descended_iff_timesDescended_pos`,
    `timesDescended_singleton_moved`, `timesDescended_meld_pair` (CR 713.8e),
    `timesDescended_other_player_zero`, `timesDescended_other_turn_zero`.
- **Runtime `Game`, `EvalExpr`, & Layer 4 Evaluation Contracts**:
  - `Game.descendedThisTurn_iff_timesDescendedThisTurn_pos`,
    `evalPlayerMetricSingleWith_timesDescendedThisTurn`,
    `evalEventPatternOnTurnWith_descended_you`,
    `evalEventPatternOnTurnWith_descended_opponent`,
    `evalEventPatternOnTurnWith_descended_any`,
    `evalEventHistoryWith_descendedThisTurn_you`,
    `matchPlayerFilterL4_timesDescendedThisTurn_you`,
    `matchPlayerFilterL4_not_timesDescendedThisTurn_you`,
    `evalCondL4_timesDescendedThisTurn_ge_one`,
    `evalCondL4_descendedThisTurn_you`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqPlayerIdDesc : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqZoneDesc : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | (rename_i x y; change (x == y) = true at h; exact congrArg _ (beq_iff_eq.mp h))
      | (change false = true at h; cases h)
  rfl {a} := by
    cases a <;> first | rfl | (rename_i x; exact beq_self_eq_true x)

/-! ### 1. Card AST, `ExprFold`, `ExprTransform`, & Layer-3 `HasTextChange` (CR 612.2 / 613.1c) -/

/-- CR 612.2 / 613.1c: Layer-3 text-changing effects leave `EventPattern.descended` unchanged. -/
theorem descended_applyTextChanges (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (EventPattern.descended n) = .descended n := by
  change (if tcs.isEmpty then EventPattern.descended n else EventPattern.descended n) = _
  split <;> rfl

/-- CR 612.2 / 613.1c: Empty Layer-3 text-change list leaves
`ValueExpr.playerMetric .timesDescendedThisTurn who` unchanged. -/
theorem timesDescendedThisTurn_applyTextChanges_empty (who : PlayerExpr) :
    HasTextChange.applyTextChanges #[] (ValueExpr.playerMetric .timesDescendedThisTurn who) =
      .playerMetric .timesDescendedThisTurn who := rfl

/-- CR 612.2 / 613.1c: Layer-3 text-changing effects preserve `.eventOccurredThisTurn who (.descended n)`
while propagating functorially into `who`. -/
theorem eventOccurredThisTurn_descended_applyTextChanges (tcs : Array TextChange)
    (who : PlayerFilter) (n : Nat) :
    HasTextChange.applyTextChanges tcs
        (EventHistoryPred.eventOccurredThisTurn who (.descended n)) =
      .eventOccurredThisTurn (HasTextChange.applyTextChanges tcs who) (.descended n) := by
  change (if tcs.isEmpty then EventHistoryPred.eventOccurredThisTurn who (.descended n)
          else EventHistoryPred.eventOccurredThisTurn
            (HasTextChange.applyTextChanges tcs who)
            (HasTextChange.applyTextChanges tcs (.descended n))) = _
  split
  · rename_i hemp
    simp [HasTextChange.applyTextChanges, hemp]
  · rw [descended_applyTextChanges]

theorem foldEventPattern_descended {α : Type} (f : ExprFold α) (acc : α) (n : Nat) :
    f.foldEventPattern acc (.descended n) = acc := rfl

theorem mapEventPattern_descended (tr : ExprTransform) (n : Nat) :
    tr.mapEventPattern (.descended n) = .descended n := rfl

theorem id_mapEventPattern_descended (n : Nat) :
    ({} : ExprTransform).mapEventPattern (.descended n) = .descended n := rfl

/-! ### 2. CR 108.2 / 108.2b / 110.4a / 111.6 / 707.10 `EventObject.isPermanentCard` -/

/-- Exact characterization of `EventObject.isPermanentCard`: neither a token (CR 108.2b / 111.6)
nor a non-card spell or card copy (CR 108.2 / 707.10), with at least one CR 110.4a permanent type. -/
theorem EventObject.isPermanentCard_iff (eo : EventObject) :
    eo.isPermanentCard = true ↔
      eo.token = false ∧ eo.isCopy = false ∧ ∃ t ∈ eo.types, t.isPermanentType = true := by
  unfold EventObject.isPermanentCard
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.any_eq_true]
  constructor
  · rintro ⟨⟨htok, hcopy⟩, i, hi, hperm⟩
    exact ⟨htok, hcopy, eo.types[i]'hi, Array.getElem_mem hi, hperm⟩
  · rintro ⟨htok, hcopy, t, hmem, hperm⟩
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hmem
    exact ⟨⟨htok, hcopy⟩, i, hi, hperm⟩

/-- CR 111.6: A token is never a permanent card. -/
theorem EventObject.isPermanentCard_false_of_token (eo : EventObject) (htok : eo.token = true) :
    eo.isPermanentCard = false := by
  simp [EventObject.isPermanentCard, htok]

/-- CR 108.2 / 707.10: A non-card spell or card copy is never a permanent card. -/
theorem EventObject.isPermanentCard_false_of_isCopy (eo : EventObject) (hcopy : eo.isCopy = true) :
    eo.isPermanentCard = false := by
  simp [EventObject.isPermanentCard, hcopy]

/-- CR 110.4a / 114.4: An object with no card types (emblem or stack ability) is never a permanent card. -/
theorem EventObject.isPermanentCard_false_of_empty_types (eo : EventObject) (ht : eo.types = #[]) :
    eo.isPermanentCard = false := by
  simp [EventObject.isPermanentCard, ht]

/-- CR 110.4a: Instant, sorcery, kindred instant, and kindred sorcery cards are not permanent cards. -/
theorem EventObject.isPermanentCard_false_of_instant (eo : EventObject)
    (ht : eo.types = #[.instant]) : eo.isPermanentCard = false := by
  unfold EventObject.isPermanentCard
  rw [ht]
  simp [CardType.isPermanentType]

theorem EventObject.isPermanentCard_false_of_sorcery (eo : EventObject)
    (ht : eo.types = #[.sorcery]) : eo.isPermanentCard = false := by
  unfold EventObject.isPermanentCard
  rw [ht]
  simp [CardType.isPermanentType]

theorem EventObject.isPermanentCard_false_of_kindred_instant (eo : EventObject)
    (ht : eo.types = #[.kindred, .instant]) : eo.isPermanentCard = false := by
  unfold EventObject.isPermanentCard
  rw [ht]
  simp [CardType.isPermanentType]

theorem EventObject.isPermanentCard_false_of_kindred_sorcery (eo : EventObject)
    (ht : eo.types = #[.kindred, .sorcery]) : eo.isPermanentCard = false := by
  unfold EventObject.isPermanentCard
  rw [ht]
  simp [CardType.isPermanentType]

/-- CR 110.4a: Any non-token, non-copy card having one of the six permanent types
(artifact, battle, creature, enchantment, land, planeswalker) is a permanent card. -/
theorem EventObject.isPermanentCard_of_permanent_type (eo : EventObject)
    (htok : eo.token = false) (hcopy : eo.isCopy = false)
    {t : CardType} (hmem : t ∈ eo.types) (hperm : t.isPermanentType = true) :
    eo.isPermanentCard = true :=
  (EventObject.isPermanentCard_iff eo).2 ⟨htok, hcopy, t, hmem, hperm⟩

/-! ### 3. CR 700.11 / 400.3 / 614.1 / 713.8e `GameEvent.isPermanentCardToGraveyardFor` -/

namespace GameEvent

/-- Exact single-event characterization of CR 700.11 descending for player `p`. -/
theorem isPermanentCardToGraveyardFor_iff (p : PlayerId) (e : GameEvent) :
    e.isPermanentCardToGraveyardFor p = true ↔
      ∃ before after fromZone verb actor entersWith libPos meldSec,
        e.change = .rules (.zone (.moved before after fromZone (.graveyard p)
            verb actor entersWith libPos meldSec)) ∧
          fromZone ≠ .graveyard p ∧
          after.isPermanentCard = true := by
  unfold isPermanentCardToGraveyardFor
  cases hch : e.change with
  | engine _ => simp
  | rules rc =>
    cases rc with
    | zone zc =>
      cases zc with
      | moved before after fromZone toZone verb actor entersWith libPos meldSec =>
        cases toZone with
        | graveyard gyOwner =>
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
          constructor
          · rintro ⟨⟨rfl, hfrom⟩, hperm⟩
            exact ⟨before, after, fromZone, verb, actor, entersWith, libPos, meldSec,
              rfl, hfrom, hperm⟩
          · rintro ⟨_, _, _, _, _, _, _, _, hEq, hfrom, hperm⟩
            cases hEq
            exact ⟨⟨rfl, hfrom⟩, hperm⟩
        | battlefield | stack | hand _ | library _ | exile | command | ante | outside _ =>
          simp
      | created _ _ | ceasedToExist _ => simp
    | permanent _ | player _ | combat _ | damage _ | life _ | cast _ | stackObject _
    | continuousEffect _ | delayedTrigger _ | triggerQueue _ | turn _ => simp

/-- CR 700.11 / 713.8e: Moving a permanent card into `p`'s graveyard from any other zone
satisfies `isPermanentCardToGraveyardFor p`, for both primary (`meldSplitSecondary = false`)
and secondary (`meldSplitSecondary = true`) meld-split cards. -/
theorem isPermanentCardToGraveyardFor_of_moved (turn : Nat) (p : PlayerId)
    (before after : EventObject) (fromZone : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hfrom : fromZone ≠ .graveyard p) (hperm : after.isPermanentCard = true) :
    isPermanentCardToGraveyardFor p
      (.rules turn (.zone (.moved before after fromZone (.graveyard p)
        verb actor entersWith libPos meldSec)) cause bid) = true := by
  rw [isPermanentCardToGraveyardFor_iff]
  exact ⟨before, after, fromZone, verb, actor, entersWith, libPos, meldSec, rfl, hfrom, hperm⟩

/-- CR 400.3 / 810.5: A permanent card put into another player's graveyard does not count as
`p` descending. -/
theorem isPermanentCardToGraveyardFor_false_of_other_owner (turn : Nat) (p q : PlayerId)
    (hne : q ≠ p) (before after : EventObject) (fromZone : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    isPermanentCardToGraveyardFor p
      (.rules turn (.zone (.moved before after fromZone (.graveyard q)
        verb actor entersWith libPos meldSec)) cause bid) = false := by
  have hbeq : (q == p) = false := beq_false_of_ne hne
  simp [isPermanentCardToGraveyardFor, GameEvent.change, hbeq]

theorem isPermanentCardToGraveyardFor_false_of_same_graveyard (turn : Nat) (p : PlayerId)
    (before after : EventObject) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    isPermanentCardToGraveyardFor p
      (.rules turn (.zone (.moved before after (.graveyard p) (.graveyard p)
        verb actor entersWith libPos meldSec)) cause bid) = false := by
  simp [isPermanentCardToGraveyardFor, GameEvent.change]

/-- CR 614.1 / 614.6: Moving an object to any zone other than a graveyard (e.g. replaced to
exile, library, hand, or battlefield) does not count as descending. -/
theorem isPermanentCardToGraveyardFor_false_of_non_graveyard_dest (turn : Nat) (p : PlayerId)
    (before after : EventObject) (fromZone toZone : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hdest : ∀ q, toZone ≠ .graveyard q) :
    isPermanentCardToGraveyardFor p
      (.rules turn (.zone (.moved before after fromZone toZone
        verb actor entersWith libPos meldSec)) cause bid) = false := by
  cases toZone with
  | graveyard q => exact absurd rfl (hdest q)
  | battlefield | stack | hand _ | library _ | exile | command | ante | outside _ =>
    simp [isPermanentCardToGraveyardFor, GameEvent.change]

/-- CR 111.6: A token put into a graveyard does not count as descending. -/
theorem isPermanentCardToGraveyardFor_false_of_token (turn : Nat) (p : PlayerId)
    (before after : EventObject) (fromZone : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (htok : after.token = true) :
    isPermanentCardToGraveyardFor p
      (.rules turn (.zone (.moved before after fromZone (.graveyard p)
        verb actor entersWith libPos meldSec)) cause bid) = false := by
  simp [isPermanentCardToGraveyardFor, GameEvent.change,
    EventObject.isPermanentCard_false_of_token after htok]

/-- CR 108.2 / 707.10: A non-card copy put into a graveyard does not count as descending. -/
theorem isPermanentCardToGraveyardFor_false_of_copy (turn : Nat) (p : PlayerId)
    (before after : EventObject) (fromZone : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hcopy : after.isCopy = true) :
    isPermanentCardToGraveyardFor p
      (.rules turn (.zone (.moved before after fromZone (.graveyard p)
        verb actor entersWith libPos meldSec)) cause bid) = false := by
  simp [isPermanentCardToGraveyardFor, GameEvent.change,
    EventObject.isPermanentCard_false_of_isCopy after hcopy]

/-- CR 110.4a: A non-permanent card put into a graveyard does not count as descending. -/
theorem isPermanentCardToGraveyardFor_false_of_nonpermanent (turn : Nat) (p : PlayerId)
    (before after : EventObject) (fromZone : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hnonperm : after.isPermanentCard = false) :
    isPermanentCardToGraveyardFor p
      (.rules turn (.zone (.moved before after fromZone (.graveyard p)
        verb actor entersWith libPos meldSec)) cause bid) = false := by
  simp [isPermanentCardToGraveyardFor, GameEvent.change, hnonperm]

/-- Creating a token or copy never counts as descending. -/
theorem isPermanentCardToGraveyardFor_false_of_created (turn : Nat) (p : PlayerId)
    (obj : EventObject) (ctrl : PlayerId) (cause : EventCause) (bid : Option BatchId) :
    isPermanentCardToGraveyardFor p (.rules turn (.zone (.created obj ctrl)) cause bid) = false := by
  simp [isPermanentCardToGraveyardFor, GameEvent.change]

/-- CR 800.4a / 704.5d–e: An object ceasing to exist (e.g. player leaving the game or token
ceasing to exist) never counts as descending. -/
theorem isPermanentCardToGraveyardFor_false_of_ceasedToExist (turn : Nat) (p : PlayerId)
    (obj : EventObject) (cause : EventCause) (bid : Option BatchId) :
    isPermanentCardToGraveyardFor p (.rules turn (.zone (.ceasedToExist obj)) cause bid) = false := by
  simp [isPermanentCardToGraveyardFor, GameEvent.change]

/-! ### 4. Universal Turn-Range Recurrences, Persistence, & Equivalence -/

private def countList (l : List Nat) (f : (i : Nat) → i ∈ l → Bool) (init : Nat) : Nat :=
  Id.run (forIn' l init fun i hi acc => pure (ForInStep.yield (if f i hi then acc + 1 else acc)))

private def anyList (l : List Nat) (f : (i : Nat) → i ∈ l → Bool) : Bool :=
  match Id.run (forIn' l ((none : Option Bool), ()) fun i hi _ =>
    if f i hi then pure (ForInStep.done (some true, ()))
    else pure (ForInStep.yield (none, ()))) |>.1 with
  | some r => r
  | none => false

private theorem countList_nil (f : (i : Nat) → i ∈ [] → Bool) (init : Nat) :
    countList [] f init = init := rfl

private theorem countList_cons (a : Nat) (t : List Nat) (f : (i : Nat) → i ∈ a :: t → Bool)
    (init : Nat) :
    countList (a :: t) f init =
      countList t (fun i hi => f i (List.mem_cons_of_mem a hi))
        (if f a List.mem_cons_self then init + 1 else init) := by
  unfold countList
  simp only [List.forIn'_cons]
  rfl

private theorem countList_congr (l : List Nat) (f g : (i : Nat) → i ∈ l → Bool) (init : Nat)
    (h : ∀ i (hi : i ∈ l), f i hi = g i hi) :
    countList l f init = countList l g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    rw [countList_cons, countList_cons, h a List.mem_cons_self]
    exact ih (fun i hi => f i (List.mem_cons_of_mem a hi))
      (fun i hi => g i (List.mem_cons_of_mem a hi)) _
      (fun i hi => h i (List.mem_cons_of_mem a hi))

private theorem countList_cast (l1 l2 : List Nat) (hl : l1 = l2)
    (f : (i : Nat) → i ∈ l1 → Bool) (g : (i : Nat) → i ∈ l2 → Bool) (init : Nat)
    (hfg : ∀ i (h1 : i ∈ l1) (h2 : i ∈ l2), f i h1 = g i h2) :
    countList l1 f init = countList l2 g init := by
  subst hl
  exact countList_congr l1 f g init (fun i hi => hfg i hi hi)

private theorem countList_add (l : List Nat) (f : (i : Nat) → i ∈ l → Bool) (init : Nat) :
    countList l f init = init + countList l f 0 := by
  induction l generalizing init with
  | nil => simp [countList_nil]
  | cons a t ih =>
    rw [countList_cons, countList_cons]
    rw [ih (fun i hi => f i (List.mem_cons_of_mem a hi))
          (if f a List.mem_cons_self then init + 1 else init)]
    rw [ih (fun i hi => f i (List.mem_cons_of_mem a hi))
          (if f a List.mem_cons_self then 0 + 1 else 0)]
    cases f a List.mem_cons_self <;> simp <;> omega

private theorem countList_append (l1 l2 : List Nat) (f : (i : Nat) → i ∈ l1 ++ l2 → Bool)
    (init : Nat) :
    countList (l1 ++ l2) f init =
      countList l2 (fun i hi => f i (List.mem_append_right l1 hi))
        (countList l1 (fun i hi => f i (List.mem_append_left l2 hi)) init) := by
  induction l1 generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append]
    rw [countList_cons, countList_cons]
    exact ih (fun i hi => f i (List.mem_cons_of_mem a hi)) _

private theorem anyList_nil (f : (i : Nat) → i ∈ [] → Bool) : anyList [] f = false := rfl

private theorem anyList_cons (a : Nat) (t : List Nat) (f : (i : Nat) → i ∈ a :: t → Bool) :
    anyList (a :: t) f =
      if f a List.mem_cons_self then true
      else anyList t (fun i hi => f i (List.mem_cons_of_mem a hi)) := by
  unfold anyList
  simp only [List.forIn'_cons]
  cases h : f a List.mem_cons_self <;> rfl

private theorem anyList_iff_countList_pos (l : List Nat) (f : (i : Nat) → i ∈ l → Bool) :
    anyList l f = true ↔ 0 < countList l f 0 := by
  induction l with
  | nil => simp [anyList_nil, countList_nil]
  | cons a t ih =>
    rw [anyList_cons, countList_cons]
    cases h : f a List.mem_cons_self
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun i hi => f i (List.mem_cons_of_mem a hi))
    · simp only [↓reduceIte, true_iff]
      rw [countList_add t (fun i hi => f i (List.mem_cons_of_mem a hi)) 1]
      omega

private theorem range_size_eq (lo stop : Nat) : [lo:stop].size = stop - lo := by
  simp [Std.Legacy.Range.size]

private theorem forIn'_id_congr {α : Type} (l : List Nat) (init : α)
    (f g : (i : Nat) → i ∈ l → α → Id (ForInStep α))
    (h : ∀ i (hi : i ∈ l) acc, f i hi acc = g i hi acc) :
    Id.run (forIn' l init f) = Id.run (forIn' l init g) := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.forIn'_cons]
    rw [h a List.mem_cons_self init]
    cases g a List.mem_cons_self init with
    | done b => rfl
    | yield b =>
      exact ih b
        (fun i hi acc => f i (List.mem_cons_of_mem a hi) acc)
        (fun i hi acc => g i (List.mem_cons_of_mem a hi) acc)
        (fun i hi acc => h i (List.mem_cons_of_mem a hi) acc)

private theorem anyList_cast (l1 l2 : List Nat) (hl : l1 = l2)
    (f : (i : Nat) → i ∈ l1 → Bool) (g : (i : Nat) → i ∈ l2 → Bool)
    (hfg : ∀ i (h1 : i ∈ l1) (h2 : i ∈ l2), f i h1 = g i h2) :
    anyList l1 f = anyList l2 g := by
  subst hl
  unfold anyList
  congr 1
  congr 1
  apply forIn'_id_congr
  intro i hi acc
  rw [hfg i hi hi]

private theorem timesDescended_eq_countList (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo hi : Nat) :
    timesDescended events turn p lo hi =
      countList (List.range' lo (min hi events.size - lo)) (fun i hiMem =>
        have hlt : i < events.size := by
          have hmem := List.mem_range'.mp hiMem
          omega
        (events[i]'hlt).turn == turn && (events[i]'hlt).isPermanentCardToGraveyardFor p) 0 := by
  unfold timesDescended foldTurnRange
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have h1 :
      Id.run (forIn' (List.range' lo [lo:min hi events.size].size) 0 fun a h __s =>
        have hlt : a < events.size := by
          have hmem := List.mem_range'.mp h
          have hsz := range_size_eq lo (min hi events.size)
          omega
        if (events[a]'hlt).turn == turn then
          pure (ForInStep.yield
            (if (events[a]'hlt).isPermanentCardToGraveyardFor p then __s + 1 else __s))
        else pure (ForInStep.yield __s)) =
      countList (List.range' lo [lo:min hi events.size].size) (fun a h =>
        have hlt : a < events.size := by
          have hmem := List.mem_range'.mp h
          have hsz := range_size_eq lo (min hi events.size)
          omega
        (events[a]'hlt).turn == turn && (events[a]'hlt).isPermanentCardToGraveyardFor p) 0 := by
    unfold countList
    apply forIn'_id_congr
    intro a h acc
    have hlt : a < events.size := by
      have hmem := List.mem_range'.mp h
      have hsz := range_size_eq lo (min hi events.size)
      omega
    cases ht : (events[a]'hlt).turn == turn <;>
      cases hp : (events[a]'hlt).isPermanentCardToGraveyardFor p <;>
      simp [ht, hp]
  refine Eq.trans h1 ?_
  apply countList_cast _ _ (by rw [range_size_eq])
  intro i _ _
  rfl

private theorem descended_eq_anyList (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo hi : Nat) :
    descended events turn p lo hi =
      anyList (List.range' lo (min hi events.size - lo)) (fun i hiMem =>
        have hlt : i < events.size := by
          have hmem := List.mem_range'.mp hiMem
          omega
        (events[i]'hlt).turn == turn && (events[i]'hlt).isPermanentCardToGraveyardFor p) := by
  unfold descended anyTurnRange
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  refine Eq.trans (b := anyList (List.range' lo [lo:min hi events.size].size) (fun i hiMem =>
      have hlt : i < events.size := by
        have hmem := List.mem_range'.mp hiMem
        have hsz := range_size_eq lo (min hi events.size)
        omega
      (events[i]'hlt).turn == turn && (events[i]'hlt).isPermanentCardToGraveyardFor p)) ?_ ?_
  · unfold anyList
    dsimp only [Id.run, Pure.pure]
    split <;> simp_all
  · apply anyList_cast _ _ (by rw [range_size_eq])
    intro i _ _
    rfl

/-- CR 700.11: On an empty event log, no player has descended. -/
theorem timesDescended_empty (turn : Nat) (p : PlayerId) :
    timesDescended #[] turn p = 0 := by
  simp [timesDescended, foldTurnRange]

theorem descended_empty (turn : Nat) (p : PlayerId) :
    descended #[] turn p = false := by
  simp [descended, anyTurnRange]

/-- CR 700.11: A player has descended on `turn` in `[lo, hi)` if and only if the number of
times they descended on `turn` in `[lo, hi)` is strictly positive. -/
theorem descended_iff_timesDescended_pos (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) :
    descended events turn p lo hi = true ↔ 0 < timesDescended events turn p lo hi := by
  rw [descended_eq_anyList, timesDescended_eq_countList]
  exact anyList_iff_countList_pos _ _

/-- CR 700.11: Appending an event `e` to `events` increments `timesDescended` by `1` iff
`e` occurred on `turn` and puts a permanent card into `p`'s graveyard, and by `0` otherwise. -/
theorem timesDescended_push (events : Array GameEvent) (e : GameEvent) (turn : Nat) (p : PlayerId) :
    timesDescended (events.push e) turn p =
      timesDescended events turn p +
        (if e.turn == turn && e.isPermanentCardToGraveyardFor p then 1 else 0) := by
  rw [timesDescended_eq_countList, timesDescended_eq_countList]
  have hpushL : List.range' 0 (min (events.push e).size (events.push e).size - 0) =
      List.range' 0 events.size ++ [events.size] := by
    simp only [Array.size_push, Nat.min_self, Nat.sub_zero]
    simpa [List.range'_one] using
      (List.range'_append (s := 0) (m := events.size) (n := 1) (step := 1)).symm
  have hselfL : List.range' 0 (min events.size events.size - 0) = List.range' 0 events.size := by
    simp only [Nat.min_self, Nat.sub_zero]
  have hcast1 := countList_cast _ _ hpushL
    (fun i hiMem =>
      have hlt : i < (events.push e).size := by
        have hmem := List.mem_range'.mp hiMem; omega
      ((events.push e)[i]'hlt).turn == turn && ((events.push e)[i]'hlt).isPermanentCardToGraveyardFor p)
    (fun i hiMem =>
      have hlt : i < (events.push e).size := by
        rw [← hpushL] at hiMem
        have hmem := List.mem_range'.mp hiMem; omega
      ((events.push e)[i]'hlt).turn == turn && ((events.push e)[i]'hlt).isPermanentCardToGraveyardFor p)
    0 (fun _ _ _ => rfl)
  have hcast2 := countList_cast _ _ hselfL
    (fun i hiMem =>
      have hlt : i < events.size := by
        have hmem := List.mem_range'.mp hiMem; omega
      (events[i]'hlt).turn == turn && (events[i]'hlt).isPermanentCardToGraveyardFor p)
    (fun i hiMem =>
      have hlt : i < events.size := by
        have hmem := List.mem_range'.mp hiMem; omega
      (events[i]'hlt).turn == turn && (events[i]'hlt).isPermanentCardToGraveyardFor p)
    0 (fun _ _ _ => rfl)
  rw [hcast1, hcast2, countList_append]
  have hprefix :
      countList (List.range' 0 events.size) (fun i hiMem =>
        have hlt : i < (events.push e).size := by
          have hmem := List.mem_range'.mp hiMem
          simp only [Array.size_push]; omega
        ((events.push e)[i]'hlt).turn == turn &&
          ((events.push e)[i]'hlt).isPermanentCardToGraveyardFor p) 0 =
      countList (List.range' 0 events.size) (fun i hiMem =>
        have hlt : i < events.size := by
          have hmem := List.mem_range'.mp hiMem
          omega
        (events[i]'hlt).turn == turn &&
          (events[i]'hlt).isPermanentCardToGraveyardFor p) 0 := by
    apply countList_congr
    intro i hiMem
    have hlt : i < events.size := by
      have hmem := List.mem_range'.mp hiMem
      omega
    simp [Array.getElem_push_lt hlt]
  rw [hprefix, countList_cons, countList_nil]
  simp only [Array.getElem_push_eq]
  cases e.turn == turn && e.isPermanentCardToGraveyardFor p <;> simp

/-- Appending any event that does not put a permanent card into `p`'s graveyard on `turn`
leaves `timesDescended` unchanged. -/
theorem timesDescended_push_non_descend_eq (events : Array GameEvent) (e : GameEvent)
    (turn : Nat) (p : PlayerId) (h : e.turn ≠ turn ∨ e.isPermanentCardToGraveyardFor p = false) :
    timesDescended (events.push e) turn p = timesDescended events turn p := by
  rw [timesDescended_push]
  rcases h with hne | hfalse
  · have hbeq : (e.turn == turn) = false := beq_false_of_ne hne
    simp [hbeq]
  · simp [hfalse]

/-- CR 700.11 (sentence 4): Moving a card out of `p`'s graveyard later in the turn (exiling,
returning to hand, reanimating to battlefield, or shuffling into library) never reduces or
alters `timesDescended` or `descended`. -/
theorem timesDescended_push_leave_graveyard_eq (events : Array GameEvent) (turn : Nat)
    (p : PlayerId) (before after : EventObject) (toZone : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hdest : ∀ q, toZone ≠ .graveyard q) :
    let e := GameEvent.rules turn
      (.zone (.moved before after (.graveyard p) toZone verb actor entersWith libPos meldSec))
      cause bid
    timesDescended (events.push e) turn p = timesDescended events turn p ∧
      descended (events.push e) turn p = descended events turn p := by
  intro e
  have hnon : e.isPermanentCardToGraveyardFor p = false :=
    isPermanentCardToGraveyardFor_false_of_non_graveyard_dest turn p before after
      (.graveyard p) toZone verb actor entersWith libPos meldSec cause bid hdest
  have hcnt : timesDescended (events.push e) turn p = timesDescended events turn p :=
    timesDescended_push_non_descend_eq events e turn p (Or.inr hnon)
  refine ⟨hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [descended_iff_timesDescended_pos, descended_iff_timesDescended_pos, hcnt]

/-- Monotonicity: `timesDescended` never decreases as events are appended. -/
theorem timesDescended_mono_push (events : Array GameEvent) (e : GameEvent)
    (turn : Nat) (p : PlayerId) :
    timesDescended events turn p ≤ timesDescended (events.push e) turn p := by
  rw [timesDescended_push]
  omega

/-- CR 700.11: A single permanent card moved into `p`'s graveyard from any other zone on `turn`
gives `timesDescended = 1` and `descended = true`. -/
theorem timesDescended_singleton_moved (turn : Nat) (p : PlayerId)
    (before after : EventObject) (fromZone : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId)
    (hfrom : fromZone ≠ .graveyard p) (hperm : after.isPermanentCard = true) :
    let e := GameEvent.rules turn
      (.zone (.moved before after fromZone (.graveyard p) verb actor entersWith libPos meldSec))
      cause bid
    timesDescended #[e] turn p = 1 ∧ descended #[e] turn p = true := by
  intro e
  have h1 : e.isPermanentCardToGraveyardFor p = true :=
    isPermanentCardToGraveyardFor_of_moved turn p before after fromZone verb actor
      entersWith libPos meldSec cause bid hfrom hperm
  have hturn : e.turn = turn := rfl
  have hpush : timesDescended (#[].push e) turn p =
      timesDescended #[] turn p +
        (if e.turn == turn && e.isPermanentCardToGraveyardFor p then 1 else 0) :=
    timesDescended_push #[] e turn p
  have hcnt : timesDescended #[e] turn p = 1 := by
    have h0 : timesDescended #[] turn p 0 0 = 0 := timesDescended_empty turn p
    simpa [h0, hturn, h1] using hpush
  refine ⟨hcnt, ?_⟩
  rw [descended_iff_timesDescended_pos, hcnt]
  omega

/-- CR 700.11 / 713.8e: A melded permanent dying emits two front-face permanent card
graveyard-move events (`meldSplitSecondary = false` and `true`) and counts as `2` times
descended. -/
theorem timesDescended_meld_pair (turn : Nat) (p : PlayerId)
    (beforeA afterA beforeB afterB : EventObject) (verb : ZoneVerb)
    (actor : Option PlayerId) (cause : EventCause) (bid : Option BatchId)
    (hpermA : afterA.isPermanentCard = true) (hpermB : afterB.isPermanentCard = true) :
    let eA := GameEvent.rules turn
      (.zone (.moved beforeA afterA .battlefield (.graveyard p) verb actor #[] none false))
      cause bid
    let eB := GameEvent.rules turn
      (.zone (.moved beforeB afterB .battlefield (.graveyard p) verb actor #[] none true))
      cause bid
    timesDescended #[eA, eB] turn p = 2 := by
  intro eA eB
  have hne : Zone.battlefield ≠ .graveyard p := by intro h; cases h
  have hA : eA.isPermanentCardToGraveyardFor p = true :=
    isPermanentCardToGraveyardFor_of_moved turn p beforeA afterA .battlefield verb
      actor #[] none false cause bid hne hpermA
  have hB : eB.isPermanentCardToGraveyardFor p = true :=
    isPermanentCardToGraveyardFor_of_moved turn p beforeB afterB .battlefield verb
      actor #[] none true cause bid hne hpermB
  have htA : eA.turn = turn := rfl
  have htB : eB.turn = turn := rfl
  have h0 : timesDescended #[] turn p 0 0 = 0 := timesDescended_empty turn p
  have h1 : timesDescended #[eA] turn p 0 1 = 1 := by
    simpa [h0, htA, hA] using timesDescended_push #[] eA turn p
  have hArr : #[eA].push eB = #[eA, eB] := rfl
  have h2 : timesDescended (#[eA].push eB) turn p 0 2 = 2 := by
    simpa [h1, htB, hB] using timesDescended_push #[eA] eB turn p
  rwa [hArr] at h2

/-- CR 400.3 / 810.5: A permanent card put into player `q`'s graveyard contributes `0` to
player `p ≠ q`'s descend count. -/
theorem timesDescended_other_player_zero (turn : Nat) (p q : PlayerId) (hne : q ≠ p)
    (before after : EventObject) (fromZone : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    let e := GameEvent.rules turn
      (.zone (.moved before after fromZone (.graveyard q) verb actor entersWith libPos meldSec))
      cause bid
    timesDescended #[e] turn p = 0 := by
  intro e
  have hfalse : e.isPermanentCardToGraveyardFor p = false :=
    isPermanentCardToGraveyardFor_false_of_other_owner turn p q hne before after
      fromZone verb actor entersWith libPos meldSec cause bid
  have h0 : timesDescended #[] turn p 0 0 = 0 := timesDescended_empty turn p
  simpa [h0, hfalse] using timesDescended_push #[] e turn p

/-- CR 700.11: A permanent card put into `p`'s graveyard on a different turn contributes `0`
to `timesDescended` on `turn`. -/
theorem timesDescended_other_turn_zero (t1 t2 : Nat) (hne : t1 ≠ t2) (p : PlayerId)
    (before after : EventObject) (fromZone : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (bid : Option BatchId) :
    let e := GameEvent.rules t1
      (.zone (.moved before after fromZone (.graveyard p) verb actor entersWith libPos meldSec))
      cause bid
    timesDescended #[e] t2 p = 0 := by
  intro e
  have hturn : e.turn = t1 := rfl
  have hbeq : (e.turn == t2) = false := by rw [hturn]; exact beq_false_of_ne hne
  have h0 : timesDescended #[] t2 p 0 0 = 0 := timesDescended_empty t2 p
  simpa [h0, hbeq] using timesDescended_push #[] e t2 p

end GameEvent

/-! ### 5. Runtime `Game`, `EvalExpr`, & Layer 4 Contracts -/

/-- CR 700.11: `g.descendedThisTurn p = true` iff `0 < g.timesDescendedThisTurn p`. -/
theorem Game.descendedThisTurn_iff_timesDescendedThisTurn_pos (g : Game) (p : PlayerId) :
    g.descendedThisTurn p = true ↔ 0 < g.timesDescendedThisTurn p := by
  unfold Game.descendedThisTurn Game.timesDescendedThisTurn
  exact GameEvent.descended_iff_timesDescended_pos g.events g.turnNumber p
    (g.turnEventRange g.turnNumber).1 (g.turnEventRange g.turnNumber).2

/-- CR 700.11: Evaluating `PlayerMetric.timesDescendedThisTurn` for player `p` returns
`Int.ofNat ((boardState g env).timesDescendedThisTurn p)`. -/
theorem evalPlayerMetricSingleWith_timesDescendedThisTurn (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (p : PlayerId) :
    EvalExpr.evalPlayerMetricSingleWith ops g env .timesDescendedThisTurn p =
      Int.ofNat ((EvalExpr.boardState g env).timesDescendedThisTurn p) := by
  unfold EvalExpr.evalPlayerMetricSingleWith Game.timesDescendedThisTurn
  rfl

/-- CR 700.11: Evaluating `EventPattern.descended minCount` on `targetTurn` for `.you` holds iff
`env.controller` is a player in `boardState g env` and descended at least `max 1 minCount`
times during `targetTurn`. -/
theorem evalEventPatternOnTurnWith_descended_you (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (targetTurn : Nat) (minCount : Nat)
    (hctrl : ∃ pl ∈ (EvalExpr.boardState g env).players, pl.id = env.controller) :
    EvalExpr.evalEventPatternOnTurnWith ops g env targetTurn .you (.descended minCount) = true ↔
      let st := EvalExpr.boardState g env
      let (lo, hi) := st.turnEventRange targetTurn
      GameEvent.timesDescended st.events targetTurn env.controller lo hi ≥ max 1 minCount := by
  let st := EvalExpr.boardState g env
  let pids := st.players.filterMap fun pl =>
    if (pl.id == env.controller) = true then some pl.id else none
  have hmem : ∀ p, p ∈ pids ↔ p = env.controller := by
    intro p
    rw [Array.mem_filterMap]
    constructor
    · rintro ⟨pl, _, hsome⟩
      split at hsome
      · cases hsome; exact beq_iff_eq.mp ‹_›
      · cases hsome
    · rintro rfl
      rcases hctrl with ⟨pl, hplMem, hplId⟩
      refine ⟨pl, hplMem, ?_⟩
      simp [hplId]
  have hne : pids.isEmpty = false := by
    cases hE : pids.isEmpty
    · rfl
    · have hsz := Array.isEmpty_iff_size_eq_zero.mp hE
      obtain ⟨i, hi, _⟩ := Array.getElem_of_mem ((hmem env.controller).2 rfl)
      omega
  unfold EvalExpr.evalEventPatternOnTurnWith EvalExpr.evalHistPlayersWith
  dsimp only [PlayerFilter.you]
  rcases htr : st.turnEventRange targetTurn with ⟨lo, hi⟩
  change (if pids.isEmpty = true then false
    else pids.any fun p =>
      decide (GameEvent.timesDescended st.events targetTurn p lo hi ≥ max 1 minCount)) = true ↔ _
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Array.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi', hge⟩
    have hp := (hmem _).1 (Array.getElem_mem hi')
    rw [hp] at hge
    exact hge
  · intro hge
    obtain ⟨i, hi', hget⟩ := Array.getElem_of_mem ((hmem env.controller).2 rfl)
    exact ⟨i, hi', by rw [hget]; exact hge⟩

/-- CR 700.11: Evaluating `EventPattern.descended minCount` on `targetTurn` for `.opponent`
holds iff some opponent `pl` (not `env.controller` and not a teammate) descended at least
`max 1 minCount` times individually during `targetTurn` (never pooled across opponents). -/
theorem evalEventPatternOnTurnWith_descended_opponent (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (targetTurn : Nat) (minCount : Nat) :
    EvalExpr.evalEventPatternOnTurnWith ops g env targetTurn .opponent (.descended minCount) = true ↔
      let st := EvalExpr.boardState g env
      let (lo, hi) := st.turnEventRange targetTurn
      ∃ pl ∈ st.players,
        pl.id ≠ env.controller ∧ st.areTeammates env.controller pl.id = false ∧
        GameEvent.timesDescended st.events targetTurn pl.id lo hi ≥ max 1 minCount := by
  let st := EvalExpr.boardState g env
  let pids := st.players.filterMap fun pl =>
    if (pl.id != env.controller && !st.areTeammates env.controller pl.id) = true then some pl.id else none
  have hmem : ∀ p, p ∈ pids ↔
      ∃ pl ∈ st.players, pl.id = p ∧ pl.id ≠ env.controller ∧ st.areTeammates env.controller pl.id = false := by
    intro p
    rw [Array.mem_filterMap]
    constructor
    · rintro ⟨pl, hpl, hsome⟩
      split at hsome
      · cases hsome
        rename_i hcond
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hcond
        exact ⟨pl, hpl, rfl, hcond.1, hcond.2⟩
      · cases hsome
    · rintro ⟨pl, hpl, rfl, hne, hnotTm⟩
      refine ⟨pl, hpl, ?_⟩
      simp [hne, hnotTm]
  unfold EvalExpr.evalEventPatternOnTurnWith EvalExpr.evalHistPlayersWith
  dsimp only [PlayerFilter.opponent]
  rcases htr : st.turnEventRange targetTurn with ⟨lo, hi⟩
  change (if pids.isEmpty = true then false
    else pids.any fun p =>
      decide (GameEvent.timesDescended st.events targetTurn p lo hi ≥ max 1 minCount)) = true ↔ _
  cases hE : pids.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte, Array.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi', hge⟩
      rcases (hmem _).1 (Array.getElem_mem hi') with ⟨pl, hpl, hid, hne, hnotTm⟩
      rw [← hid] at hge
      exact ⟨pl, hpl, hne, hnotTm, hge⟩
    · rintro ⟨pl, hpl, hne, hnotTm, hge⟩
      obtain ⟨i, hi', hget⟩ := Array.getElem_of_mem ((hmem pl.id).2 ⟨pl, hpl, rfl, hne, hnotTm⟩)
      exact ⟨i, hi', by rw [hget]; exact hge⟩
  · simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro pl hpl hne hnotTm _
    have hsz := Array.isEmpty_iff_size_eq_zero.mp hE
    obtain ⟨i, hi', _⟩ := Array.getElem_of_mem ((hmem pl.id).2 ⟨pl, hpl, rfl, hne, hnotTm⟩)
    omega

/-- CR 700.11: Evaluating `EventPattern.descended minCount` on `targetTurn` for `.any` holds iff
some player `pl ∈ st.players` descended at least `max 1 minCount` times during `targetTurn`. -/
theorem evalEventPatternOnTurnWith_descended_any (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (targetTurn : Nat) (minCount : Nat) :
    EvalExpr.evalEventPatternOnTurnWith ops g env targetTurn .any (.descended minCount) = true ↔
      let st := EvalExpr.boardState g env
      let (lo, hi) := st.turnEventRange targetTurn
      ∃ pl ∈ st.players,
        GameEvent.timesDescended st.events targetTurn pl.id lo hi ≥ max 1 minCount := by
  let st := EvalExpr.boardState g env
  let pids := st.players.filterMap fun pl => some pl.id
  have hmem : ∀ p, p ∈ pids ↔ ∃ pl ∈ st.players, pl.id = p := by
    intro p
    rw [Array.mem_filterMap]
    constructor
    · rintro ⟨pl, hpl, hsome⟩; cases hsome; exact ⟨pl, hpl, rfl⟩
    · rintro ⟨pl, hpl, rfl⟩; exact ⟨pl, hpl, rfl⟩
  unfold EvalExpr.evalEventPatternOnTurnWith EvalExpr.evalHistPlayersWith
  dsimp only [PlayerFilter.any]
  rcases htr : st.turnEventRange targetTurn with ⟨lo, hi⟩
  change (if pids.isEmpty = true then false
    else pids.any fun p =>
      decide (GameEvent.timesDescended st.events targetTurn p lo hi ≥ max 1 minCount)) = true ↔ _
  cases hE : pids.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte, Array.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi', hge⟩
      rcases (hmem _).1 (Array.getElem_mem hi') with ⟨pl, hpl, hid⟩
      rw [← hid] at hge
      exact ⟨pl, hpl, hge⟩
    · rintro ⟨pl, hpl, hge⟩
      obtain ⟨i, hi', hget⟩ := Array.getElem_of_mem ((hmem pl.id).2 ⟨pl, hpl, rfl⟩)
      exact ⟨i, hi', by rw [hget]; exact hge⟩
  · simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro pl hpl _
    have hsz := Array.isEmpty_iff_size_eq_zero.mp hE
    obtain ⟨i, hi', _⟩ := Array.getElem_of_mem ((hmem pl.id).2 ⟨pl, hpl, rfl⟩)
    omega

/-- CR 700.11: For `who = .you` when `env.controller` is a player in `boardState g env`,
`evalEventHistoryWith` on `"you descended this turn"` agrees identically with
`(boardState g env).descendedThisTurn env.controller`. -/
theorem evalEventHistoryWith_descendedThisTurn_you (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv)
    (hctrl : ∃ pl ∈ (EvalExpr.boardState g env).players, pl.id = env.controller) :
    EvalExpr.evalEventHistoryWith ops g env (.eventOccurredThisTurn .you (.descended 1)) =
      (EvalExpr.boardState g env).descendedThisTurn env.controller := by
  apply Bool.eq_iff_iff.mpr
  unfold EvalExpr.evalEventHistoryWith
  dsimp only
  rw [evalEventPatternOnTurnWith_descended_you ops g env _ 1 hctrl]
  rw [Game.descendedThisTurn_iff_timesDescendedThisTurn_pos]
  unfold Game.timesDescendedThisTurn
  dsimp only
  omega

/-- CR 700.11: Layer-4 player-filter matching on `PlayerMetric.timesDescendedThisTurn`
evaluates `g.timesDescendedThisTurn cand` against the bound. -/
theorem matchPlayerFilterL4_timesDescendedThisTurn_you (g : Game) (srcCtrl : PlayerId) :
    g.matchPlayerFilterL4 srcCtrl
        { relation := .you, pred := .metric .timesDescendedThisTurn .ge (.const 1) } srcCtrl =
      g.descendedThisTurn srcCtrl := by
  apply Bool.eq_iff_iff.mpr
  rw [Game.descendedThisTurn_iff_timesDescendedThisTurn_pos]
  unfold Game.matchPlayerFilterL4 Game.matchPlayerFilterL4With
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change decide ((Int.ofNat (g.timesDescendedThisTurn srcCtrl)) ≥ (1 : Int)) = true ↔ _
  simp only [decide_eq_true_eq, ge_iff_le, Int.ofNat_eq_natCast]
  omega

/-- CR 700.11: Negated Layer-4 player-filter matching (`"who didn't descend this turn"`)
agrees identically with `!g.descendedThisTurn srcCtrl`. -/
theorem matchPlayerFilterL4_not_timesDescendedThisTurn_you (g : Game) (srcCtrl : PlayerId) :
    g.matchPlayerFilterL4 srcCtrl
        { relation := .you, pred := .not (.metric .timesDescendedThisTurn .ge (.const 1)) } srcCtrl =
      !g.descendedThisTurn srcCtrl := by
  rw [← matchPlayerFilterL4_timesDescendedThisTurn_you]
  unfold Game.matchPlayerFilterL4 Game.matchPlayerFilterL4With
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- CR 700.11: Layer-4 condition evaluation on `.cmp .ge (.playerMetric .timesDescendedThisTurn .you) (.const 1)`
agrees identically with `g.descendedThisTurn srcCtrl`. -/
theorem evalCondL4_timesDescendedThisTurn_ge_one (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (o : GameObject)
    (cur : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalCondL4 src srcCtrl o cur
        (.cmp .ge (.playerMetric .timesDescendedThisTurn .you) (.const 1)) =
      g.descendedThisTurn srcCtrl := by
  apply Bool.eq_iff_iff.mpr
  rw [Game.descendedThisTurn_iff_timesDescendedThisTurn_pos]
  simp only [Game.evalCondL4, Game.evalCondL4With]
  unfold Game.evalCondL4AtomWith
  change decide ((Int.ofNat (g.timesDescendedThisTurn srcCtrl)) ≥ (1 : Int)) = true ↔ _
  simp only [decide_eq_true_eq, ge_iff_le, Int.ofNat_eq_natCast]
  omega

/-- CR 700.11: Layer-4 condition evaluation on `"you descended this turn"` agrees identically
with `g.descendedThisTurn srcCtrl` whenever `srcCtrl` is a player in `g`. -/
theorem evalCondL4_descendedThisTurn_you (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (o : GameObject)
    (cur : Array CardType × Array CardSubtype × Array Supertype)
    (hctrl : ∃ pl ∈ g.players, pl.id = srcCtrl) :
    g.evalCondL4 src srcCtrl o cur (.turnHistory (.eventOccurredThisTurn .you (.descended 1))) =
      g.descendedThisTurn srcCtrl := by
  apply Bool.eq_iff_iff.mpr
  rw [Game.descendedThisTurn_iff_timesDescendedThisTurn_pos]
  simp only [Game.evalCondL4, Game.evalCondL4With]
  unfold Game.evalCondL4AtomWith Game.timesDescendedThisTurn
  dsimp only
  have hmem : ∀ p, p ∈ (g.players.filterMap fun pl =>
      if g.matchPlayerFilterL4With (fun p => g.partySizeL4 p (some (o.id, cur))) srcCtrl .you pl.id then some pl.id else none) ↔ p = srcCtrl := by
    intro p
    rw [Array.mem_filterMap]
    constructor
    · rintro ⟨pl, _, hsome⟩
      unfold Game.matchPlayerFilterL4With at hsome
      simp only [PlayerFilter.you] at hsome
      cases hbeq : (pl.id == srcCtrl)
      · simp [hbeq] at hsome
      · simp [hbeq] at hsome
        rw [← hsome]
        exact beq_iff_eq.mp hbeq
    · rintro rfl
      rcases hctrl with ⟨pl, hplMem, hplId⟩
      refine ⟨pl, hplMem, ?_⟩
      simp [Game.matchPlayerFilterL4With, PlayerFilter.you, hplId]
  have hne : (g.players.filterMap fun pl =>
      if g.matchPlayerFilterL4With (fun p => g.partySizeL4 p (some (o.id, cur))) srcCtrl .you pl.id then some pl.id else none).isEmpty = false := by
    cases hE : (g.players.filterMap fun pl =>
        if g.matchPlayerFilterL4With (fun p => g.partySizeL4 p (some (o.id, cur))) srcCtrl .you pl.id then some pl.id else none).isEmpty
    · rfl
    · have hsz := Array.isEmpty_iff_size_eq_zero.mp hE
      have hm := (hmem srcCtrl).2 rfl
      obtain ⟨i, hi, _⟩ := Array.getElem_of_mem hm
      omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Array.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hge⟩
    have hp := (hmem _).1 (Array.getElem_mem hi)
    rw [hp] at hge
    omega
  · intro hpos
    obtain ⟨i, hi, hget⟩ := Array.getElem_of_mem ((hmem srcCtrl).2 rfl)
    exact ⟨i, hi, by rw [hget]; omega⟩

end Mtg.Engine
