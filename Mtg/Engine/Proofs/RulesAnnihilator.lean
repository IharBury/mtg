import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Deck
import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.MoveZone
import Mtg.Engine.Game.Interpreter.ContStep
import Mtg.Engine.Game.ResolutionChoices.BoolAndObjects
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.RulesAnnihilatorLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.86 Annihilator Trigger-Matching, Resolution & Sacrifice Proofs (`Mtg.Engine.Proofs.RulesAnnihilator`)

Re-exports `Mtg.Engine.Proofs.RulesAnnihilatorLayer6` (CR 702.86a AST for both fixed
`Annihilator N` via `CountedKeyword.annihilator` / `Keyword.annihilator n` and dynamic
`Annihilator X` via `Keyword.annihilatorX amount`, canonical Oracle name `"annihilator"` and
`ParamKeywordTag` parsing, `KeywordTag` matching and exact `hasTag` equivalence across both
variants, `KeywordAbility.expand` producing `annihilatorTrigger n` and
`annihilatorXTrigger amount`, CR 605.1b non-mana-ability classification, Layer-3 text-change
behavior, CR 702.86b cumulative keyword multiplicity and `expandedKeywordTriggers` bijection with
`annihilatorTotalCount`, CR 122.1b absence of annihilator keyword counters, CR 113.6
battlefield-only zone scope, and CR 613.1f Layer-6 / LKI / face-down / snapshot consistency) and
proves the complete CR 702.86a–b runtime semantics (`Card/CostManaPrint.lean`, `Deck.lean`,
`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`,
`Game/Layers/EvalExprCore.lean`, `Game/Layers/CombatQueries.lean`, `Game/CastExtras.lean`,
`Game/Interpreter/Common.lean`, `Game/Interpreter/MoveZone.lean`,
`Game/Interpreter/ContStep.lean`, `Game/ResolutionChoices/BoolAndObjects.lean`,
`Game/SacrificeDiscard.lean`, `Game/Movement.lean`):

- **CR 702.86a / CR 903.4 (Canonical Oracle rendering & Commander color identity)**:
  - `KeywordAbility.isInlineKeyword` is `false` for both `Annihilator N` and `Annihilator X`;
    `ToOracle.toOracle` renders `"annihilator N"` / `"Annihilator N"` and
    `"annihilator X, where X is ..."`; and `keywordColors` returns `ColorSet.empty` for both
    variants (zero Commander color identity contribution).
- **CR 702.86a–b / CR 310.9b / CR 506.3 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 /
  CR 509.1g–h / CR 509.3d / CR 603.2 / CR 603.2c / CR 603.10 (Disjunct flattening,
  `BatchEventMask`, and `"attacks"` pattern matching)**:
  - Both `(annihilatorTrigger n).pattern` and `(annihilatorXTrigger amount).pattern` flatten via
    `flattenDisjuncts` to the single unconditional, non-look-back (`usesLookBack = false`,
    CR 603.10), attack-trigger (`isAttackTrigger = true`, CR 508.3a / 603.2d) atomic pattern
    `.attacks (.sameAs .this)`, with `triggerUsesEventAmount (annihilatorTrigger n) = false`.
  - `patternCouldMatchMask` checks `m.hasAttack`, and
    `(BatchEventMask.ofBatch batch hcl).hasAttack = true` iff `batch` contains at least one
    `.rules (.combat (.attackersDeclared _ _))` event—so `becameAttacking` (CR 508.3a / 508.4:
    creatures put onto the battlefield attacking without being declared as attackers never trigger
    Annihilator), `blockersDeclared` (CR 509.1g), `becameBlocked` (CR 509.1h), `addedBlockers`
    (CR 509.3d / 508.3a), `remainedUnblocked` (CR 509.1h), and `removedFromCombat` (CR 506.4)
    never pass the batch mask.
  - Exact `evalTriggerPred`, `matchCombatPattern`, and `matchAtomicPattern` characterizations for
    `.attacks (.sameAs .this)`: fires once whenever `src` is declared as an attacker—whether
    attacking a player, a planeswalker, or a battle (CR 310.9b / 506.3 / 508.1m / 508.3a), alone
    or alongside allies—and returns `#[]` when `src` is not among the declared attackers, on
    `becameAttacking`, or on any non-`attackersDeclared` event, with general batch soundness.
- **CR 702.86a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a / CR 603.2d /
  CR 603.4 / CR 702.26b / CR 800.4d (Zone scope, unconditional firing, trigger doubling,
  departed-player filtering & combat reducers)**:
  - `activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and unconditional
    `triggerConditionHolds = true` (CR 603.4).
  - CR 603.2d `extraTriggerCopies` on `attackersDeclared`: non-battlefield non-emblem sources
    receive `0` extra copies; attack-trigger doublers (`.attackedWith ..`), event-agnostic
    permanent doublers (`evPat? = none`), and active `.gameRule (.extraTrigger source.id extra) d`
    effects add `≥ extra` copies, while damage-only doublers (`.dealtDamage ..`) contribute `0`.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller left the game;
    CR 110.1 / 702.26b `battlefield` excludes phased-out permanents; and `applyCombatEvent`
    reducers establish/clear `status.attacking`.
- **CR 702.86a / CR 107.1b / CR 107.3 / CR 110.1 / CR 113.7a / CR 115.10a / CR 310.9d / CR 400.7 /
  CR 506.2 / CR 506.4c / CR 508.5 / CR 608.2h / CR 613.1b / CR 701.21a / CR 702.12b / CR 702.26b /
  CR 800.4a (Defending player, count range & battlefield candidate-permanent resolution)**:
  - Exact `EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer` theorems covering live
    player attacks (living vs. departed), live planeswalker attacks (controller vs. removed), live
    battle attacks (protector vs. removed), removed-from-combat attackers (CR 506.4c), and
    left-battlefield LKI attackers (CR 113.7a / 400.7 / 608.2h).
  - Exact `resolveLivingMoveChooser` and `evalInterpCountRange` contracts (including CR 107.1b
    negative clamping to `0` for `Annihilator X`).
  - Exact candidate-pool theorem `resolveLiveObjects_annihilator_eq_permanentsOf`: when
    `g.currentTriggerLkiObjects = #[]`, `.defendingPlayer` resolves to living `#[d]`,
    `resolveLiveObjects` evaluates identically to `g.permanentsOf d`—including every phased-in
    battlefield permanent controlled by `d` (Indestructible, Hexproof, Shroud, and Protection
    permanents included per CR 115.10a / 701.21a / 702.12b / 702.86a) while excluding phased-out
    permanents (CR 702.26b), non-battlefield objects (CR 110.1), and permanents controlled by
    other players (CR 701.21a).
- **CR 702.86a–b / CR 101.2 / CR 101.3 / CR 107.1b / CR 113.7a / CR 400.3 / CR 608.2d /
  CR 701.21a / CR 702.12b / CR 800.4a (End-to-end resolution, mandatory choice validation,
  continuation resumption & sacrifice execution)**:
  - Complete `execMoveZone` branch contracts on `(annihilatorTrigger n).effect.body` and
    `(annihilatorXTrigger amount).effect.body`: departed defending player no-op (CR 800.4a),
    `Annihilator 0` / non-positive `Annihilator X` (CR 107.1b) & zero sacrificeable permanents
    (including CR 101.2 `cantSacrificeObject` suppression), `Annihilator 1` all-creatures
    `beginSacrificeCreature` prompt, `0 < cands.size ≤ n` simultaneous auto-sacrifice (CR 101.3 /
    701.21a), and `cands.size > n > 0` mandatory exact-`n` defending-player `.chooseObjects` prompt
    paired with `.onObjectsChoice (.sacrificeObjects d cause)`.
  - Mandatory choice validation (`answerChooseObjects`): declining, duplicate IDs, too many IDs,
    and too few IDs are rejected; valid battlefield permanent picks deliver to `.sacrificeObjects`
    or sacrifice the chosen creature via `sacrificeToGraveyard`.
  - Continuation & sacrifice execution (`stepInterpCont`, `cantSacrificeObject`,
    `sacrificePermanentsLoop`, `sacrificeToGraveyard`): re-validating live battlefield membership
    and `cantSacrificeObject` (honoring opponent-only static prohibitions while ignoring them on
    self-caused sacrifices), batching simultaneous sacrifices via `sacrificePermanentsLoop`, and
    routing every sacrificed permanent to its owner's graveyard with `verb := some .sacrifice`
    (CR 400.3 / 701.21a / 702.12b, independent of Indestructible).
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdAn : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdAn : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private theorem forIn_list_foldl_id_an {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (forIn xs init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init a)

private theorem forIn_array_foldl_id_an {α β : Type} (arr : Array α) (init : β) (f : β → α → β) :
    (forIn arr init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (arr.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_an arr.toList init f

private theorem foldl_push_eq_append_map_an {α β : Type} (xs : Array α) (init : Array β)
    (f : α → β) :
    xs.foldl (fun acc x => acc.push (f x)) init = init ++ xs.map f := by
  rw [← Array.foldl_toList]
  apply Array.ext'
  rw [Array.toList_append, Array.toList_map]
  suffices ∀ (ls : List α) (acc : Array β),
      (ls.foldl (fun a x => a.push (f x)) acc).toList = acc.toList ++ ls.map f from
    this xs.toList init
  intro ls
  induction ls with
  | nil => intro acc; simp
  | cons a rest ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons]
    rw [ih (acc.push (f a)), Array.toList_push, List.append_assoc, List.singleton_append]

private theorem foldArrayAttach_eq_init_an {α β : Type} (f : ExprFold α)
    (xs : Array β) (acc : α) (step : α → (x : β) → x ∈ xs → α)
    (hstep : ∀ a x hx, step a x hx = a) :
    f.foldArrayAttach xs acc step = acc :=
  (ExprFold.foldArrayAttach_rel f (· = ·) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) xs acc step (fun a x hx => (hstep a x hx).symm)).symm

private theorem array_singleton_contains_objId_an (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases a; cases b; rename_i i j
  change (j == i) = (i == j)
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun heq => h heq.symm
    simp [beq_false_of_ne h, beq_false_of_ne h']

private theorem array_singleton_contains_playerId_an (a b : PlayerId) :
    (#[a] : Array PlayerId).contains b = (b == a) := by
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]

/-! ### 5. CR 702.86a / CR 903.4 — Canonical Oracle Rendering & Commander Color Identity -/

namespace KeywordAbility

/-- CR 702.86a: Fixed `Annihilator n` is not an inline comma-separated keyword. -/
theorem isInlineKeyword_annihilator (n : Nat) :
    (KeywordAbility.counted .annihilator n).isInlineKeyword = false := rfl

/-- CR 702.86a / CR 107.3: Dynamic `Annihilator X` is not an inline comma-separated keyword. -/
theorem isInlineKeyword_annihilatorX (amount : ValueExpr) :
    (KeywordAbility.annihilatorX amount).isInlineKeyword = false := rfl

/-- CR 702.86a: Lowercase Oracle rendering of `Annihilator n` is `"annihilator {n}"`. -/
theorem toOracleStr_annihilator_lower (ctx : PrintCtx) (n : Nat) (hcap : ctx.capitalize = false) :
    KeywordAbility.toOracleStr ctx (.counted .annihilator n) = s!"annihilator {n}" := by
  unfold KeywordAbility.toOracleStr
  have hstr : toString "annihilator" ++ toString " " = toString "annihilator " := rfl
  simp [hcap, CountedKeyword.oracleName, hstr]

/-- CR 702.86a: Capitalized Oracle rendering of `Annihilator n` is `"Annihilator {n}"`. -/
theorem toOracleStr_annihilator_title (ctx : PrintCtx) (n : Nat) (hcap : ctx.capitalize = true) :
    KeywordAbility.toOracleStr ctx (.counted .annihilator n) =
      capitalizeAscii s!"annihilator {n}" := by
  unfold KeywordAbility.toOracleStr
  have hstr : toString "annihilator" ++ toString " " = toString "annihilator " := rfl
  simp [hcap, CountedKeyword.oracleName, hstr]

/-- CR 702.86a / CR 107.3: Lowercase Oracle rendering of `Annihilator X` is
`"annihilator X, where X is {amount}"`. -/
theorem toOracleStr_annihilatorX_lower (ctx : PrintCtx) (amount : ValueExpr)
    (hcap : ctx.capitalize = false) :
    KeywordAbility.toOracleStr ctx (.annihilatorX amount) =
      s!"annihilator X, where X is {ToOracle.toOracle { ctx with capitalize := false } amount}" := by
  unfold KeywordAbility.toOracleStr
  simp [hcap]

end KeywordAbility

/-- CR 903.4 / CR 702.86a: Fixed `Annihilator n` contributes no colors to Commander color identity. -/
theorem keywordColors_annihilator (n : Nat) :
    keywordColors (.counted .annihilator n) = ColorSet.empty := rfl

/-- CR 903.4 / CR 702.86a: Dynamic `Annihilator X` contributes no colors to Commander color
identity. -/
theorem keywordColors_annihilatorX (amount : ValueExpr) :
    keywordColors (.annihilatorX amount) = ColorSet.empty := rfl

namespace Game

/-! ### 6. CR 702.86a–b / CR 310.9b / CR 506.3 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1g–h / CR 509.3d / CR 603.2 / CR 603.2c / CR 603.10 — Disjunct Flattening, Batch Mask & `"Attacks"` Pattern Matching -/

/-- CR 702.86a / CR 603.2: `(annihilatorTrigger n).pattern.flattenDisjuncts` yields the single
unconditional atomic branch `(.attacks (.sameAs .this), #[])`. -/
theorem annihilatorTrigger_flattenDisjuncts (n : Nat) :
    (KeywordAbility.annihilatorTrigger n).pattern.flattenDisjuncts =
      #[(.attacks (.sameAs .this), #[])] := rfl

/-- CR 702.86a / CR 107.3 / CR 603.2: `(annihilatorXTrigger amount).pattern.flattenDisjuncts`
yields the single unconditional atomic branch `(.attacks (.sameAs .this), #[])`. -/
theorem annihilatorXTrigger_flattenDisjuncts (amount : ValueExpr) :
    (KeywordAbility.annihilatorXTrigger amount).pattern.flattenDisjuncts =
      #[(.attacks (.sameAs .this), #[])] := rfl

/-- CR 702.86a / CR 603.2: `(annihilatorTrigger n).pattern.flattenOr` yields
`#[.attacks (.sameAs .this)]`. -/
theorem annihilatorTrigger_flattenOr (n : Nat) :
    (KeywordAbility.annihilatorTrigger n).pattern.flattenOr =
      #[.attacks (.sameAs .this)] := rfl

/-- CR 702.86a / CR 107.3 / CR 603.2: `(annihilatorXTrigger amount).pattern.flattenOr` yields
`#[.attacks (.sameAs .this)]`. -/
theorem annihilatorXTrigger_flattenOr (amount : ValueExpr) :
    (KeywordAbility.annihilatorXTrigger amount).pattern.flattenOr =
      #[.attacks (.sameAs .this)] := rfl

/-- CR 702.86a / CR 508.3a / CR 603.2 / CR 603.10: `.attacks (.sameAs .this)` is a non-look-back,
attack-trigger pattern (`usesLookBack = false`, `isAttackTrigger = true`) with no outer `when`
conditions. -/
theorem annihilator_pattern_flags :
    (TriggerPattern.attacks (.sameAs .this)).usesLookBack = false ∧
    (TriggerPattern.attacks (.sameAs .this)).isAttackTrigger = true ∧
    (TriggerPattern.attacks (.sameAs .this)).outerWhenConds = #[] :=
  ⟨rfl, rfl, rfl⟩

/-- CR 702.86a: Fixed `annihilatorTrigger n` never references `ValueExpr.eventAmount`, so
`triggerUsesEventAmount` evaluates to `false`. -/
theorem triggerUsesEventAmount_annihilator (n : Nat) :
    triggerUsesEventAmount (KeywordAbility.annihilatorTrigger n) = false := by
  unfold triggerUsesEventAmount KeywordAbility.annihilatorTrigger
    KeywordAbility.annihilatorSacrificeBody
  dsimp only [AstFold.foldOption, ExprFold.foldOption, Bool.false_or]
  let ef : ExprFold Bool := {
    shortCircuit := id
    onValueExpr := fun v acc =>
      match v with
      | .eventAmount => true
      | _ => acc
  }
  let f : AstFold Bool := {
    expr := ef
    skipActivated := fun _ => true
    skipTriggered := fun _ => true
    skipDelayed := fun _ => true
  }
  let mods : MoveMods :=
    { choice? := some { chooser := .player .defendingPlayer, count := .exact (.const (Int.ofNat n)) } }
  let objs : ObjectExpr := .inZones .battlefield (.controlledBy .defendingPlayer)
  change f.foldEffect false { body := .moveZone objs .graveyard .sacrifice mods } = false
  have hslots : ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x) = false :=
    foldArrayAttach_eq_init_an ef TargetSpec.none.slots false _ (fun _ _ hx => by simp [TargetSpec.none] at hx)
  have hcsc : ef.foldArrayAttach TargetSpec.none.crossSlotConstraints false
      (fun a x _ => f.foldCrossSlotConstraint a x) = false :=
    foldArrayAttach_eq_init_an ef TargetSpec.none.crossSlotConstraints false _
      (fun _ _ hx => by simp [TargetSpec.none] at hx)
  have hts : f.foldTargetSpec false TargetSpec.none = false := by
    unfold AstFold.foldTargetSpec AstFold.foldArray ExprFold.foldArray
    change (if ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x) = true
      then ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x)
      else ef.foldArrayAttach TargetSpec.none.crossSlotConstraints
        (ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x))
        (fun a x _ => f.foldCrossSlotConstraint a x)) = false
    rw [hslots]
    simpa using hcsc
  have hdefPf : ef.foldPlayerFilter false PlayerFilter.defendingPlayer = false := by
    unfold PlayerFilter.defendingPlayer
    rw [ExprFold.foldPlayerFilter.eq_def]
    dsimp only
    rw [ExprFold.foldPlayerPred.eq_def]
    rfl
  have hobjs : ef.foldObjectExpr false objs = false := by
    rw [ExprFold.foldObjectExpr.eq_def]
    change (let acc := ef.foldZoneSetSpec false ZoneSetSpec.battlefield
      if acc = true then acc else ef.foldObjectPred acc (.controlledBy PlayerFilter.defendingPlayer)) = false
    have hzs : ef.foldZoneSetSpec false ZoneSetSpec.battlefield = false := by
      unfold ExprFold.foldZoneSetSpec ZoneSetSpec.battlefield ExprFold.foldZoneOwnerSpec
      rfl
    rw [hzs]
    dsimp only
    rw [ExprFold.foldObjectPred.eq_def]
    exact hdefPf
  have hdest : f.foldDestZoneSpec false .graveyard = false := by
    unfold AstFold.foldDestZoneSpec
    rfl
  have hpe : ef.foldPlayerExpr false .defendingPlayer = false := by
    rw [ExprFold.foldPlayerExpr.eq_def]
    rfl
  have hval : ef.foldValueExpr false (.const (Int.ofNat n)) = false := by
    rw [ExprFold.foldValueExpr.eq_def]
    rfl
  have hch : f.foldMoveChoiceSpec false
      { chooser := .player .defendingPlayer, count := .exact (.const (Int.ofNat n)) } = false := by
    unfold AstFold.foldMoveChoiceSpec AstFold.foldDestOwnerSpec AstFold.foldExprCountRange
      AstFold.foldOption ExprFold.foldOption
    change (let acc := ef.foldPlayerExpr false .defendingPlayer
      if acc = true then acc else ef.foldValueExpr acc (.const (Int.ofNat n))) = false
    rw [hpe]
    dsimp only
    exact hval
  have hmods : f.foldMoveMods false mods = false := by
    unfold AstFold.foldMoveMods AstFold.foldOption ExprFold.foldOption AstFold.foldArray ExprFold.foldArray
    dsimp only [mods]
    rw [foldArrayAttach_eq_init_an f.expr #[] false _ (fun _ _ hx => by simp at hx)]
    rw [foldArrayAttach_eq_init_an f.expr #[] false _ (fun _ _ hx => by simp at hx)]
    have hsc : f.expr.shortCircuit false = false := rfl
    simp only [hsc, Bool.false_eq_true, ↓reduceIte]
    rw [hch]
    rw [foldArrayAttach_eq_init_an f.expr #[] false _ (fun _ _ hx => by simp at hx)]
    rw [foldArrayAttach_eq_init_an f.expr #[] false _ (fun _ _ hx => by simp at hx)]
  have hinstr : f.foldInstruction false (.moveZone objs .graveyard .sacrifice mods) = false := by
    rw [AstFold.foldInstruction.eq_def]
    change (let a := ef.foldObjectExpr false objs
      let a := if a = true then a else f.foldDestZoneSpec a .graveyard
      if a = true then a else f.foldMoveMods a mods) = false
    dsimp only
    rw [hobjs]
    simp only [Bool.false_eq_true, ↓reduceIte, hdest, hmods]
  rw [AstFold.foldEffect.eq_def]
  change (let acc := f.foldTargetSpec false TargetSpec.none
    if acc = true then acc else f.foldInstruction acc (.moveZone objs .graveyard .sacrifice mods)) = false
  dsimp only
  rw [hts]
  simpa using hinstr

/-- CR 702.86a / CR 508.1m: `patternCouldMatchMask` for `.attacks (.sameAs .this)` checks
`m.hasAttack`. -/
theorem patternCouldMatchMask_annihilator (m : BatchEventMask) :
    patternCouldMatchMask m (.attacks (.sameAs .this)) = m.hasAttack := rfl

/-- CR 702.86a / CR 508.1m: A singleton `GameEvent.attackersDeclared` batch sets `hasAttack = true`
and passes `patternCouldMatchMask` for Annihilator. -/
theorem batchEventMask_ofBatch_attackersDeclared_an (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.attackersDeclared turn p decls cause] hcl
    m.hasAttack = true ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = true :=
  ⟨rfl, rfl⟩

/-- CR 508.3a / CR 508.4 / CR 702.86a: A singleton `GameEvent.becameAttacking` batch (entering
the battlefield attacking without being declared as an attacker) leaves `hasAttack = false` and
never passes `patternCouldMatchMask` for Annihilator. -/
theorem batchEventMask_ofBatch_becameAttacking_no_annihilator (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameAttacking turn eo tgt cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1g / CR 702.86a: A singleton `GameEvent.blockersDeclared` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Annihilator. -/
theorem batchEventMask_ofBatch_blockersDeclared_no_annihilator (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.86a: A singleton `GameEvent.becameBlocked` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Annihilator. -/
theorem batchEventMask_ofBatch_becameBlocked_no_annihilator (turn : Nat) (eo : EventObject)
    (blks : Array ObjectId) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blks cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.3d / CR 508.3a / CR 702.86a: A singleton `addedBlockers` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Annihilator. -/
theorem batchEventMask_ofBatch_addedBlockers_no_annihilator (turn : Nat) (eo : EventObject)
    (newBlks : Array ObjectId) (prevCnt totCnt : Nat) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch
      #[GameEvent.rules turn (.combat (.addedBlockers eo newBlks prevCnt totCnt)) cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.86a: A singleton `GameEvent.remainedUnblocked` batch leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Annihilator. -/
theorem batchEventMask_ofBatch_remainedUnblocked_no_annihilator (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 506.4 / CR 702.86a: A singleton `GameEvent.removedFromCombat` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Annihilator. -/
theorem batchEventMask_ofBatch_removedFromCombat_no_annihilator (turn : Nat) (eo : EventObject)
    (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.removedFromCombat turn eo cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 702.86a / CR 508.1m / CR 508.3a / CR 603.2: Across ANY batch of events,
`(BatchEventMask.ofBatch batch hcl).hasAttack = true` if and only if `batch` contains at least one
`.rules (.combat (.attackersDeclared _ _))` event. -/
theorem batchEventMask_ofBatch_hasAttack_iff_an (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasAttack = true ↔
      ∃ e ∈ batch, ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) :=
  TriggerCombatShared.batchEventMask_ofBatch_hasAttack_iff batch hcl

/-- CR 702.86a: `evalTriggerPred` on `.sameAs .this` reduces identically to `src.id == target.id`
(for both `matchCtx? = none` and `some mc`). -/
theorem evalTriggerPred_annihilator_sameAs_this (g : Game) (src target : GameObject)
    (srcCtrl : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_an src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_an src.id target.id

/-- CR 702.86a / CR 603.2c: `applyBatchGrouping .perOccurrence` is the identity. -/
theorem applyBatchGrouping_perOccurrence_an (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.86a: `matchAtomicPattern` for `annihilatorTrigger n` reduces directly to
`matchCombatPattern` on `.attacks (.sameAs .this)` with `grouping = .perOccurrence` and
`countIntoLk = false`. -/
theorem matchAtomicPattern_annihilator_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl (KeywordAbility.annihilatorTrigger n)
        (.attacks (.sameAs .this)) controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? := by
  unfold matchAtomicPattern
  dsimp only
  rw [triggerUsesEventAmount_annihilator n]
  rfl

/-- CR 702.86a / CR 107.3: `matchAtomicPattern` for `annihilatorXTrigger amount` (whenever
`amount` does not reference `ValueExpr.eventAmount`) reduces directly to `matchCombatPattern` on
`.attacks (.sameAs .this)` with `grouping = .perOccurrence` and `countIntoLk = false`. -/
theorem matchAtomicPattern_annihilatorX_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (amount : ValueExpr)
    (hnoEvt : triggerUsesEventAmount (KeywordAbility.annihilatorXTrigger amount) = false)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl (KeywordAbility.annihilatorXTrigger amount)
        (.attacks (.sameAs .this)) controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? := by
  unfold matchAtomicPattern
  dsimp only
  rw [hnoEvt]
  rfl

/-- Per-event matching payloads produced by `matchCombatPattern` for Annihilator's
`.attacks (.sameAs .this)` pattern at event index `eIdx`. -/
private def annihilatorAttackHitsAt (post : Game) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
    Array TriggerMatchPayload :=
  match e.change with
  | .rules (.combat (.attackersDeclared _ decls)) =>
    let matched : Array (GameObject × AttackTarget) :=
      decls.filterMap fun (eo, tgt) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, tgt) else none
    matched.map fun (aObj, tgt) =>
      let lkp := if aObj.id == src.id then some (post.snapshotPower aObj) else none
      let lkt := if aObj.id == src.id then some (post.snapshotToughness aObj) else none
      let defP? := match tgt with | .player d => some d | _ => none
      { eventIdx := eIdx, cause := some aObj, causeController := defP?,
        lastKnownPower := lkp, lastKnownToughness := lkt,
        groupSourceId? := some aObj.id }
  | _ => #[]

private theorem matchCombatPattern_annihilator_eq_foldl (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]? with
        | some e => hits ++ annihilatorAttackHitsAt post src i e
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_an (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]? with
      | some e => hits ++ annihilatorAttackHitsAt post src i e
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [annihilatorAttackHitsAt]
      cases hch : e.change with
      | engine _ => simp
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | attackersDeclared p decls =>
            dsimp only
            have hpred : ∀ (eo : EventObject),
                post.evalTriggerPred src srcCtrl
                  ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo))
                  (.sameAs .this) none matchCtx? =
                (src.id == ((eo.id.bind post.findLiveSourceObject?).getD
                  (damageSourceObjectFromLki eo)).id) := fun eo =>
              evalTriggerPred_annihilator_sameAs_this post src _ srcCtrl none matchCtx?
            have hg1 :
                (BatchGrouping.perOccurrence == BatchGrouping.perPlayerInBatch ||
                  decide (1 ≥ 2) && false) = false := rfl
            have hg2 : (BatchGrouping.perOccurrence == BatchGrouping.oncePerBatch) = false := rfl
            simp only [Bool.not_false, Bool.true_or, Bool.and_true, ↓reduceIte, hpred, hg1, hg2,
              Bool.false_eq_true]
            let m : Array (GameObject × AttackTarget) :=
              decls.filterMap fun (eo, tgt) =>
                let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
                if (src.id == aObj.id) = true then some (aObj, tgt) else none
            change (if (!m.isEmpty) = true then
              if (decide (m.size ≥ 1)) = true then
                ForInStep.yield
                  ((forIn m hits fun (aObj, tgt) h =>
                    pure (ForInStep.yield (h.push {
                      eventIdx := eIdx, cause := some aObj,
                      causeController := match tgt with | .player d => some d | _ => none,
                      lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
                      lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                      groupSourceId? := some aObj.id })) : Id (Array TriggerMatchPayload)).run)
              else ForInStep.yield hits
            else ForInStep.yield hits) = ForInStep.yield (hits ++ m.map _)
            cases hemp : m.isEmpty with
            | true =>
              have hnil : m = #[] := Array.isEmpty_iff.mp hemp
              simp [hnil]
            | false =>
              have hge1 : m.size ≥ 1 := by
                cases hsz : m.size with
                | zero => exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hsz) (by simp [hemp])
                | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
              simp only [Bool.not_false, ↓reduceIte, hge1, decide_true]
              congr 1
              have hinner := forIn_array_foldl_id_an m hits (fun h (aObj, tgt) =>
                h.push {
                  eventIdx := eIdx, cause := some aObj,
                  causeController := match tgt with | .player d => some d | _ => none,
                  lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
                  lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                  groupSourceId? := some aObj.id })
              dsimp only [Id.run, pure] at hinner ⊢
              rw [hinner, foldl_push_eq_append_map_an]
          | _ => simp
        | _ => simp

/-- CR 702.86a / CR 310.9b / CR 506.3 / CR 508.1m / CR 508.3a: Exact characterization of
`matchCombatPattern` on a singleton `GameEvent.attackersDeclared turn p decls cause` batch for
Annihilator's `.attacks (.sameAs .this)` pattern: produces one hit for each declaration in `decls`
whose resolved attacker has `id = src.id` (across player, planeswalker, and battle targets). -/
theorem matchCombatPattern_annihilator_singleton_event (post : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (matchCtx? : Option TriggerMatchCtx := none) :
    matchCombatPattern post #[GameEvent.attackersDeclared turn p decls cause]
        src srcCtrl .perOccurrence (.attacks (.sameAs .this)) false matchCtx? =
      (decls.filterMap fun (eo, tgt) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, tgt) else none).map fun (aObj, tgt) =>
        { eventIdx := 0, cause := some aObj,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
          lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
          groupSourceId? := some aObj.id } := by
  rw [matchCombatPattern_annihilator_eq_foldl]
  have hget : (#[GameEvent.attackersDeclared turn p decls cause] : Array GameEvent)[0]? =
      some (GameEvent.attackersDeclared turn p decls cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]
  rfl

/-- CR 702.86a / CR 310.9b / CR 506.3 / CR 508.1m / CR 508.3a: When `src` is declared as a sole
attacker (whether attacking a player, a planeswalker, or a battle), `matchAtomicPattern` for
`annihilatorTrigger n` produces exactly one hit with `cause = some src`. -/
theorem matchAtomicPattern_annihilator_singleton_self (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId) (atkSnap : EventObject) (tgt : AttackTarget)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = src) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[(atkSnap, tgt)] cause]
        board src srcCtrl (KeywordAbility.annihilatorTrigger n) (.attacks (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := some (post.snapshotPower src),
          lastKnownToughness := some (post.snapshotToughness src),
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_annihilator_eq_matchCombatPattern,
    matchCombatPattern_annihilator_singleton_event post turn p #[(atkSnap, tgt)] cause src srcCtrl matchCtx?]
  have hfm :
      (#[(atkSnap, tgt)].filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, t) else none) = #[(src, tgt)] := by
    apply Array.ext'
    simp [hres]
  rw [hfm]
  apply Array.ext'
  simp

/-- CR 702.86a / CR 508.1m / CR 508.3a: When `src` is declared attacking alongside any number of
other creatures (`before` and `after` whose resolved attackers all have `id ≠ src.id`),
`matchAtomicPattern` for `annihilatorTrigger n` fires exactly ONCE for `src`. -/
theorem matchAtomicPattern_annihilator_with_allies (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (before after : Array (EventObject × AttackTarget))
    (atkSnap : EventObject) (tgt : AttackTarget) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = src)
    (hbefore : ∀ pair ∈ before,
      ((pair.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki pair.1)).id ≠ src.id)
    (hafter : ∀ pair ∈ after,
      ((pair.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki pair.1)).id ≠ src.id) :
    matchAtomicPattern pre post
        #[GameEvent.attackersDeclared turn p (before ++ #[(atkSnap, tgt)] ++ after) cause]
        board src srcCtrl (KeywordAbility.annihilatorTrigger n) (.attacks (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := some (post.snapshotPower src),
          lastKnownToughness := some (post.snapshotToughness src),
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_annihilator_eq_matchCombatPattern,
    matchCombatPattern_annihilator_singleton_event post turn p _ cause src srcCtrl matchCtx?]
  let f : EventObject × AttackTarget → Option (GameObject × AttackTarget) := fun (eo, t) =>
    let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
    if src.id == aObj.id then some (aObj, t) else none
  have hnone : ∀ (xs : Array (EventObject × AttackTarget)),
      (∀ pair ∈ xs,
        ((pair.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki pair.1)).id ≠ src.id) →
      xs.toList.filterMap f = [] := fun xs hxs => by
    apply List.filterMap_eq_nil_iff.mpr
    intro pair hpair
    have hne := hxs pair (Array.mem_toList_iff.mp hpair)
    dsimp only [f]
    have hbeq : (src.id == ((pair.1.id.bind post.findLiveSourceObject?).getD
        (damageSourceObjectFromLki pair.1)).id) = false :=
      beq_false_of_ne hne.symm
    simp [hbeq]
  have hfm : (before ++ #[(atkSnap, tgt)] ++ after).filterMap f = #[(src, tgt)] := by
    apply Array.ext'
    rw [Array.toList_filterMap, Array.toList_append, Array.toList_append,
      List.filterMap_append, List.filterMap_append,
      hnone before hbefore, hnone after hafter]
    simp [f, hres]
  rw [hfm]
  apply Array.ext'
  simp

/-- CR 702.86a / CR 508.3a: When only other creatures (`id ≠ src.id`) are declared as attackers,
`matchAtomicPattern` for `annihilatorTrigger n` returns `#[]`. -/
theorem matchAtomicPattern_annihilator_other_attackers_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hother : ∀ pair ∈ decls,
      ((pair.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki pair.1)).id ≠ src.id) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause]
        board src srcCtrl (KeywordAbility.annihilatorTrigger n) (.attacks (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_annihilator_eq_matchCombatPattern,
    matchCombatPattern_annihilator_singleton_event post turn p decls cause src srcCtrl matchCtx?]
  apply Array.ext'
  rw [Array.toList_map, Array.toList_filterMap]
  have hnil : decls.toList.filterMap (fun (eo, tgt) =>
      let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
      if src.id == aObj.id then some (aObj, tgt) else none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro pair hpair
    have hne := hother pair (Array.mem_toList_iff.mp hpair)
    have hbeq : (src.id == ((pair.1.id.bind post.findLiveSourceObject?).getD
        (damageSourceObjectFromLki pair.1)).id) = false :=
      beq_false_of_ne hne.symm
    simp [hbeq]
  rw [hnil]
  rfl

/-- CR 508.3a / CR 508.4 / CR 702.86a: Entering the battlefield attacking (`becameAttacking`)
produces `#[]` for `annihilatorTrigger n`. -/
theorem matchAtomicPattern_annihilator_becameAttacking_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (eo : EventObject) (tgt : AttackTarget) (cause : EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.becameAttacking turn eo tgt cause]
        board src srcCtrl (KeywordAbility.annihilatorTrigger n) (.attacks (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_annihilator_eq_matchCombatPattern,
    matchCombatPattern_annihilator_eq_foldl]
  rfl

/-- CR 702.86a / CR 508.3a: Any singleton non-`attackersDeclared` event produces `#[]` for
`annihilatorTrigger n`. -/
theorem matchAtomicPattern_annihilator_nonAttack_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (e : GameEvent) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hnon : ∀ p decls, e.change ≠ .rules (.combat (.attackersDeclared p decls))) :
    matchAtomicPattern pre post #[e] board src srcCtrl (KeywordAbility.annihilatorTrigger n)
        (.attacks (.sameAs .this)) controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_annihilator_eq_matchCombatPattern,
    matchCombatPattern_annihilator_eq_foldl]
  have hhits : annihilatorAttackHitsAt post src 0 e = #[] := by
    unfold annihilatorAttackHitsAt
    cases hch : e.change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | combat c =>
        cases c with
        | attackersDeclared p decls => exact absurd hch (hnon p decls)
        | _ => rfl
      | _ => rfl
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append, hhits]

/-- CR 702.86a / CR 508.1m / CR 508.3a: General batch soundness for Annihilator's
`.attacks (.sameAs .this)` pattern: every emitted payload originates from an `attackersDeclared`
event in `batch` whose resolved attacker has `id = src.id`. -/
theorem matchAtomicPattern_annihilator_mem_sound (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hit : TriggerMatchPayload)
    (hmem : hit ∈ matchAtomicPattern pre post batch board src srcCtrl
      (KeywordAbility.annihilatorTrigger n) (.attacks (.sameAs .this))
      controlLostList matchCtx?) :
    ∃ (eIdx : Nat) (e : GameEvent) (p : PlayerId) (decls : Array (EventObject × AttackTarget))
      (eo : EventObject) (tgt : AttackTarget),
      batch[eIdx]? = some e ∧
      e.change = .rules (.combat (.attackersDeclared p decls)) ∧
      (eo, tgt) ∈ decls ∧
      ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id = src.id ∧
      hit.eventIdx = eIdx ∧
      hit.groupSourceId? = some src.id := by
  rw [matchAtomicPattern_annihilator_eq_matchCombatPattern,
    matchCombatPattern_annihilator_eq_foldl] at hmem
  suffices ∀ (idxs : List Nat) (acc : Array TriggerMatchPayload),
      (∀ h ∈ acc, ∃ eIdx e p decls eo tgt,
        batch[eIdx]? = some e ∧
        e.change = .rules (.combat (.attackersDeclared p decls)) ∧
        (eo, tgt) ∈ decls ∧
        ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id = src.id ∧
        h.eventIdx = eIdx ∧ h.groupSourceId? = some src.id) →
      hit ∈ idxs.foldl (fun hits i =>
        match batch[i]? with
        | some e => hits ++ annihilatorAttackHitsAt post src i e
        | none => hits) acc →
      ∃ eIdx e p decls eo tgt,
        batch[eIdx]? = some e ∧
        e.change = .rules (.combat (.attackersDeclared p decls)) ∧
        (eo, tgt) ∈ decls ∧
        ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)).id = src.id ∧
        hit.eventIdx = eIdx ∧ hit.groupSourceId? = some src.id from
    this (List.range' 0 batch.size 1) #[] (fun _ h => by simp at h) hmem
  intro idxs
  induction idxs with
  | nil => intro acc hacc h; exact hacc hit h
  | cons i rest ih =>
    intro acc hacc h
    simp only [List.foldl_cons] at h
    apply ih _ _ h
    intro h0 hh0
    cases hget : batch[i]? with
    | none =>
      simp only [hget] at hh0
      exact hacc h0 hh0
    | some e =>
      simp only [hget, Array.mem_append] at hh0
      rcases hh0 with hold | hnew
      · exact hacc h0 hold
      · unfold annihilatorAttackHitsAt at hnew
        cases hch : e.change with
        | engine _ => simp [hch] at hnew
        | rules r =>
          cases r with
          | combat c =>
            cases c with
            | attackersDeclared p decls =>
              simp only [hch] at hnew
              have hml := Array.mem_toList_iff.mpr hnew
              rw [Array.toList_map, List.mem_map] at hml
              rcases hml with ⟨⟨aObj, tgt⟩, hpair, rfl⟩
              rw [Array.toList_filterMap, List.mem_filterMap] at hpair
              rcases hpair with ⟨⟨eo, tgt'⟩, hdecl, hres⟩
              dsimp only at hres
              split at hres
              · rename_i heq
                injection hres with hpairEq
                injection hpairEq with haObj htgt
                subst haObj htgt
                have hid : ((eo.id.bind post.findLiveSourceObject?).getD
                    (damageSourceObjectFromLki eo)).id = src.id := (beq_iff_eq.mp heq).symm
                exact ⟨i, e, p, decls, eo, tgt', hget, hch, Array.mem_toList_iff.mp hdecl,
                  hid, rfl, congrArg some hid⟩
              · cases hres
            | _ => simp [hch] at hnew
          | _ => simp [hch] at hnew

/-! ### 7. CR 702.86a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Trigger Doubling, Departed-Player Filtering & Combat Reducers -/

/-- CR 113.6 / CR 702.86a: `(annihilatorTrigger n).activeZones` contains `zk` iff
`zk = .battlefield`. -/
theorem annihilatorTrigger_activeZones_iff (n : Nat) (zk : ZoneKind) :
    (KeywordAbility.annihilatorTrigger n).activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 113.6 / CR 702.86a / CR 107.3: `(annihilatorXTrigger amount).activeZones` contains `zk`
iff `zk = .battlefield`. -/
theorem annihilatorXTrigger_activeZones_iff (amount : ValueExpr) (zk : ZoneKind) :
    (KeywordAbility.annihilatorXTrigger amount).activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 603.4 / CR 702.86a: `annihilatorTrigger n` has no intervening-`"if"` clause, no outer
`when` conditions, and no optional-once-each-turn guard, so `triggerConditionHolds` is
unconditionally `true`. -/
theorem triggerConditionHolds_annihilator (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller (KeywordAbility.annihilatorTrigger n)
      cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.annihilatorTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.4 / CR 702.86a / CR 107.3: `annihilatorXTrigger amount` has no intervening-`"if"`
clause, no outer `when` conditions, and no optional-once-each-turn guard, so
`triggerConditionHolds` is unconditionally `true`. -/
theorem triggerConditionHolds_annihilatorX (g : Game) (controller : PlayerId) (amount : ValueExpr)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller (KeywordAbility.annihilatorXTrigger amount)
      cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.annihilatorXTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_an (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source causeEv?
    matchedPat? hnotBf hnotEmb hnotSpell

/-- CR 508.3a / CR 603.2d / CR 702.86a: Because Annihilator IS an attack trigger
(`GameEvent.attackersDeclared`), an attack-trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount false)) incEmb)`)
whose scope matches battlefield permanent `source` adds at least `extra` extra trigger copies
whenever at least one declared attacker in `decls` satisfies `pred`. -/
theorem extraTriggerCopies_annihilator_attackDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount false)) incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true)
    (hatkMatch : decls.any (fun (eo, _) =>
      g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject eo) pred) = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.attackersDeclared turn p decls cause))
      (matchedPat? := some (.attacks (.sameAs .this))) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source doubler
    (some (GameEvent.attackersDeclared turn p decls cause)) (some (.attacks (.sameAs .this)))
    sc extra (some (.attackedWith pred minCount false)) incEmb hsrcBf hnotEmb hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_attackedWith_attackersDeclared g doubler controller pred
      minCount turn p decls cause (some (.attacks (.sameAs .this))) hatkMatch)
    hscope

/-- CR 603.2d / CR 702.86a: A damage-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.dealtDamage ...)) incEmb)`) contributes `0` extra
trigger copies when the triggering event is `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_annihilator_damageDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (sc : ObjectFilter) (extra : Nat) (combatOnly noncombatOnly : Bool) (minAmt : Nat)
    (srcPred? : Option ObjectPred) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?)) incEmb))])
    (hnoEff : ∀ q ∈ g.activeEffects, ∀ oid ex d, q.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.attackersDeclared turn p decls cause))
      (matchedPat? := some (.attacks (.sameAs .this))) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.attackersDeclared turn p decls cause)) (some (.attacks (.sameAs .this)))
    sc extra (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?)) incEmb hsrcBf hperms
    hstat
    (TriggerCombatShared.extraTriggerEvOk_dealtDamage_attackersDeclared g doubler controller
      combatOnly noncombatOnly minAmt srcPred? turn p decls cause (some (.attacks (.sameAs .this))))
    hnoEff

/-- CR 603.2d / CR 702.86a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent `source`
adds at least `extra` extra trigger copies on `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_annihilator_unfilteredDoubler_adds (g : Game)
    (controller : PlayerId) (source doubler : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_unfilteredDoubler_adds g controller source doubler
    causeEv? matchedPat? sc extra incEmb hsrcBf hnotEmb hperms hstat hscope

/-- CR 603.2d / CR 702.86a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_annihilator_activeEffect_adds (g : Game)
    (controller : PlayerId) (source : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source causeEv?
    matchedPat? eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.86a: `enqueueWaitingTriggers` drops waiting triggers whose controller is
no longer in the game. -/
theorem enqueueWaitingTriggers_departed_noop_an (g : Game) (wt : WaitingTrigger)
    (hdep : g.stillInGame wt.controller = false) :
    g.enqueueWaitingTriggers #[wt] = g := by
  unfold enqueueWaitingTriggers
  dsimp only
  have hemp : (#[wt].filter (fun w => g.stillInGame w.controller)).isEmpty = true := by
    rw [Array.isEmpty_iff]
    apply Array.ext'
    simp [hdep]
  rw [hemp]
  rfl

/-- CR 110.1 / CR 702.26b: An object belongs to `g.battlefield` if and only if it belongs to
`g.zoneObjects .battlefield` and is not phased out. -/
theorem mem_battlefield_iff_an (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold battlefield
  rw [Array.mem_filter]
  simp

/-- CR 702.26b: A phased-out permanent (`o.status.phasedOut = true`) is never in `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_an (g : Game) (o : GameObject)
    (hpo : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_an]
  intro h
  rw [hpo] at h
  exact Bool.noConfusion h.2

/-- CR 508.1m: `applyCombatEvent` on a singleton `attackersDeclared` sets
`status.attackingTarget = some tgt` (so `status.attacking = true`). -/
theorem applyCombatEvent_attackersDeclared_singleton_sets_attacking_an (g : Game)
    (p : PlayerId) (eo : EventObject) (tgt : AttackTarget) (oid : ObjectId) (idx : Nat)
    (o : GameObject)
    (hid : eo.id = some oid)
    (hidx : g.findObjectIdx? oid = some idx)
    (hlt : idx < g.objects.size)
    (ho : g.objects[idx]'hlt = o) :
    let g' := applyCombatEvent g (.attackersDeclared p #[(eo, tgt)])
    ∃ hlt' : idx < g'.objects.size,
      (g'.objects[idx]'hlt').status.attacking = true ∧
      (g'.objects[idx]'hlt').status.attackingTarget = some tgt := by
  have hg' : applyCombatEvent g (.attackersDeclared p #[(eo, tgt)]) =
      g.setObjectAt idx { o with status := { o.status with attackingTarget := some tgt } }
        hlt (by simp [ho]) (by simp [ho]) := by
    unfold applyCombatEvent
    dsimp only
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
    have hbind : eo.id.bind g.findObjectIdx? = some idx := by simp [hid, hidx]
    split
    · rename_i i h
      have hi_eq : i = idx := Option.some.inj (h.symm.trans hbind)
      subst hi_eq
      simp [ho]
    · rename_i h
      exact absurd (h.symm.trans hbind) (by simp)
  dsimp only
  rw [hg']
  refine ⟨by simp [Game.setObjectAt, hlt], ?_, ?_⟩
  · simp [Game.setObjectAt, Status.attacking]
  · simp [Game.setObjectAt]

/-- CR 506.4: `applyCombatEvent` on `.removedFromCombat eo` clears `status.attackingTarget = none`
(so `status.attacking = false`). -/
theorem applyCombatEvent_removedFromCombat_clears_attacking_an (g : Game)
    (eo : EventObject) (oid : ObjectId) (idx : Nat) (o : GameObject)
    (hid : eo.id = some oid)
    (hidx : g.findObjectIdx? oid = some idx)
    (hlt : idx < g.objects.size)
    (ho : g.objects[idx]'hlt = o) :
    let g' := applyCombatEvent g (.removedFromCombat eo)
    ∃ hlt' : idx < g'.objects.size,
      (g'.objects[idx]'hlt').status.attacking = false ∧
      (g'.objects[idx]'hlt').status.attackingTarget = none := by
  have hg' : applyCombatEvent g (.removedFromCombat eo) =
      g.setObjectAt idx { o with status :=
        { o.status with attackingTarget := none, blocking := #[], blocked := false } }
        hlt (by simp [ho]) (by simp [ho]) := by
    unfold applyCombatEvent
    dsimp only
    have hbind : eo.id.bind g.findObjectIdx? = some idx := by simp [hid, hidx]
    split
    · rename_i i h
      have hi_eq : i = idx := Option.some.inj (h.symm.trans hbind)
      subst hi_eq
      simp [ho]
    · rename_i h
      exact absurd (h.symm.trans hbind) (by simp)
  dsimp only
  rw [hg']
  refine ⟨by simp [Game.setObjectAt, hlt], ?_, ?_⟩
  · simp [Game.setObjectAt, Status.attacking]
  · simp [Game.setObjectAt]

/-! ### 8. CR 702.86a / CR 107.1b / CR 107.3 / CR 110.1 / CR 113.7a / CR 115.10a / CR 310.9d / CR 400.7 / CR 506.2 / CR 506.4c / CR 508.5 / CR 608.2h / CR 613.1b / CR 701.21a / CR 702.12b / CR 702.26b / CR 800.4a — Defending Player, Count Range & Candidate-Permanent Resolution -/

/-- CR 506.2 / CR 508.5 / CR 702.86a / CR 800.4a: For an unattached live creature on the
battlefield currently attacking player `d`, `EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer`
resolves to `#[d]` when `d` is still in the game and `#[]` when `d` has left the game. -/
theorem evalPlayer_defendingPlayer_live_player_an (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject) (d : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none) (htgt : src.status.attackingTarget = some (.player d)) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer =
      if g.stillInGame d then #[d] else #[] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_live_player EvalExpr.fullOps g (interpEnv g ctx)
    sid src d rfl (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki])
    (by simp [interpEnv, EvalEnv.ofInterpCtx]) (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid])
    hlive hbf hatk hunatt htgt

/-- CR 506.2 / CR 508.5 / CR 702.86a: For an unattached live creature on the battlefield attacking
a live battlefield planeswalker `pw` controlled by living opponent `dp` (with no prior combat
departures in `g.events = #[]`), `EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer`
resolves to `#[dp]`. -/
theorem evalPlayer_defendingPlayer_live_planeswalker_an (g : Game) (ctx : InterpCtx)
    (sid pwId : ObjectId) (src pw : GameObject) (dp : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.planeswalker pwId))
    (hevs : g.events = #[])
    (hpwFind : g.findObject? pwId = some pw) (hpwBf : pw.isOnBattlefield = true)
    (hpwType : g.isPlaneswalker pw = true) (hpwCtrl : g.controllerOf pw = some dp)
    (hopp : g.isLivingOpponentOf ((g.controllerOf src).getD src.owner) dp = true)
    (hdpLive : g.stillInGame dp = true) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[dp] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_live_planeswalker EvalExpr.fullOps g
    (interpEnv g ctx) sid pwId src pw dp rfl (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki])
    (by simp [interpEnv, EvalEnv.ofInterpCtx]) (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid])
    hlive hbf hatk hunatt htgt hevs hpwFind hpwBf hpwType hpwCtrl hopp hdpLive

/-- CR 506.4c / CR 508.5 / CR 702.86a: When the planeswalker being attacked by a live creature on
the battlefield was removed from combat while the attacker stays in combat,
`EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[]` (no defending player). -/
theorem evalPlayer_defendingPlayer_live_planeswalker_removed_an (g : Game) (ctx : InterpCtx)
    (sid pwId : ObjectId) (src : GameObject)
    (evs : Array GameEvent) (turn : Nat) (pwSnap : EventObject)
    (cause : EventCause) (batch : Option BatchId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.planeswalker pwId))
    (hevs : g.events = evs.push (.rules turn (.combat (.removedFromCombat pwSnap)) cause batch))
    (hpwSnap : pwSnap.id = some pwId) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_live_planeswalker_removed EvalExpr.fullOps g
    (interpEnv g ctx) sid pwId src evs turn pwSnap cause batch rfl
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki]) (by simp [interpEnv, EvalEnv.ofInterpCtx])
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid]) hlive hbf hatk hunatt htgt hevs hpwSnap

/-- CR 310.9d / CR 506.2 / CR 508.5 / CR 702.86a: For an unattached live creature on the
battlefield attacking a live battlefield battle `b` whose protector (or controller fallback) is
living opponent `dp` (with no prior combat departures in `g.events = #[]`),
`EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer` resolves to `#[dp]`. -/
theorem evalPlayer_defendingPlayer_live_battle_an (g : Game) (ctx : InterpCtx)
    (sid bId : ObjectId) (src b : GameObject) (dp : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.battle bId))
    (hevs : g.events = #[])
    (hbFind : g.findObject? bId = some b) (hbBf : b.isOnBattlefield = true)
    (hbType : g.isBattle b = true)
    (hbProt : b.status.protector.orElse (fun _ => g.controllerOf b) = some dp)
    (hopp : g.isLivingOpponentOf ((g.controllerOf src).getD src.owner) dp = true)
    (hdpLive : g.stillInGame dp = true) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[dp] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_live_battle EvalExpr.fullOps g
    (interpEnv g ctx) sid bId src b dp rfl (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki])
    (by simp [interpEnv, EvalEnv.ofInterpCtx]) (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid])
    hlive hbf hatk hunatt htgt hevs hbFind hbBf hbType hbProt hopp hdpLive

/-- CR 310.9d / CR 506.4c / CR 508.5 / CR 702.86a: When the battle being attacked by a live
creature on the battlefield was removed from combat while the attacker stays in combat,
`EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[]` (no defending player). -/
theorem evalPlayer_defendingPlayer_live_battle_removed_an (g : Game) (ctx : InterpCtx)
    (sid bId : ObjectId) (src : GameObject)
    (evs : Array GameEvent) (turn : Nat) (bSnap : EventObject)
    (cause : EventCause) (batch : Option BatchId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.battle bId))
    (hevs : g.events = evs.push (.rules turn (.combat (.removedFromCombat bSnap)) cause batch))
    (hbSnap : bSnap.id = some bId) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_live_battle_removed EvalExpr.fullOps g
    (interpEnv g ctx) sid bId src evs turn bSnap cause batch rfl
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki]) (by simp [interpEnv, EvalEnv.ofInterpCtx])
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid]) hlive hbf hatk hunatt htgt hevs hbSnap

/-- CR 113.7a / CR 506.4 / CR 508.5 (second sentence) / CR 702.86a / CR 800.4a: When an
unattached attacking creature was removed from combat before Annihilator resolved (with
`.removedFromCombat atkSnap` at the end of `g.events` carrying `attackingTarget = some (.player d)`),
`EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer` still resolves to `#[d]` if `d` is still
in the game (and `#[]` if `d` has left the game). -/
theorem evalPlayer_defendingPlayer_removedFromCombat_player_an (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject) (d : PlayerId)
    (evs : Array GameEvent) (turn : Nat) (atkSnap : EventObject)
    (cause : EventCause) (batch : Option BatchId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hsrcId : src.id = sid) (hnotAtk : src.status.attacking = false)
    (hnotLki : src.isLkiSnapshot = false) (hunatt : src.attachedTo = none)
    (hevs : g.events = evs.push (.rules turn (.combat (.removedFromCombat atkSnap)) cause batch))
    (hsnapId : atkSnap.id = some sid) (hsnapAtk : atkSnap.attacking = true)
    (hsnapTgt : atkSnap.attackingTarget = some (.player d)) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer =
      if g.stillInGame d then #[d] else #[] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_removedFromCombat_player EvalExpr.fullOps g
    (interpEnv g ctx) sid src d evs turn atkSnap cause batch rfl
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki]) (by simp [interpEnv, EvalEnv.ofInterpCtx])
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid]) hlive hsrcId hnotAtk hnotLki hunatt hevs
    hsnapId hsnapAtk hsnapTgt

/-- CR 113.7a / CR 400.7 / CR 508.5 (second sentence) / CR 608.2h / CR 702.86a / CR 800.4a:
When an attacking creature left the battlefield before Annihilator resolved (with a
battlefield-leaving `ZoneEvent.moved atkSnap ... .battlefield toZ ...` at the end of `g.events`
carrying `attackingTarget = some (.player d)`),
`EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer` still resolves to `#[d]` if `d` is still
in the game (and `#[]` if `d` has left the game). -/
theorem evalPlayer_defendingPlayer_leftBattlefield_player_an (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (d : PlayerId)
    (evs : Array GameEvent) (turn : Nat) (atkSnap after : EventObject) (toZ : Zone)
    (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition)
    (cause : EventCause) (batch : Option BatchId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hnone : g.findLiveSourceObject? sid = none)
    (hlkiSnap : ∀ eo, (interpEnv g ctx).lkiOf? sid = some eo ∨ g.lastKnownBefore? sid = some eo →
      eo.id = some sid ∧ eo.attachedTo = none)
    (hevs : g.events = evs.push
      (.rules turn (.zone (.moved atkSnap after .battlefield toZ verb actor entersWith libPos false)) cause batch))
    (hsnapId : atkSnap.id = some sid) (hsnapAtk : atkSnap.attacking = true)
    (htoZ : toZ ≠ .battlefield)
    (hsnapTgt : atkSnap.attackingTarget = some (.player d)) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer =
      if g.stillInGame d then #[d] else #[] := by
  unfold EvalExpr.evalPlayer
  exact EvalExpr.evalPlayerWith_defendingPlayer_leftBattlefield_player EvalExpr.fullOps g
    (interpEnv g ctx) sid d evs turn atkSnap after toZ verb actor entersWith libPos
    cause batch rfl (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki])
    (by simp [interpEnv, EvalEnv.ofInterpCtx]) (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid])
    hnone hlkiSnap hevs hsnapId hsnapAtk htoZ hsnapTgt

/-- CR 702.86a / CR 800.4a: When `.defendingPlayer` resolves to singleton `#[d]` and `d` is still
in the game, `resolveLivingMoveChooser` returns `some d`. -/
theorem resolveLivingMoveChooser_defendingPlayer_some (g : Game) (ctx : InterpCtx) (d : PlayerId)
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d])
    (hlive : g.stillInGame d = true) :
    resolveLivingMoveChooser g (interpEnv g ctx) ctx (.player .defendingPlayer) = some d := by
  unfold resolveLivingMoveChooser
  dsimp only
  rw [hdef]
  simp [Array.find?, hlive]

/-- CR 702.86a / CR 800.4a: When `.defendingPlayer` resolves to `#[]`, `resolveLivingMoveChooser`
returns `none`. -/
theorem resolveLivingMoveChooser_defendingPlayer_none_empty (g : Game) (ctx : InterpCtx)
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[]) :
    resolveLivingMoveChooser g (interpEnv g ctx) ctx (.player .defendingPlayer) = none := by
  unfold resolveLivingMoveChooser
  dsimp only
  rw [hdef]
  rfl

/-- CR 702.86a / CR 800.4a: When `.defendingPlayer` resolves to `#[d]` for a departed player `d`
(`g.stillInGame d = false`), `resolveLivingMoveChooser` returns `none`. -/
theorem resolveLivingMoveChooser_defendingPlayer_none_departed (g : Game) (ctx : InterpCtx)
    (d : PlayerId)
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d])
    (hdep : g.stillInGame d = false) :
    resolveLivingMoveChooser g (interpEnv g ctx) ctx (.player .defendingPlayer) = none := by
  unfold resolveLivingMoveChooser
  dsimp only
  rw [hdef]
  simp [Array.find?, hdep]

/-- CR 702.86a: Fixed `Annihilator n` evaluates `ValueExpr.const (Int.ofNat n)` to `Int.ofNat n`,
so its `.toNat` count is `n`. -/
theorem evalValue_annihilator_const (g : Game) (env : EvalEnv) (n : Nat) :
    EvalExpr.evalValue g env (.const (Int.ofNat n)) = Int.ofNat n := by
  unfold EvalExpr.evalValue EvalExpr.evalValueWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.evalValueFuel.eq_def]
  rfl

/-- CR 702.86a: Fixed `Annihilator n` evaluates `evalInterpCountRange` to exact `(n, n)`. -/
theorem evalInterpCountRange_annihilator_const (g : Game) (env : EvalEnv) (n : Nat) :
    evalInterpCountRange g env (.exact (.const (Int.ofNat n))) = (n, n) := by
  unfold evalInterpCountRange
  dsimp only
  rw [evalValue_annihilator_const]
  rfl

/-- CR 107.1b / CR 702.86a: Dynamic `Annihilator X` clamps any non-positive value `≤ 0` to `0`. -/
theorem evalInterpCountRange_annihilatorX_nonpos (g : Game) (env : EvalEnv) (amount : ValueExpr)
    (hle : EvalExpr.evalValue g env amount ≤ 0) :
    (EvalExpr.evalValue g env amount).toNat = 0 ∧
    evalInterpCountRange g env (.exact amount) = (0, 0) := by
  have h0 : (EvalExpr.evalValue g env amount).toNat = 0 := by omega
  exact ⟨h0, by unfold evalInterpCountRange; dsimp only; rw [h0]⟩

private theorem evalDefendingPlayer_eq_evalPlayer_an (g : Game) (env : EvalEnv) :
    EvalExpr.evalDefendingPlayer EvalExpr.fullOps g env =
      EvalExpr.evalPlayer g env .defendingPlayer := by
  unfold EvalExpr.evalPlayer EvalExpr.evalPlayerWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.evalPlayerFuel.eq_def]
  rfl

private theorem collectInZonesCandidates_battlefield_clean_an (g : Game) (env : EvalEnv)
    (hlki : env.lkiObjects = #[]) :
    EvalExpr.collectInZonesCandidates EvalExpr.fullOps g env #[.battlefield] false
      (g.players.map (·.id)) false #[] #[] =
      (g.battlefield.map ObjectView.live, false) := by
  unfold EvalExpr.collectInZonesCandidates
  rw [hlki]
  dsimp only [Id.run]
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, bind, pure,
    Array.filter_empty, Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty,
    Bool.not_true, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_false,
    Array.contains_empty]
  have hfun : (fun o (r : Array ObjectView) =>
      (if (EvalExpr.fullOps.ok o && !(#[] : Array (ObjectId × EventObject)).any (fun x => x.1 == o.id)) = true then
        ForInStep.yield (r.push (ObjectView.live o))
      else ForInStep.yield r : Id (ForInStep (Array ObjectView)))) =
      (fun o r => pure (ForInStep.yield (r.push (ObjectView.live o)))) := by
    funext o r
    have hok : EvalExpr.fullOps.ok o = true := rfl
    simp [hok, pure]
  change ((forIn g.battlefield (#[] : Array ObjectView) fun o r =>
      if (EvalExpr.fullOps.ok o && !(#[] : Array (ObjectId × EventObject)).any (fun x => x.1 == o.id)) = true then
        ForInStep.yield (r.push (ObjectView.live o))
      else ForInStep.yield r : Id (Array ObjectView)), false) =
    (g.battlefield.map ObjectView.live, false)
  rw [hfun, forIn_array_foldl_id_an]
  dsimp only [pure]
  rw [foldl_push_eq_append_map_an, Array.empty_append]

private theorem evalObjectPredFuel_controlledBy_defendingPlayer_an (g : Game) (env : EvalEnv)
    (o : GameObject) (d : PlayerId) (fuel : Nat)
    (hboard : env.lookBackState? = none)
    (hdef : EvalExpr.evalPlayer g env .defendingPlayer = #[d])
    (hlive : g.stillInGame d = true) :
    EvalExpr.evalObjectPredFuel EvalExpr.fullOps g env (.live o)
      (.controlledBy .defendingPlayer) {} (fuel + 3) = g.controlledBy o d := by
  rw [EvalExpr.evalObjectPredFuel.eq_def]
  have hst : EvalExpr.boardState g env = g := by unfold EvalExpr.boardState; simp [hboard]
  simp only [hst, EvalExpr.viewController?, ObjectView.isLive, Bool.not_true]
  unfold Game.controlledBy
  cases hctrl : g.controllerOf o with
  | none => rfl
  | some ctrl =>
    dsimp only
    rw [EvalExpr.matchesPlayerFilterFuel.eq_def]
    dsimp only [PlayerFilter.defendingPlayer, EvalExpr.matchesPlayerRelation]
    rw [hst]
    rw [EvalExpr.evalPlayerPredFuel.eq_def]
    dsimp only [EvalExpr.evalPlayerPredLeaf]
    rw [hst, evalDefendingPlayer_eq_evalPlayer_an, hdef, array_singleton_contains_playerId_an]
    cases hbeq : (ctrl == d) with
    | true =>
      have hcd : ctrl = d := beq_iff_eq.mp hbeq
      subst hcd
      simp [hlive]
    | false =>
      cases g.stillInGame ctrl <;> simp [hbeq]

/-- CR 702.86a / CR 110.1 / CR 115.10a / CR 613.1b / CR 701.21a / CR 702.12b / CR 702.26b:
When `g.currentTriggerLkiObjects = #[]` and `.defendingPlayer` resolves to living player `#[d]`,
Annihilator's candidate expression `.inZones .battlefield (.controlledBy .defendingPlayer)`
evaluates identically to `g.permanentsOf d`—all phased-in battlefield permanents controlled by `d`
after Layer 2 (including Indestructible, Hexproof, Shroud, and Protection permanents, while
excluding phased-out permanents, off-battlefield objects, and permanents controlled by other
players). -/
theorem resolveLiveObjects_annihilator_eq_permanentsOf (g : Game) (ctx : InterpCtx) (d : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d])
    (hlive : g.stillInGame d = true) :
    resolveLiveObjects g (interpEnv g ctx) (.inZones .battlefield (.controlledBy .defendingPlayer)) =
      g.permanentsOf d := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith EvalExpr.defaultEvalFuel
  have hex : ZoneSetSpec.battlefield.zones.contains .exile = false := by
    simp [ZoneSetSpec.battlefield]; decide
  simp only [hex, Bool.false_eq_true, ↓reduceIte]
  rw [EvalExpr.evalObjectsFuel.eq_def]
  have hst : EvalExpr.boardState g (interpEnv g ctx) = g := by
    unfold EvalExpr.boardState interpEnv EvalEnv.ofInterpCtx; rfl
  change (EvalExpr.evalInZonesFuel EvalExpr.fullOps g (interpEnv g ctx) #[.battlefield] false
    ((EvalExpr.boardState g (interpEnv g ctx)).players.map (·.id))
    (.controlledBy .defendingPlayer) (fun _ => true) 4095).filterMap ObjectView.live? =
    g.permanentsOf d
  rw [EvalExpr.evalInZonesFuel.eq_def]
  have hpo : EvalExpr.predMentionsPhasedOut (.controlledBy .defendingPlayer) = false := by
    rw [EvalExpr.predMentionsPhasedOut.eq_def]
  have hatt : EvalExpr.attachedToHostExprs (.controlledBy .defendingPlayer) = #[] := by
    rw [EvalExpr.attachedToHostExprs.eq_def]
  have hhoist : EvalExpr.predHasHoistableRefs (.controlledBy .defendingPlayer) = false := by
    rw [EvalExpr.predHasHoistableRefs.eq_def]
  have hcoll := collectInZonesCandidates_battlefield_clean_an g (interpEnv g ctx)
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki])
  simp only [hst, hpo, hatt, hhoist, ite_self, Array.isEmpty_empty, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.and_false, hcoll]
  cases hbf : g.battlefield.isEmpty with
  | true =>
    have hemp : g.battlefield = #[] := Array.isEmpty_iff.mp hbf
    simp [hemp, Game.permanentsOf]
  | false =>
    have hmapNe : (g.battlefield.map ObjectView.live).isEmpty = false := by
      simpa [Array.isEmpty_iff_size_eq_zero] using hbf
    simp only [hmapNe, Bool.false_eq_true, ↓reduceIte, Array.size_singleton,
      Bool.not_false, Bool.true_or, Bool.and_true, beq_self_eq_true]
    have hpred : ∀ o : GameObject,
        EvalExpr.evalObjectPredFuel EvalExpr.fullOps g (interpEnv g ctx) (.live o)
          (.controlledBy .defendingPlayer) {} 4094 = g.controlledBy o d := fun o =>
      evalObjectPredFuel_controlledBy_defendingPlayer_an g (interpEnv g ctx) o d 4091
        (by simp [interpEnv, EvalEnv.ofInterpCtx]) hdef hlive
    unfold Game.permanentsOf
    apply Array.ext'
    rw [Array.toList_filterMap, Array.toList_filter, Array.toList_map, Array.toList_filter]
    induction g.battlefield.toList with
    | nil => rfl
    | cons o rest ih =>
      simp only [List.map_cons, List.filter_cons, hpred o]
      cases g.controlledBy o d with
      | true =>
        simp only [↓reduceIte, List.filterMap_cons, ObjectView.live?]
        exact congrArg (o :: ·) ih
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- CR 702.86a / CR 110.1 / CR 115.10a / CR 613.1b / CR 701.21a / CR 702.12b / CR 702.26b:
Exact membership characterization of Annihilator's raw sacrifice candidate pool: an object `o` is
an Annihilator candidate iff `o ∈ g.battlefield` (phased-in battlefield permanent) and
`g.controlledBy o d = true`—completely independent of `o` having Indestructible, Hexproof, Shroud,
or Protection. -/
theorem mem_annihilator_candidates_iff (g : Game) (ctx : InterpCtx) (d : PlayerId)
    (o : GameObject)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d])
    (hlive : g.stillInGame d = true) :
    o ∈ resolveLiveObjects g (interpEnv g ctx)
        (.inZones .battlefield (.controlledBy .defendingPlayer)) ↔
      o ∈ g.battlefield ∧ g.controlledBy o d = true := by
  rw [resolveLiveObjects_annihilator_eq_permanentsOf g ctx d hlki hdef hlive]
  unfold Game.permanentsOf
  rw [Array.mem_filter]

/-! ### 9. CR 702.86a–b / CR 101.2 / CR 101.3 / CR 107.1b / CR 113.7a / CR 400.3 / CR 608.2d / CR 701.21a / CR 702.12b / CR 800.4a — End-to-End Resolution, Choice Validation, Continuation & Sacrifice Execution -/

/-- CR 702.86a: Fixed `annihilatorTrigger n`'s effect body is the `.moveZone` sacrifice-choice
instruction for `.const (Int.ofNat n)`. -/
theorem annihilatorTrigger_body_eq (n : Nat) :
    (KeywordAbility.annihilatorTrigger n).effect.body =
      .moveZone (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer,
                            count := .exact (.const (Int.ofNat n)) } } := rfl

/-- CR 702.86a / CR 107.3: Dynamic `annihilatorXTrigger amount`'s effect body is the `.moveZone`
sacrifice-choice instruction for `amount`. -/
theorem annihilatorXTrigger_body_eq (amount : ValueExpr) :
    (KeywordAbility.annihilatorXTrigger amount).effect.body =
      .moveZone (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer,
                            count := .exact amount } } := rfl

/-- CR 702.86a / CR 800.4a: When no living defending player exists (e.g., defending player left the
game or attacked planeswalker/battle left combat), resolving Annihilator is a pure no-op `(g, #[])`. -/
theorem execMoveZone_annihilator_departed (g : Game) (ctx : InterpCtx) (amtExpr : ValueExpr)
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[]) :
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer, count := .exact amtExpr } } =
      (g, #[]) :=
  execMoveZone_annihilator_no_chooser g ctx amtExpr
    (resolveLivingMoveChooser_defendingPlayer_none_empty g ctx hdef)

/-- CR 702.86a: Resolving `Annihilator 0` logs `"has no permanent to sacrifice"` with no prompt,
no sacrifices, and `#[]` continuations. -/
theorem execMoveZone_annihilator_zero (g : Game) (ctx : InterpCtx) (d : PlayerId)
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d])
    (hlive : g.stillInGame d = true) :
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer,
                            count := .exact (.const (Int.ofNat 0)) } } =
      (g.logMsg s!"{g.playerName d} has no permanent to sacrifice", #[]) :=
  execMoveZone_annihilator_empty_or_zero g ctx (.const (Int.ofNat 0)) d
    (resolveLivingMoveChooser_defendingPlayer_some g ctx d hdef hlive)
    (by
      dsimp only
      rw [evalValue_annihilator_const]
      simp)

/-- CR 107.1b / CR 702.86a: Resolving `Annihilator X` when `X` evaluates to `≤ 0` clamps to `0`
and logs `"has no permanent to sacrifice"` with no prompt, no sacrifices, and `#[]` continuations. -/
theorem execMoveZone_annihilatorX_nonpos (g : Game) (ctx : InterpCtx) (amount : ValueExpr)
    (d : PlayerId)
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d])
    (hlive : g.stillInGame d = true)
    (hle : EvalExpr.evalValue g (interpEnv g ctx) amount ≤ 0) :
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer, count := .exact amount } } =
      (g.logMsg s!"{g.playerName d} has no permanent to sacrifice", #[]) :=
  execMoveZone_annihilator_empty_or_zero g ctx amount d
    (resolveLivingMoveChooser_defendingPlayer_some g ctx d hdef hlive)
    (by simp [(evalInterpCountRange_annihilatorX_nonpos g (interpEnv g ctx) amount hle).1])

/-- CR 702.86a / CR 101.2 / CR 701.21a: When the defending player `d` controls zero sacrificeable
permanents (either `g.permanentsOf d = #[]` or every permanent `o ∈ g.permanentsOf d` is blocked
by `cantSacrificeObject`), resolving Annihilator logs `"has no permanent to sacrifice"` with no
prompt, no sacrifices, and `#[]` continuations. -/
theorem execMoveZone_annihilator_no_sacrificeable_permanents (g : Game) (ctx : InterpCtx)
    (amtExpr : ValueExpr) (d : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d])
    (hlive : g.stillInGame d = true)
    (hnone : ∀ o ∈ g.permanentsOf d,
      g.cantSacrificeObject d o (causeCtrl? :=
        match (interpCause g ctx).unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none) = true) :
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer, count := .exact amtExpr } } =
      (g.logMsg s!"{g.playerName d} has no permanent to sacrifice", #[]) := by
  apply execMoveZone_annihilator_empty_or_zero g ctx amtExpr d
    (resolveLivingMoveChooser_defendingPlayer_some g ctx d hdef hlive)
  dsimp only
  rw [resolveLiveObjects_annihilator_eq_permanentsOf g ctx d hlki hdef hlive]
  have hemp : ∀ (ctrl? : Option PlayerId),
      ctrl? = (match (interpCause g ctx).unreplaced with | .oneShotEffect _ _ c? => c? | _ => none) →
      ((g.permanentsOf d).filter (fun o => !g.cantSacrificeObject d o (causeCtrl? := ctrl?))).isEmpty = true := by
    intro ctrl? hctrl
    subst hctrl
    rw [Array.isEmpty_iff]
    apply Array.ext'
    rw [Array.toList_filter]
    apply List.filter_eq_nil_iff.mpr
    intro o ho
    rw [hnone o (Array.mem_toList_iff.mp ho)]
    decide
  rw [hemp _ (by cases (interpCause g ctx).unreplaced <;> rfl)]
  rfl

/-- CR 702.86a / CR 101.3 / CR 107.3 / CR 701.21a: When `amount` evaluates to `Int.ofNat n`
(`n > 0`) and defending player `d` controls `0 < (g.permanentsOf d).size ≤ n` sacrificeable
permanents (outside the `n = 1` all-creatures fast path), resolving `Annihilator X` immediately
sacrifices ALL `g.permanentsOf d` in a single simultaneous batch via `sacrificePermanentsLoop`
with no interactive prompt (`conts = #[]`). -/
theorem execMoveZone_annihilatorX_le_simultaneous (g : Game) (ctx : InterpCtx) (amount : ValueExpr)
    (n : Nat) (d : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d])
    (hlive : g.stillInGame d = true)
    (hval : EvalExpr.evalValue g (interpEnv g ctx) amount = Int.ofNat n)
    (hpos : 0 < n)
    (hnoCant : ∀ o ∈ g.permanentsOf d,
      g.cantSacrificeObject d o (causeCtrl? :=
        match (interpCause g ctx).unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none) = false)
    (hnonEmpty : (g.permanentsOf d).isEmpty = false)
    (hnotFast :
      (n == 1 && (g.permanentsOf d).all (g.isCreature ·) &&
        (g.permanentsOf d).size == (g.sacrificeCreatureChoices d).size) = false)
    (hle : (g.permanentsOf d).size ≤ n) :
    let cause := interpCause g ctx
    let preBf := g.battlefield
    let pairs := (g.permanentsOf d).map fun o => (d, o.id)
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer,
                            count := .exact amount } } =
      (g.withBatch (some cause) fun g =>
        g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := some cause), #[]) := by
  have hraw := resolveLiveObjects_annihilator_eq_permanentsOf g ctx d hlki hdef hlive
  have hfilt : ∀ (ctrl? : Option PlayerId),
      ctrl? = (match (interpCause g ctx).unreplaced with | .oneShotEffect _ _ c? => c? | _ => none) →
      (g.permanentsOf d).filter (fun o => !g.cantSacrificeObject d o (causeCtrl? := ctrl?)) =
        g.permanentsOf d := by
    intro ctrl? hctrl
    subst hctrl
    apply Array.ext'
    rw [Array.toList_filter]
    apply List.filter_eq_self.mpr
    intro o ho
    rw [hnoCant o (Array.mem_toList_iff.mp ho)]
    rfl
  have htoNat : (EvalExpr.evalValue g (interpEnv g ctx) amount).toNat = n := by
    rw [hval]; rfl
  have hres := execMoveZone_annihilator_le_auto g ctx amount d
    (resolveLivingMoveChooser_defendingPlayer_some g ctx d hdef hlive)
    (by dsimp only; rw [hraw, hfilt _ (by cases (interpCause g ctx).unreplaced <;> rfl)]; exact hnonEmpty)
    (by rw [htoNat]; exact hpos)
    (by dsimp only; rw [hraw, hfilt _ (by cases (interpCause g ctx).unreplaced <;> rfl), htoNat]; exact hnotFast)
    (by dsimp only; rw [hraw, hfilt _ (by cases (interpCause g ctx).unreplaced <;> rfl), htoNat]; exact hle)
  dsimp only at hres ⊢
  rw [hraw, hfilt _ (by cases (interpCause g ctx).unreplaced <;> rfl)] at hres
  exact hres

/-- CR 702.86a / CR 101.3 / CR 701.21a: When defending player `d` controls `0 < cands.size ≤ n`
sacrificeable permanents (outside the `n = 1` all-creatures fast path), resolving `Annihilator n`
immediately sacrifices ALL `cands` in a single simultaneous batch via `sacrificePermanentsLoop`
with no interactive prompt (`conts = #[]`). -/
theorem execMoveZone_annihilator_le_simultaneous (g : Game) (ctx : InterpCtx) (n : Nat)
    (d : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d])
    (hlive : g.stillInGame d = true)
    (hpos : 0 < n)
    (hnoCant : ∀ o ∈ g.permanentsOf d,
      g.cantSacrificeObject d o (causeCtrl? :=
        match (interpCause g ctx).unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none) = false)
    (hnonEmpty : (g.permanentsOf d).isEmpty = false)
    (hnotFast :
      (n == 1 && (g.permanentsOf d).all (g.isCreature ·) &&
        (g.permanentsOf d).size == (g.sacrificeCreatureChoices d).size) = false)
    (hle : (g.permanentsOf d).size ≤ n) :
    let cause := interpCause g ctx
    let preBf := g.battlefield
    let pairs := (g.permanentsOf d).map fun o => (d, o.id)
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer,
                            count := .exact (.const (Int.ofNat n)) } } =
      (g.withBatch (some cause) fun g =>
        g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := some cause), #[]) :=
  execMoveZone_annihilatorX_le_simultaneous g ctx (.const (Int.ofNat n)) n d hlki hdef hlive
    (evalValue_annihilator_const g (interpEnv g ctx) n) hpos hnoCant hnonEmpty hnotFast hle

/-- CR 702.86a / CR 107.3 / CR 608.2d / CR 701.21a: When `amount` evaluates to `Int.ofNat n`
(`n > 0`) and defending player `d` controls strictly more than `n` sacrificeable permanents
(outside the `n = 1` all-creatures fast path), resolving `Annihilator X` opens a mandatory
exact-`n` `.chooseObjects` prompt for `d` paired with `.onObjectsChoice (.sacrificeObjects d cause)`. -/
theorem execMoveZone_annihilatorX_gt_mandatory_prompt (g : Game) (ctx : InterpCtx)
    (amount : ValueExpr) (n : Nat) (d : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d])
    (hlive : g.stillInGame d = true)
    (hval : EvalExpr.evalValue g (interpEnv g ctx) amount = Int.ofNat n)
    (hpos : 0 < n)
    (hnoCant : ∀ o ∈ g.permanentsOf d,
      g.cantSacrificeObject d o (causeCtrl? :=
        match (interpCause g ctx).unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none) = false)
    (hnotFast :
      (n == 1 && (g.permanentsOf d).all (g.isCreature ·) &&
        (g.permanentsOf d).size == (g.sacrificeCreatureChoices d).size) = false)
    (hgt : n < (g.permanentsOf d).size) :
    let cause := interpCause g ctx
    let prompt :=
      if n == 1 then "choose a permanent to sacrifice"
      else s!"choose {n} permanent(s) to sacrifice"
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer,
                            count := .exact amount } } =
      (g.beginResolutionChoice d
        (.chooseObjects {
          candidates := (g.permanentsOf d).map (·.id)
          prompt
          policy := .range n n false
          defaultPick := .first n
          action := .resumeInterp
          acceptSacrificeAlias := (n == 1)
          liveZone? := some .battlefield
          autoResolveOnSingle := true
        })
        s!"{g.playerName d} chooses permanent(s) to sacrifice",
       #[.onObjectsChoice (.sacrificeObjects d cause)]) := by
  have hraw := resolveLiveObjects_annihilator_eq_permanentsOf g ctx d hlki hdef hlive
  have hfilt : ∀ (ctrl? : Option PlayerId),
      ctrl? = (match (interpCause g ctx).unreplaced with | .oneShotEffect _ _ c? => c? | _ => none) →
      (g.permanentsOf d).filter (fun o => !g.cantSacrificeObject d o (causeCtrl? := ctrl?)) =
        g.permanentsOf d := by
    intro ctrl? hctrl
    subst hctrl
    apply Array.ext'
    rw [Array.toList_filter]
    apply List.filter_eq_self.mpr
    intro o ho
    rw [hnoCant o (Array.mem_toList_iff.mp ho)]
    rfl
  have htoNat : (EvalExpr.evalValue g (interpEnv g ctx) amount).toNat = n := by
    rw [hval]; rfl
  have hres := execMoveZone_annihilator_gt_prompt g ctx amount d
    (resolveLivingMoveChooser_defendingPlayer_some g ctx d hdef hlive)
    (by rw [htoNat]; exact hpos)
    (by dsimp only; rw [hraw, hfilt _ (by cases (interpCause g ctx).unreplaced <;> rfl), htoNat]; exact hnotFast)
    (by dsimp only; rw [hraw, hfilt _ (by cases (interpCause g ctx).unreplaced <;> rfl), htoNat]; exact hgt)
  dsimp only at hres ⊢
  rw [hraw, hfilt _ (by cases (interpCause g ctx).unreplaced <;> rfl), htoNat] at hres
  exact hres

/-- CR 702.86a / CR 608.2d / CR 701.21a: When defending player `d` controls strictly more than `n`
(`n > 0`) sacrificeable permanents (outside the `n = 1` all-creatures fast path), resolving
`Annihilator n` opens a mandatory exact-`n` `.chooseObjects` prompt for `d` (`canDecline = false`,
`liveZone? = some .battlefield`, `action = .resumeInterp`, candidates = `(g.permanentsOf d).map (·.id)`)
paired with continuation `#[.onObjectsChoice (.sacrificeObjects d cause)]`. -/
theorem execMoveZone_annihilator_gt_mandatory_prompt (g : Game) (ctx : InterpCtx) (n : Nat)
    (d : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d])
    (hlive : g.stillInGame d = true)
    (hpos : 0 < n)
    (hnoCant : ∀ o ∈ g.permanentsOf d,
      g.cantSacrificeObject d o (causeCtrl? :=
        match (interpCause g ctx).unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none) = false)
    (hnotFast :
      (n == 1 && (g.permanentsOf d).all (g.isCreature ·) &&
        (g.permanentsOf d).size == (g.sacrificeCreatureChoices d).size) = false)
    (hgt : n < (g.permanentsOf d).size) :
    let cause := interpCause g ctx
    let prompt :=
      if n == 1 then "choose a permanent to sacrifice"
      else s!"choose {n} permanent(s) to sacrifice"
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer,
                            count := .exact (.const (Int.ofNat n)) } } =
      (g.beginResolutionChoice d
        (.chooseObjects {
          candidates := (g.permanentsOf d).map (·.id)
          prompt
          policy := .range n n false
          defaultPick := .first n
          action := .resumeInterp
          acceptSacrificeAlias := (n == 1)
          liveZone? := some .battlefield
          autoResolveOnSingle := true
        })
        s!"{g.playerName d} chooses permanent(s) to sacrifice",
       #[.onObjectsChoice (.sacrificeObjects d cause)]) :=
  execMoveZone_annihilatorX_gt_mandatory_prompt g ctx (.const (Int.ofNat n)) n d hlki hdef hlive
    (evalValue_annihilator_const g (interpEnv g ctx) n) hpos hnoCant hnotFast hgt

/-- CR 702.86a / CR 608.2d / CR 701.21a: When `Annihilator 1` resolves and every sacrificeable
permanent of defending player `d` is a creature matching `sacrificeCreatureChoices d`,
`execMoveZone` opens `beginSacrificeCreature d`, which sets a mandatory `.range 1 1 false`
`.sacrificeOne ""` prompt for `d`. -/
theorem execMoveZone_annihilator_one_all_creatures_prompt (g : Game) (ctx : InterpCtx)
    (d : PlayerId)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hdef : EvalExpr.evalPlayer g (interpEnv g ctx) .defendingPlayer = #[d])
    (hlive : g.stillInGame d = true)
    (hnoCant : ∀ o ∈ g.permanentsOf d,
      g.cantSacrificeObject d o (causeCtrl? :=
        match (interpCause g ctx).unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none) = false)
    (hnonEmpty : (g.permanentsOf d).isEmpty = false)
    (hallCr : (g.permanentsOf d).all (g.isCreature ·) = true)
    (hsz : (g.permanentsOf d).size = (g.sacrificeCreatureChoices d).size) :
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer,
                            count := .exact (.const (Int.ofNat 1)) } } =
      (g.beginResolutionChoice d
        (.chooseObjects {
          candidates := (g.sacrificeCreatureChoices d).map (·.id)
          prompt := "sacrifice a creature"
          policy := .range 1 1 false
          defaultPick := .first 1
          action := .sacrificeOne ""
          acceptSacrificeAlias := true
          liveZone? := some .battlefield })
        s!"{g.playerName d} must sacrifice a creature of their choice", #[]) := by
  have hraw := resolveLiveObjects_annihilator_eq_permanentsOf g ctx d hlki hdef hlive
  have hfilt : ∀ (ctrl? : Option PlayerId),
      ctrl? = (match (interpCause g ctx).unreplaced with | .oneShotEffect _ _ c? => c? | _ => none) →
      (g.permanentsOf d).filter (fun o => !g.cantSacrificeObject d o (causeCtrl? := ctrl?)) =
        g.permanentsOf d := by
    intro ctrl? hctrl
    subst hctrl
    apply Array.ext'
    rw [Array.toList_filter]
    apply List.filter_eq_self.mpr
    intro o ho
    rw [hnoCant o (Array.mem_toList_iff.mp ho)]
    rfl
  have hval := evalValue_annihilator_const g (interpEnv g ctx) 1
  have htoNat : (EvalExpr.evalValue g (interpEnv g ctx) (.const (Int.ofNat 1))).toNat = 1 := by
    rw [hval]; rfl
  have hstep := execMoveZone_annihilator_one_all_creatures g ctx (.const (Int.ofNat 1)) d
    (resolveLivingMoveChooser_defendingPlayer_some g ctx d hdef hlive)
    (by dsimp only; rw [hraw, hfilt _ (by cases (interpCause g ctx).unreplaced <;> rfl)]; exact hnonEmpty)
    htoNat
    (by dsimp only; rw [hraw, hfilt _ (by cases (interpCause g ctx).unreplaced <;> rfl)]; exact ⟨hallCr, hsz⟩)
  rw [hstep]
  unfold beginSacrificeCreature
  have hscNonEmpty : (g.sacrificeCreatureChoices d).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro hemp
    have hsc0 := Array.isEmpty_iff_size_eq_zero.mp hemp
    have hp0 : (g.permanentsOf d).size = 0 := by omega
    have hpEmp := Array.isEmpty_iff_size_eq_zero.mpr hp0
    rw [hnonEmpty] at hpEmp
    exact Bool.noConfusion hpEmp
  simp [hlive, hscNonEmpty]

/-- CR 702.86a / CR 608.2d: Declining Annihilator's mandatory `.resumeInterp` sacrifice prompt
when `min n live.size > 0` is rejected. -/
theorem answerChooseObjects_annihilator_decline_rejected (g : Game) (d : PlayerId)
    (resolvingForObj : Option ObjectId) (cands : Array ObjectId) (prompt : String) (n : Nat)
    (spec : ObjectChoiceSpec)
    (hspec : spec = {
      candidates := cands, prompt, policy := .range n n false, defaultPick := .first n,
      action := .resumeInterp, acceptSacrificeAlias := (n == 1),
      liveZone? := some .battlefield, autoResolveOnSingle := true })
    (hmin : 0 < Nat.min n (g.liveObjectCandidates d spec).size) :
    answerChooseObjects g d resolvingForObj spec .decline =
      .error s!"Choose at least {Nat.min n (g.liveObjectCandidates d spec).size} ({spec.prompt})" :=
  answerChooseObjects_resumeInterp_mandatory_decline_error g d resolvingForObj spec n n
    (by rw [hspec]) (by rw [hspec]) hmin

/-- CR 702.86a / CR 608.2d: Declining `beginSacrificeCreature`'s mandatory `.sacrificeOne ""`
prompt when `min 1 live.size > 0` is rejected with `"Not time to decline"`. -/
theorem answerChooseObjects_annihilator_sacrificeOne_decline_rejected (g : Game) (d : PlayerId)
    (resolvingForObj : Option ObjectId) (cands : Array ObjectId)
    (spec : ObjectChoiceSpec)
    (hspec : spec = {
      candidates := cands, prompt := "sacrifice a creature", policy := .range 1 1 false,
      defaultPick := .first 1, action := .sacrificeOne "", acceptSacrificeAlias := true,
      liveZone? := some .battlefield })
    (hmin : 0 < Nat.min 1 (g.liveObjectCandidates d spec).size) :
    answerChooseObjects g d resolvingForObj spec .decline = .error "Not time to decline" :=
  answerChooseObjects_sacrificeOne_mandatory_decline_error g d resolvingForObj spec 1 1 ""
    (by rw [hspec]) (by rw [hspec]) hmin

/-- CR 702.86a / CR 608.2d / CR 701.21a: Submitting duplicate permanents for Annihilator is
rejected. -/
theorem answerChooseObjects_annihilator_dup_rejected (g : Game) (d : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec) (ids : Array ObjectId)
    (hact : spec.action = .resumeInterp)
    (hdup : ids.toList.eraseDups.length ≠ ids.size) :
    answerChooseObjects g d resolvingForObj spec (.objects ids) =
      .error "Choose each card only once" :=
  answerChooseObjects_resumeInterp_dup_error g d resolvingForObj spec ids hact hdup

/-- CR 702.86a / CR 608.2d / CR 701.21a: Submitting more than `n` permanents for `Annihilator n`
is rejected. -/
theorem answerChooseObjects_annihilator_tooMany_rejected (g : Game) (d : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec) (n : Nat) (ids : Array ObjectId)
    (hact : spec.action = .resumeInterp)
    (hpol : spec.policy = .range n n false)
    (hnodup : ids.toList.eraseDups.length = ids.size)
    (hgt : n < ids.size) :
    answerChooseObjects g d resolvingForObj spec (.objects ids) =
      .error s!"Choose at most {n} card(s)" :=
  answerChooseObjects_resumeInterp_range_tooMany_error g d resolvingForObj spec n n ids
    hact hpol hnodup hgt

/-- CR 702.86a / CR 608.2d / CR 701.21a: Submitting fewer than `min n live.size` permanents for
`Annihilator n` is rejected. -/
theorem answerChooseObjects_annihilator_tooFew_rejected (g : Game) (d : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec) (n : Nat) (ids : Array ObjectId)
    (hact : spec.action = .resumeInterp)
    (hpol : spec.policy = .range n n false)
    (hnodup : ids.toList.eraseDups.length = ids.size)
    (hle : ids.size ≤ n)
    (hlt : ids.size < Nat.min n (g.liveObjectCandidates d spec).size) :
    answerChooseObjects g d resolvingForObj spec (.objects ids) =
      .error s!"Choose at least {Nat.min n (g.liveObjectCandidates d spec).size} ({spec.prompt})" :=
  answerChooseObjects_resumeInterp_range_tooFew_error g d resolvingForObj spec n n ids
    hact hpol hnodup hle hlt

/-- CR 702.86a / CR 608.2d / CR 701.21a: Submitting `n` distinct valid battlefield candidate IDs
for Annihilator's `.resumeInterp` prompt delivers those exact IDs to the interpreter continuation
and finishes the resolution choice. -/
theorem answerChooseObjects_annihilator_pick_delivers (g : Game) (d : PlayerId)
    (resolvingForObj : Option ObjectId) (cands : Array ObjectId) (prompt : String) (n : Nat)
    (ids : Array ObjectId)
    (spec : ObjectChoiceSpec)
    (hspec : spec = {
      candidates := cands, prompt, policy := .range n n false, defaultPick := .first n,
      action := .resumeInterp, acceptSacrificeAlias := (n == 1),
      liveZone? := some .battlefield, autoResolveOnSingle := true })
    (hnodup : ids.toList.eraseDups.length = ids.size)
    (hsz : ids.size = n)
    (hcands : ids.all (cands.contains ·) = true)
    (hlive : ∀ id ∈ ids, ∃ o, g.findObject? id = some o ∧ o.isOnBattlefield = true) :
    answerChooseObjects g d resolvingForObj spec (.objects ids) =
      .ok ((g.deliverObjectsChoice ids).finishResolutionChoice) :=
  answerChooseObjects_resumeInterp_battlefield_pick_ok g d resolvingForObj spec n n ids
    (by rw [hspec]) (by rw [hspec]) (by rw [hspec]) (by rw [hspec])
    (by rw [hspec]) (by rw [hspec]) (by rw [hspec]) (by rw [hspec])
    hnodup (Nat.le_of_eq hsz) (by rw [hsz]; exact Nat.min_le_left _ _) (by rw [hspec]; exact hcands) hlive

/-- CR 702.86a / CR 608.2d / CR 701.21a: Submitting a valid battlefield creature `id` controlled by
`d` for `beginSacrificeCreature`'s `.sacrificeOne ""` prompt sacrifices `o` to its owner's graveyard
and finishes the resolution choice. -/
theorem answerChooseObjects_annihilator_sacrificeOne_pick_sacrifices (g : Game) (d : PlayerId)
    (resolvingForObj : Option ObjectId) (cands : Array ObjectId) (id : ObjectId) (o : GameObject)
    (spec : ObjectChoiceSpec)
    (hspec : spec = {
      candidates := cands, prompt := "sacrifice a creature", policy := .range 1 1 false,
      defaultPick := .first 1, action := .sacrificeOne "", acceptSacrificeAlias := true,
      liveZone? := some .battlefield })
    (hcand : cands.contains id = true)
    (hfind : g.findObject? id = some o)
    (hbf : o.isOnBattlefield = true)
    (hctrl : g.controlledBy o d = true) :
    answerChooseObjects g d resolvingForObj spec (.objects #[id]) =
      .ok ((g.sacrificeToGraveyard o s!"{g.playerName d} sacrifices {g.name o}").finishResolutionChoice) :=
  answerChooseObjects_sacrificeOne_battlefield_pick_ok g d resolvingForObj spec id o
    (by rw [hspec]) (by rw [hspec]) (by rw [hspec]) (by rw [hspec])
    (by rw [hspec]) (by rw [hspec]) (by rw [hspec]) (by rw [hspec])
    (by rw [hspec]; exact hcand) hfind hbf hctrl

/-- CR 702.86a / CR 701.21a / CR 101.2: Resuming `.onObjectsChoice (.sacrificeObjects d cause)`
with `some #[]` or `none` leaves `g` unchanged. -/
theorem stepInterpCont_annihilator_sacrificeObjects_empty (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (d : PlayerId) (cause : EventCause) :
    stepInterpCont g ctx queue pc stack (.onObjectsChoice (.sacrificeObjects d cause) (some #[])) =
      (g, { ctx, queue, pc, stack }) ∧
    stepInterpCont g ctx queue pc stack (.onObjectsChoice (.sacrificeObjects d cause) none) =
      (g, { ctx, queue, pc, stack }) := by
  constructor <;> (rw [stepInterpCont_onObjectsChoice_sacrificeObjects]; simp)

/-- CR 702.86a / CR 701.21a / CR 101.2: Resuming `.onObjectsChoice (.sacrificeObjects d cause)`
with a non-empty array `ids` of live battlefield permanents that `d` can sacrifice (under
`causeCtrl? := some ctx.controller`) sacrifices all `ids` simultaneously in a single batch via
`sacrificePermanentsLoop`. -/
theorem stepInterpCont_annihilator_sacrificeObjects_valid (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (d : PlayerId) (cause : EventCause) (ids : Array ObjectId)
    (hne : ids.isEmpty = false)
    (hvalid : ∀ id ∈ ids, ∃ o, g.findObject? id = some o ∧
      o.isOnBattlefield = true ∧
      g.cantSacrificeObject d o (causeCtrl? := some ctx.controller) = false) :
    stepInterpCont g ctx queue pc stack (.onObjectsChoice (.sacrificeObjects d cause) (some ids)) =
      (g.withBatch (some cause) fun g' =>
        g'.sacrificePermanentsLoop (ids.map fun id => (d, id))
          (preBattlefield := some g.battlefield) (cause := some cause),
       { ctx, queue, pc, stack }) := by
  rw [stepInterpCont_onObjectsChoice_sacrificeObjects]
  have hfilt : (ids.filter fun id =>
      (g.findObject? id).any fun o =>
        o.isOnBattlefield && !g.cantSacrificeObject d o (causeCtrl? := some ctx.controller)) = ids := by
    apply Array.ext'
    rw [Array.toList_filter]
    apply List.filter_eq_self.mpr
    intro id hid
    rcases hvalid id (Array.mem_toList_iff.mp hid) with ⟨o, hfind, hbf, hnc⟩
    simp [hfind, hbf, hnc]
  dsimp only [Option.getD]
  rw [hfilt, hne]
  rfl

/-- CR 101.2 / CR 701.21a: When no battlefield permanent has static abilities (and the command zone
is empty), `cantSacrificeObject` is `false` for every player, permanent, and cause controller. -/
theorem cantSacrificeObject_false_of_no_statics (g : Game) (p : PlayerId) (o : GameObject)
    (causeCtrl? : Option PlayerId)
    (hnoEff : g.activeEffects = #[])
    (hnoCmd : g.zoneObjects .command = #[])
    (hnoStat : ∀ src ∈ g.battlefield, g.staticAbilities src = #[]) :
    g.cantSacrificeObject p o (causeCtrl? := causeCtrl?) = false := by
  have hown : g.cantSacrificeOrExileFromOwnTriggers p o = false := by
    unfold cantSacrificeOrExileFromOwnTriggers
    have hbe : g.battlefieldAndEmblems = g.battlefield := by
      unfold battlefieldAndEmblems; simp [hnoCmd]
    rw [hnoEff, hbe]
    simp only [Array.any_empty, Bool.false_or]
    rw [← Array.any_toList]
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true] at h
    rcases List.any_eq_true.mp h.2 with ⟨src, hmem, hsrc⟩
    rw [hnoStat src (Array.mem_toList_iff.mp hmem)] at hsrc
    simp at hsrc
  unfold cantSacrificeObject
  rw [hown, hnoEff]
  simp only [Array.any_empty, Bool.false_or]
  rw [← Array.any_toList]
  apply Bool.eq_false_iff.mpr
  intro h
  rcases List.any_eq_true.mp h with ⟨src, hmem, hsrc⟩
  rw [hnoStat src (Array.mem_toList_iff.mp hmem)] at hsrc
  simp at hsrc

/-- CR 101.2 / CR 701.21a / CR 702.86a: A battlefield permanent carrying an opponent-only
`cantSacrifice` static rule (such as *Sigarda, Host of Herons* or *Tamiyo, Collector of Tales*)
blocks an opponent-controlled Annihilator ability (`causeCtrl? = some opp` with `opp ≠ d` and
`g.areTeammates d opp = false`). -/
theorem cantSacrificeObject_true_of_opponent_rule (g : Game) (d opp : PlayerId)
    (o src : GameObject) (pf : PlayerFilter) (pred : ObjectPred)
    (hsrcBf : src ∈ g.battlefield)
    (hstat : .ruleModifying none (.player (.cantSacrifice pf pred true)) ∈ g.staticAbilities src)
    (hne : opp ≠ d)
    (hnotTeam : g.areTeammates d opp = false)
    (hpf : g.matchStaticPlayerFilterFull src ((g.controllerOf src).getD src.owner) pf d = true)
    (hpred : g.evalStaticPredFull src ((g.controllerOf src).getD src.owner) o pred = true) :
    g.cantSacrificeObject d o (causeCtrl? := some opp) = true := by
  unfold cantSacrificeObject
  rw [Bool.or_eq_true]
  right
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨src, Array.mem_toList_iff.mpr hsrcBf, ?_⟩
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨.ruleModifying none (.player (.cantSacrifice pf pred true)),
    Array.mem_toList_iff.mpr hstat, ?_⟩
  have hbne : (opp != d) = true := by
    change (!(opp == d)) = true
    rw [beq_false_of_ne hne]
    rfl
  simp [StaticAbility.anyRule, StaticAbility.anyRuleWithScope, RuleModification.flatten,
    hbne, hnotTeam, hpf, hpred]

/-- CR 101.2 / CR 701.21a: A single opponent-only `cantSacrifice` static rule does NOT prevent a
player from sacrificing their own permanent when `causeCtrl? = some d` (self-caused sacrifice). -/
theorem cantSacrificeObject_false_of_opponent_rule_self (g : Game) (d : PlayerId)
    (o src : GameObject) (pf : PlayerFilter) (pred : ObjectPred)
    (hnoEff : g.activeEffects = #[])
    (hnoCmd : g.zoneObjects .command = #[])
    (hbf : g.battlefield = #[src])
    (hstat : g.staticAbilities src = #[.ruleModifying none (.player (.cantSacrifice pf pred true))]) :
    g.cantSacrificeObject d o (causeCtrl? := some d) = false := by
  have hown : g.cantSacrificeOrExileFromOwnTriggers d o = false := by
    unfold cantSacrificeOrExileFromOwnTriggers
    have hbe : g.battlefieldAndEmblems = #[src] := by
      unfold battlefieldAndEmblems; simp [hnoCmd, hbf]
    rw [hnoEff, hbe]
    simp [hstat, StaticAbility.anyRule, StaticAbility.anyRuleWithScope, RuleModification.flatten]
  unfold cantSacrificeObject
  rw [hown, hnoEff, hbf]
  simp [hstat, StaticAbility.anyRule, StaticAbility.anyRuleWithScope, RuleModification.flatten]

/-- CR 701.21a / CR 702.86a: `sacrificePermanentsLoop` on an empty pair array `#[]` (with
`!g.sbaPaused` and `createBeastFor = none`) is the exact identity `g`. -/
theorem sacrificePermanentsLoop_empty (g : Game) (preBf : Option (Array GameObject))
    (cause : Option EventCause) (passiveLog : Bool)
    (hnp : g.sbaPaused = false) :
    g.sacrificePermanentsLoop #[] preBf cause none passiveLog = g := by
  unfold sacrificePermanentsLoop
  simp [hnp]

/-- CR 701.21a / CR 616.1: When `g.sbaPaused = true`, `sacrificePermanentsLoop` preserves the
remaining sacrifices by chaining a `.sacrificePermanentsLoop` work step on the trampoline. -/
theorem sacrificePermanentsLoop_sbaPaused (g : Game) (remaining : Array (PlayerId × ObjectId))
    (preBf : Option (Array GameObject)) (cause : Option EventCause)
    (createBeastFor : Option PlayerId) (passiveLog : Bool)
    (hp : g.sbaPaused = true) :
    g.sacrificePermanentsLoop remaining preBf cause createBeastFor passiveLog =
      g.chainWork (.sacrificePermanentsLoop remaining preBf cause createBeastFor passiveLog) := by
  unfold sacrificePermanentsLoop
  simp [hp]

/-- CR 101.2 / CR 701.21a: When `g.cantSacrificeObject actor o (causeCtrl? := causeCtrl?) = true`,
`sacrificeToGraveyard` logs `"can't sacrifice"` without moving `o` or recording any zone-change
event. -/
theorem sacrificeToGraveyard_cantSacrifice_logs_only (g : Game) (o : GameObject) (reason : String)
    (cause : Option EventCause) (preBf : Option (Array GameObject))
    (hcant : g.cantSacrificeObject ((g.controllerOf o).getD o.owner) o
      (causeCtrl? := match cause.map EventCause.unreplaced with
        | some (.oneShotEffect _ _ ctrl?) => ctrl?
        | _ => none) = true) :
    g.sacrificeToGraveyard o reason cause preBf =
      g.logMsg s!"{g.playerName ((g.controllerOf o).getD o.owner)} can't sacrifice {g.name o}" := by
  unfold sacrificeToGraveyard
  dsimp only
  have hcond : ∀ (ctrl? : Option PlayerId),
      ctrl? = (match cause.map EventCause.unreplaced with
        | some (.oneShotEffect _ _ c?) => c? | _ => none) →
      g.cantSacrificeObject ((g.controllerOf o).getD o.owner) o (causeCtrl? := ctrl?) = true := by
    intro ctrl? hctrl
    subst hctrl
    exact hcant
  rw [hcond _ (by cases cause.map EventCause.unreplaced with | none => rfl | some c => cases c <;> rfl)]
  rfl

/-- CR 400.3 / CR 701.21a / CR 702.12b / CR 702.86a: When `o` is permitted to be sacrificed
(`cantSacrificeObject = false`), `sacrificeToGraveyard` unconditionally delegates to
`moveToOwnerGraveyard` with `verb := some .sacrifice` and `actor := some actor`—moving `o` to
`o.owner`'s graveyard (even when `actor ≠ o.owner`) and bypassing Indestructible (which only
prevents destruction per CR 702.12b, never sacrifice per CR 701.21a). -/
theorem sacrificeToGraveyard_routes_to_owner_graveyard (g : Game) (o : GameObject) (reason : String)
    (cause : Option EventCause) (preBf : Option (Array GameObject))
    (hcan : g.cantSacrificeObject ((g.controllerOf o).getD o.owner) o
      (causeCtrl? := match cause.map EventCause.unreplaced with
        | some (.oneShotEffect _ _ ctrl?) => ctrl?
        | _ => none) = false) :
    let actor := (g.controllerOf o).getD o.owner
    g.sacrificeToGraveyard o reason cause preBf =
      g.moveToOwnerGraveyard o reason (verb := some .sacrifice) (actor := some actor)
        (preBattlefield := preBf) (cause := cause) := by
  unfold sacrificeToGraveyard
  dsimp only
  have hcond : ∀ (ctrl? : Option PlayerId),
      ctrl? = (match cause.map EventCause.unreplaced with
        | some (.oneShotEffect _ _ c?) => c? | _ => none) →
      g.cantSacrificeObject ((g.controllerOf o).getD o.owner) o (causeCtrl? := ctrl?) = false := by
    intro ctrl? hctrl
    subst hctrl
    exact hcan
  rw [hcond _ (by cases cause.map EventCause.unreplaced with | none => rfl | some c => cases c <;> rfl)]
  rfl

end Game
end Mtg.Engine
