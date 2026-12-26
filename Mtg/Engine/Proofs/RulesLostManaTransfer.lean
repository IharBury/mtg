import Mtg.Engine.Deck
import Mtg.Engine.Game.Interpreter.Player
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.ManaPool
import Mtg.Engine.Proofs.ReducersReplay

/-!
# CR 106.13 Lost-Mana Transfer Proofs (`Mtg.Engine.Proofs.RulesLostManaTransfer`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 106.13**
(*"One card (Drain Power) causes one player to lose unspent mana and another to
add 'the mana lost this way.' (Note that these may be the same player.) This
empties the former player's mana pool and causes the mana emptied this way to be
put into the latter player's mana pool. Which permanents, spells, and/or
abilities produced that mana are unchanged, as are any restrictions or
additional effects associated with any of that mana."*), together with its
interactions with **CR 106.4** (mana pool emptying and step-end retention),
**CR 106.6** (spending restrictions and spell riders), **CR 107.4h** (snow mana
provenance), **CR 603.2** (`PlayerActionTrigger.manaAdded` triggers),
**CR 605.1a–b** (mana ability classification), **CR 612.2 / 613.1c** (Layer-3
text-change functoriality), **CR 702.189a** (combat-retained firebending mana),
**CR 800.4a** (departed players), **CR 810.5** (Two-Headed Giant per-player
mana-pool isolation), **CR 903.4** (Commander color identity), and
`Game.replayEvents` determinism:

1. **AST, Layer-3 Text Changes, CR 605.1a–b & CR 903.4 Contracts**:
   - `Instruction.couldAddMana_emptyManaPool_none_false`,
     `Instruction.couldAddMana_emptyManaPool_transfer_true`,
     `Instruction.movesToOrFromLibrary_emptyManaPool_false`,
     `Instruction.doesNothing_emptyManaPool_false`,
     `ActivatedAbility.isManaAbility_emptyManaPool_transfer_targeted_false`,
     `ActivatedAbility.isManaAbility_emptyManaPool_transfer_untargeted_true`,
     `PlayerOp.emptyManaPool_applyTextChanges`,
     `PlayerOp.emptyManaPool_applyTextChanges_empty`,
     `AstTransform.mapPlayerOp_emptyManaPool`,
     `Deck.instructionManaColors_emptyManaPool_empty`.
2. **Pure `ManaUnit` Reflexivity & `ManaPool` Emptying / Verbatim Transfer Laws**:
   - `ManaUnit.beq_self`,
     `ManaPool.addUnits_units_eq`,
     `ManaPool.addUnits_empty_left`,
     `ManaPool.mem_addUnits_units_iff`,
     `ManaPool.get_addUnits_eq_add_pool`,
     `ManaPool.removeUnit_cons_head`,
     `ManaPool.removeUnits_self`,
     `ManaPool.removeUnits_self_isEmpty`,
     `ManaPool.removeUnits_self_total`,
     `ManaPool.spendOneUnit?_restriction_preserved`.
3. **Event Reducers (`applyPlayerManaEvent` & `applyChange`) — Distinct, Same-Player & Seat Isolation**:
   - `Game.applyPlayerManaEvent_manaEmptied_self_empties`,
     `Game.applyPlayerManaEvent_manaEmptied_other_player_unchanged`,
     `Game.applyPlayerManaEvent_manaAdded_appends_verbatim`,
     `Game.applyPlayerManaEvent_manaAdded_other_player_unchanged`,
     `Game.applyPlayerManaEvent_transfer_distinct_players`,
     `Game.applyPlayerManaEvent_transfer_same_player`,
     `Game.applyPlayerManaEvent_transfer_third_player_unchanged`,
     `Game.applyChange_manaEmptied_self_empties`,
     `Game.applyChange_manaAdded_appends_verbatim`,
     `Game.applyPlayerManaEvent_stepEnd_retains_transferred_keepUntilEndOfTurn`,
     `Game.applyPlayerManaEvent_stepEnd_retains_transferred_keepUntilEndOfCombat`.
4. **Runtime Helpers (`emptyPlayerManaPools`, `addTransferredMana`, `loseAndTransferUnspentMana`)**:
   - `Game.emptyPlayerManaPools_empty`,
     `Game.emptyPlayerManaPools_departed_noop`,
     `Game.emptyPlayerManaPools_empty_pool_noop`,
     `Game.emptyPlayerManaPools_singleton_nonempty`,
     `Game.addTransferredMana_empty_units`,
     `Game.addTransferredMana_empty_players`,
     `Game.addTransferredMana_departed_noop`,
     `Game.addTransferredMana_singleton_living`,
     `Game.loseAndTransferUnspentMana_no_mana_eq_self`,
     `Game.loseAndTransferUnspentMana_open_batch_two_players`,
     `Game.loseAndTransferUnspentMana_open_batch_same_player`,
     `Game.loseAndTransferUnspentMana_open_batch_departed_recipient`,
     `Game.loseAndTransferUnspentMana_open_batch_overlap_two_players`.
5. **Interpreter, Trigger Matching & Cross-Turn Producer-Ability Guard**:
   - `Game.execPlayer_emptyManaPool_transfer_no_mana`,
     `Game.matchStepAndMiscPattern_manaAdded_transfer_hit`,
     `Game.matchStepAndMiscPattern_manaAdded_empty_none`,
     `EvalExpr.thisAbilityAddedManaThisTurn_transfer_other_source_false`.
6. **Concrete End-to-End Non-Vacuity Witnesses**:
   - `Game.concrete_cr106_13_two_player_rich_transfer_witness`,
     `Game.concrete_cr106_13_same_player_transfer_witness`,
     `Game.concrete_cr106_13_overlap_apnap_no_double_count_witness`,
     `Game.concrete_cr106_13_replay_determinism_witness`.
-/

namespace Mtg.Engine

/-! ### 1. AST, Layer-3 Text Changes, CR 605.1a–b & CR 903.4 Contracts -/

private theorem shortCircuitExprFold_preserves_eq :
    ({ shortCircuit := id } : ExprFold Bool).Preserves Eq :=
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

/-- Bare `PlayerOp.emptyManaPool who none` (CR 106.4) cannot add mana (CR 605.1a). -/
theorem Instruction.couldAddMana_emptyManaPool_none_false (who : PlayerExpr) :
    Instruction.couldAddMana (.player (.emptyManaPool who none)) = false := by
  have hw : ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false who = false :=
    (ExprFold.foldPlayerExpr_rel shortCircuitExprFold_preserves_eq false who).symm
  unfold Instruction.couldAddMana
  simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
    Instruction.couldAddManaFold, AstFold.foldPlayerOp, AstFold.foldOption,
    ExprFold.foldOption, Bool.false_or]
  change (if false then false else ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false who) = false
  simp [hw]

/-- CR 106.13 / CR 605.1a–b: `PlayerOp.emptyManaPool who (some dst)` can add mana
to a player's mana pool when it resolves. -/
theorem Instruction.couldAddMana_emptyManaPool_transfer_true (who dst : PlayerExpr) :
    Instruction.couldAddMana (.player (.emptyManaPool who (some dst))) = true := by
  unfold Instruction.couldAddMana
  simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
    Instruction.couldAddManaFold, Bool.false_or]
  change (if true then true else _) = true
  rfl

/-- CR 106.13 / CR 605.1a: Emptying or transferring unspent mana never moves a
card to or from a library. -/
theorem Instruction.movesToOrFromLibrary_emptyManaPool_false
    (who : PlayerExpr) (to? : Option PlayerExpr) :
    Instruction.movesToOrFromLibrary (.player (.emptyManaPool who to?)) = false := by
  have hw : ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false who = false :=
    (ExprFold.foldPlayerExpr_rel shortCircuitExprFold_preserves_eq false who).symm
  unfold Instruction.movesToOrFromLibrary
  simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
    Instruction.movesToOrFromLibraryFold, AstFold.foldPlayerOp, AstFold.foldOption,
    ExprFold.foldOption, Bool.false_or]
  cases to? with
  | none =>
    change (if false then false else ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false who) = false
    simp [hw]
  | some dst =>
    have hd : ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false dst = false :=
      (ExprFold.foldPlayerExpr_rel shortCircuitExprFold_preserves_eq false dst).symm
    change (if false then false else
      if id (({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false who) = true then
        ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false who
      else
        ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr
          (({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false who) dst) = false
    simp [hw, hd]

/-- Emptying or transferring unspent mana is never a structural no-op. -/
theorem Instruction.doesNothing_emptyManaPool_false
    (who : PlayerExpr) (to? : Option PlayerExpr) :
    Instruction.doesNothing (.player (.emptyManaPool who to?)) = false := by
  simp [Instruction.doesNothing]

/-- CR 605.1a: A targeted activated ability whose body transfers lost mana is
NOT a mana ability because it requires a target. -/
theorem ActivatedAbility.isManaAbility_emptyManaPool_transfer_targeted_false
    (cost : CostSpec) (targets : TargetSpec) (htgt : targets.isEmpty = false)
    (who dst : PlayerExpr) :
    ActivatedAbility.isManaAbility
      { cost := cost
        effect := { targets := targets, body := .player (.emptyManaPool who (some dst)) } } = false := by
  simp [ActivatedAbility.isManaAbility, ActivatedAbility.allModes,
    ActivatedAbility.modalSpec?, Effect.modalSpec?, Instruction.modalSpec?,
    Effect.targetSpec, htgt]

/-- CR 605.1a / CR 106.13: An untargeted, non-loyalty activated ability with no
library-moving cost whose body transfers lost mana satisfies all four CR 605.1a
criteria and is classified as a mana ability. -/
theorem ActivatedAbility.isManaAbility_emptyManaPool_transfer_untargeted_true
    (cost : CostSpec) (hnonLoy : cost.isLoyalty = false)
    (hnoLib : cost.movesToOrFromLibrary = false)
    (who dst : PlayerExpr) :
    ActivatedAbility.isManaAbility
      { cost := cost
        effect := { targets := .none, body := .player (.emptyManaPool who (some dst)) } } = true := by
  simp [ActivatedAbility.isManaAbility, ActivatedAbility.isLoyaltyAbility,
    ActivatedAbility.allModes, ActivatedAbility.modalSpec?, Effect.modalSpec?,
    Instruction.modalSpec?, ActivatedAbility.couldAddMana,
    Effect.couldAddMana, Effect.movesToOrFromLibrary, Effect.targetSpec,
    TargetSpec.isEmpty, hnonLoy, hnoLib,
    Instruction.couldAddMana_emptyManaPool_transfer_true,
    Instruction.movesToOrFromLibrary_emptyManaPool_false]
  decide

/-- CR 612.2 / CR 613.1c: Layer-3 text changes distribute functorially over both
player expressions of `PlayerOp.emptyManaPool`. -/
theorem PlayerOp.emptyManaPool_applyTextChanges (tcs : Array TextChange)
    (who : PlayerExpr) (to? : Option PlayerExpr) :
    HasTextChange.applyTextChanges tcs (PlayerOp.emptyManaPool who to?) =
      PlayerOp.emptyManaPool (HasTextChange.applyTextChanges tcs who)
        (to?.map (HasTextChange.applyTextChanges tcs)) := by
  change (if tcs.isEmpty then PlayerOp.emptyManaPool who to?
    else PlayerOp.emptyManaPool (HasTextChange.applyTextChanges tcs who)
      (to?.map (HasTextChange.applyTextChanges tcs))) = _
  split
  · next h =>
    cases to? <;> simp [HasTextChange.applyTextChanges, h]
  · rfl

/-- Empty Layer-3 text-change list acts as the identity on `PlayerOp.emptyManaPool`. -/
theorem PlayerOp.emptyManaPool_applyTextChanges_empty
    (who : PlayerExpr) (to? : Option PlayerExpr) :
    HasTextChange.applyTextChanges #[] (PlayerOp.emptyManaPool who to?) =
      PlayerOp.emptyManaPool who to? := rfl

/-- `AstTransform.mapPlayerOp` distributes functorially over `PlayerOp.emptyManaPool`. -/
theorem AstTransform.mapPlayerOp_emptyManaPool (tr : AstTransform)
    (who : PlayerExpr) (to? : Option PlayerExpr) :
    tr.mapPlayerOp (.emptyManaPool who to?) =
      .emptyManaPool (tr.expr.mapPlayerExpr who) (to?.map tr.expr.mapPlayerExpr) := rfl

/-- CR 903.4: A lost-mana-transfer instruction carries no printed mana symbols and
contributes zero colors to Commander color identity (`instructionManaColors`). -/
theorem Deck.instructionManaColors_emptyManaPool_empty
    (who : PlayerExpr) (to? : Option PlayerExpr) :
    instructionManaColors.foldInstruction ColorSet.empty (.player (.emptyManaPool who to?)) =
      ColorSet.empty := by
  have hw : ({} : ExprFold ColorSet).foldPlayerExpr ColorSet.empty who = ColorSet.empty :=
    (ExprFold.foldPlayerExpr_rel ExprFold.default_preserves_eq ColorSet.empty who).symm
  simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
    instructionManaColors, AstFold.foldPlayerOp, AstFold.foldOption, ExprFold.foldOption]
  cases to? with
  | none =>
    change (if false then ColorSet.empty else
      ({} : ExprFold ColorSet).foldPlayerExpr ColorSet.empty who) = ColorSet.empty
    simp [hw]
  | some dst =>
    have hd : ({} : ExprFold ColorSet).foldPlayerExpr ColorSet.empty dst = ColorSet.empty :=
      (ExprFold.foldPlayerExpr_rel ExprFold.default_preserves_eq ColorSet.empty dst).symm
    change (if false then ColorSet.empty else
      if false then ({} : ExprFold ColorSet).foldPlayerExpr ColorSet.empty who
      else ({} : ExprFold ColorSet).foldPlayerExpr
        (({} : ExprFold ColorSet).foldPlayerExpr ColorSet.empty who) dst) = ColorSet.empty
    simp [hw, hd]

/-! ### 2. Pure `ManaUnit` Reflexivity & `ManaPool` Emptying / Verbatim Transfer Laws -/

private theorem cardType_beq_self (t : CardType) : (t == t) = true := by
  cases t <;> rfl

private theorem supertype_beq_self (s : Supertype) : (s == s) = true := by
  cases s <;> rfl

private theorem color_beq_self (c : Color) : (c == c) = true := by
  cases c <;> rfl

private theorem cardSubtype_beq_self (s : CardSubtype) : (s == s) = true := by
  cases s with | mk id => exact beq_self_eq_true id

private theorem zoneKind_beq_self (z : ZoneKind) : (z == z) = true := by
  cases z <;> rfl

private theorem manaType_beq_self (m : ManaType) : (m == m) = true := by
  cases m with
  | colored c => exact color_beq_self c
  | colorless => rfl

private theorem option_objectId_beq_self (o? : Option ObjectId) : (o? == o?) = true := by
  cases o? with
  | none => rfl
  | some o => cases o with | mk raw => exact beq_self_eq_true raw

private theorem array_beq_self_of {α : Type} [BEq α] (xs : Array α)
    (h : ∀ x ∈ xs, (x == x) = true) : (xs == xs) = true := by
  show Array.isEqv xs xs (· == ·) = true
  rw [Array.isEqv_eq_decide]
  simp only [↓reduceDIte, decide_eq_true_eq]
  intro i hi
  exact h xs[i] (Array.getElem_mem hi)

private theorem manaObjectPred_beq_self (p : ManaObjectPred) : (p == p) = true := by
  induction p with
  | any | hasChosenSubtype | isCommander | isColorless | isMulticolored
  | isMonocoloredOfChosenColor | isOutlaw | notOwnedByCaster | hasXInManaCost
  | hasFreerunning | hasDevoid | faceDown => rfl
  | hasType t => exact cardType_beq_self t
  | hasSupertype s => exact supertype_beq_self s
  | hasSubtype s => exact cardSubtype_beq_self s
  | isMonocoloredOfColor c => exact color_beq_self c
  | manaValueAtLeast n => exact beq_self_eq_true n
  | manaValueAtMost n => exact beq_self_eq_true n
  | not a iha => exact iha
  | and a b iha ihb =>
    change ((a == a) && (b == b)) = true
    rw [iha, ihb]; rfl
  | or a b iha ihb =>
    change ((a == a) && (b == b)) = true
    rw [iha, ihb]; rfl

private theorem spellRiderSpec_beq_self (r : SpellRiderSpec) : (r == r) = true := by
  cases r with
  | cantBeCountered | gainsHaste | commanderCastCountPlusOneCounters
  | onCommanderCastScryCount | copySpellOrAbility => rfl
  | cantBeCounteredIf p | gainsHasteIf p | onCastMayExileLinkedToSource p =>
    exact manaObjectPred_beq_self p
  | entersWithPlusOneCounters n => exact beq_self_eq_true n
  | entersWithPlusOneCountersIf p n =>
    change ((p == p) && (n == n)) = true
    rw [manaObjectPred_beq_self p, beq_self_eq_true n]; rfl

private theorem manaAbilityPred_beq_self (p : ManaAbilityPred) : (p == p) = true := by
  induction p with
  | equip | powerUp | unlockDoor => rfl
  | turnFaceUp b => exact beq_self_eq_true b
  | sourceMatches mp bf =>
    change ((mp == mp) && (bf == bf)) = true
    rw [manaObjectPred_beq_self mp, beq_self_eq_true bf]; rfl
  | or a b iha ihb =>
    change ((a == a) && (b == b)) = true
    rw [iha, ihb]; rfl

private theorem manaSpendRestriction_beq_self (r : ManaSpendRestriction) : (r == r) = true := by
  cases r with
  | onlyForSpells p rs =>
    change ((p == p) && (rs == rs)) = true
    rw [manaObjectPred_beq_self p, array_beq_self_of rs (fun x _ => spellRiderSpec_beq_self x)]
    rfl
  | onlyForAbilities ab => exact manaAbilityPred_beq_self ab
  | onlyForSpellsOrAbilities sp ab rs =>
    change ((sp == sp) && ((ab == ab) && (rs == rs))) = true
    rw [manaObjectPred_beq_self sp, manaAbilityPred_beq_self ab,
      array_beq_self_of rs (fun x _ => spellRiderSpec_beq_self x)]
    rfl
  | cantSpendOnSpells p => exact manaObjectPred_beq_self p
  | notFromZone z => exact zoneKind_beq_self z
  | onlyForSpellsFromZone z p =>
    change ((z == z) && (p == p)) = true
    rw [zoneKind_beq_self z, manaObjectPred_beq_self p]; rfl
  | onlyForSpellsNotFromZone z p =>
    change ((z == z) && (p == p)) = true
    rw [zoneKind_beq_self z, manaObjectPred_beq_self p]; rfl
  | onlyForCostsWithX | cantPayGeneric => rfl

/-- Structural `BEq` on `ManaUnit` is unconditionally reflexive across every
field (`mana`, `source`, `restriction`, `fromTreasure`, `fromArtifact`,
`fromSnow`, `fromLegendary`, `sourceSubtypes`, `fromLifeLossAbility`, `riders`,
`keepUntilEndOfTurn`, `keepUntilEndOfCombat`). -/
theorem ManaUnit.beq_self (u : ManaUnit) : (u == u) = true := by
  cases u with
  | mk m src restr ft fa fc fs fl subs fll rs keot keoc =>
    have hm : (m == m) = true := manaType_beq_self m
    have hsrc : (src == src) = true := option_objectId_beq_self src
    have hrestr : (restr == restr) = true := by
      cases restr with
      | none => rfl
      | some r => exact manaSpendRestriction_beq_self r
    have hsubs : (subs == subs) = true :=
      array_beq_self_of subs (fun s _ => cardSubtype_beq_self s)
    have hrs : (rs == rs) = true :=
      array_beq_self_of rs (fun r _ => spellRiderSpec_beq_self r)
    change ((m == m) && ((src == src) && ((restr == restr) && ((ft == ft) &&
      ((fa == fa) && ((fc == fc) && ((fs == fs) && ((fl == fl) && ((subs == subs) && ((fll == fll) &&
      ((rs == rs) && ((keot == keot) && (keoc == keoc))))))))))))) = true
    rw [hm, hsrc, hrestr, hsubs, hrs, beq_self_eq_true ft, beq_self_eq_true fa,
      beq_self_eq_true fc, beq_self_eq_true fs, beq_self_eq_true fl, beq_self_eq_true fll,
      beq_self_eq_true keot, beq_self_eq_true keoc]
    rfl

/-- `ManaPool.addUnits` appends `units` verbatim to `p.units` in exact order,
preserving every field of every `ManaUnit` (CR 106.13). -/
theorem ManaPool.addUnits_units_eq (p : ManaPool) (units : Array ManaUnit) :
    (p.addUnits units).units = p.units ++ units := by
  unfold ManaPool.addUnits
  rw [← Array.foldl_toList]
  have h : ∀ (xs : List ManaUnit) (acc : ManaPool),
      (xs.foldl ManaPool.addUnit acc).units = acc.units ++ xs.toArray := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons u rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, ManaPool.addUnit]
      apply Array.ext'
      simp
  simpa using h units.toList p

/-- Adding `units` into an empty `ManaPool` yields `{ units := units }` verbatim. -/
theorem ManaPool.addUnits_empty_left (units : Array ManaUnit) :
    ManaPool.empty.addUnits units = { units := units } := by
  cases h : ManaPool.empty.addUnits units with
  | mk us =>
    have hu := ManaPool.addUnits_units_eq ManaPool.empty units
    rw [h] at hu
    simp [ManaPool.empty] at hu
    simp [hu]

/-- Membership characterization for `ManaPool.addUnits`: every transferred
`ManaUnit` appears in the recipient's pool with every field unchanged. -/
theorem ManaPool.mem_addUnits_units_iff (p : ManaPool) (units : Array ManaUnit) (u : ManaUnit) :
    u ∈ (p.addUnits units).units ↔ u ∈ p.units ∨ u ∈ units := by
  rw [ManaPool.addUnits_units_eq, Array.mem_append]

private theorem list_countWhere_append (pred : ManaUnit → Bool) (xs ys : List ManaUnit) :
    (xs ++ ys).foldl (fun acc u => if pred u then acc + 1 else acc) 0 =
      xs.foldl (fun acc u => if pred u then acc + 1 else acc) 0 +
      ys.foldl (fun acc u => if pred u then acc + 1 else acc) 0 := by
  have hgen : ∀ (zs : List ManaUnit) (init : Nat),
      zs.foldl (fun acc u => if pred u then acc + 1 else acc) init =
        init + zs.foldl (fun acc u => if pred u then acc + 1 else acc) 0 := by
    intro zs
    induction zs with
    | nil => intro init; simp
    | cons z rest ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, ih (if pred z then 0 + 1 else 0)]
      cases pred z <;> simp <;> omega
  rw [List.foldl_append, hgen]

/-- Per-type mana conservation across `ManaPool.addUnits` (CR 106.1b / 106.13). -/
theorem ManaPool.get_addUnits_eq_add_pool (p : ManaPool) (units : Array ManaUnit) (t : ManaType) :
    (p.addUnits units).get t = p.get t + ({ units := units } : ManaPool).get t := by
  change (p.addUnits units).units.foldl (fun acc u => if (u.mana == t) then acc + 1 else acc) 0 =
    p.units.foldl (fun acc u => if (u.mana == t) then acc + 1 else acc) 0 +
    units.foldl (fun acc u => if (u.mana == t) then acc + 1 else acc) 0
  rw [ManaPool.addUnits_units_eq, ← Array.foldl_toList, ← Array.foldl_toList,
    ← Array.foldl_toList, Array.toList_append]
  exact list_countWhere_append (·.mana == t) p.units.toList units.toList

/-- Removing the head unit `u` from `{ units := (u :: rest).toArray }` cancels
index 0 cleanly and yields `{ units := rest.toArray }`. -/
theorem ManaPool.removeUnit_cons_head (u : ManaUnit) (rest : List ManaUnit) :
    ManaPool.removeUnit { units := (u :: rest).toArray } u = { units := rest.toArray } := by
  have hfind : ((u :: rest).toArray.findIdx? (· == u)) = some 0 := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨by simp, ?_, ?_⟩
    · simpa using ManaUnit.beq_self u
    · intro j hj; omega
  have herase : ManaPool.eraseFirst? (u :: rest).toArray (· == u) = some (rest.toArray, u) := by
    unfold ManaPool.eraseFirst?
    split
    · next i hi =>
      rw [hfind] at hi
      cases hi
      simp
    · next hnone =>
      rw [hfind] at hnone
      cases hnone
  simp [ManaPool.removeUnit, herase]

/-- Unconditional CR 106.13 emptying law: removing `p.toUnits` (`p.units`) from
`p` ALWAYS empties `p` completely (`ManaPool.empty`), regardless of producer
provenance, spending restrictions, spell riders, or step-retention flags. -/
theorem ManaPool.removeUnits_self (p : ManaPool) :
    p.removeUnits p.toUnits = ManaPool.empty := by
  cases p with
  | mk us =>
    cases us with
    | mk l =>
      change (l.toArray.foldl ManaPool.removeUnit { units := l.toArray }) = ManaPool.empty
      rw [← Array.foldl_toList]
      change (l.foldl ManaPool.removeUnit { units := l.toArray }) = ManaPool.empty
      induction l with
      | nil => rfl
      | cons u rest ih =>
        simp only [List.foldl_cons, ManaPool.removeUnit_cons_head]
        exact ih

theorem ManaPool.removeUnits_self_isEmpty (p : ManaPool) :
    (p.removeUnits p.toUnits).isEmpty = true := by
  rw [ManaPool.removeUnits_self]; rfl

theorem ManaPool.removeUnits_self_total (p : ManaPool) :
    (p.removeUnits p.toUnits).total = 0 := by
  rw [ManaPool.removeUnits_self]; rfl

/-- CR 106.13 / CR 106.6: Spending a transferred `ManaUnit` carrying restriction
`some r` from the recipient's pool succeeds only when `r.allows spend = true`. -/
theorem ManaPool.spendOneUnit?_restriction_preserved (p : ManaPool) (t : ManaType)
    (spend : ManaSpend) (p' : ManaPool) (u : ManaUnit)
    (h : p.spendOneUnit? t spend = some (p', u)) :
    u.mana = t ∧ spend.allowsManaType u.mana = true ∧
      ∀ r, u.restriction = some r → r.allows spend = true := by
  have hsound := ManaPool.spendOneUnit?_sound p t spend p' u h
  have htier := (ManaUnit.spendPriorityTier_isSome_iff u spend).mp hsound.2.1
  exact ⟨hsound.1, htier.1, htier.2⟩

/-! ### 3. Event Reducers (`applyPlayerManaEvent` & `applyChange`) -/

private theorem applyPlayerManaEvent_players_size (g : Game) (e : PlayerEvent) :
    (g.applyPlayerManaEvent e).players.size = g.players.size := by
  unfold Game.applyPlayerManaEvent
  cases e with
  | manaAdded q units =>
    by_cases hq : q.idx < g.players.size <;> simp [hq]
  | manaSpent q units fo =>
    by_cases hq : q.idx < g.players.size <;> simp [hq]
  | manaEmptied q units kc kc? =>
    by_cases hq : q.idx < g.players.size <;> simp [hq]
  | _ => rfl

/-- CR 106.13 / CR 106.4: Applying `PlayerEvent.manaEmptied p pool.toUnits false none`
when `p`'s pool is non-empty ALWAYS empties `p`'s mana pool to `ManaPool.empty`,
even if `p` holds `keepUntilEndOfTurn` / `keepUntilEndOfCombat` mana or has an
active `PlayerRule.dontLoseUnspentMana` effect (explicit pool loss overrides
step-end retention). -/
theorem Game.applyPlayerManaEvent_manaEmptied_self_empties (g : Game) (p : PlayerId)
    (hp : p.idx < g.players.size)
    (hne : (g.players[p.idx]'hp).manaPool.isEmpty = false) :
    let units := (g.players[p.idx]'hp).manaPool.toUnits
    let g' := g.applyPlayerManaEvent (.manaEmptied p units false none)
    (g'.players[p.idx]'(by rw [applyPlayerManaEvent_players_size]; exact hp)).manaPool =
      ManaPool.empty := by
  intro units g'
  have hunitsNe : units.isEmpty = false := hne
  have heq : (g'.players[p.idx]'(by rw [applyPlayerManaEvent_players_size]; exact hp)).manaPool =
      (g.players[p.idx]'hp).manaPool.removeUnits units := by
    simp [g', Game.applyPlayerManaEvent, hp, hunitsNe]
  rw [heq]
  exact ManaPool.removeUnits_self (g.players[p.idx]'hp).manaPool

/-- CR 106.13 / CR 810.5: Emptying player `p`'s mana pool leaves every other
player `q` (`q.idx ≠ p.idx`, including Two-Headed Giant teammates) completely
unchanged. -/
theorem Game.applyPlayerManaEvent_manaEmptied_other_player_unchanged (g : Game)
    (p q : PlayerId) (units : Array ManaUnit) (keptColorless : Bool) (keptColor? : Option Color)
    (hq : q.idx < g.players.size) (hne : q.idx ≠ p.idx) :
    let g' := g.applyPlayerManaEvent (.manaEmptied p units keptColorless keptColor?)
    g'.players[q.idx]'(by rw [applyPlayerManaEvent_players_size]; exact hq) =
      g.players[q.idx]'hq := by
  intro g'
  by_cases hp : p.idx < g.players.size
  · simp only [g', Game.applyPlayerManaEvent, hp, ↓reduceDIte]
    exact Array.getElem_set_ne hp hq (Ne.symm hne)
  · simp [g', Game.applyPlayerManaEvent, hp]

/-- CR 106.13: Applying `PlayerEvent.manaAdded q units` appends `units` verbatim
to `q`'s mana pool without modifying any producing source, restriction, rider,
or step-retention flag. -/
theorem Game.applyPlayerManaEvent_manaAdded_appends_verbatim (g : Game) (q : PlayerId)
    (units : Array ManaUnit) (hq : q.idx < g.players.size) :
    let g' := g.applyPlayerManaEvent (.manaAdded q units)
    (g'.players[q.idx]'(by rw [applyPlayerManaEvent_players_size]; exact hq)).manaPool.units =
      (g.players[q.idx]'hq).manaPool.units ++ units := by
  intro g'
  simp only [g', Game.applyPlayerManaEvent, hq, ↓reduceDIte, Array.getElem_set_self]
  exact ManaPool.addUnits_units_eq (g.players[q.idx]'hq).manaPool units

/-- CR 106.13 / CR 810.5: Adding transferred mana to `q` leaves every other
player `r` (`r.idx ≠ q.idx`, including Two-Headed Giant teammates) completely
unchanged. -/
theorem Game.applyPlayerManaEvent_manaAdded_other_player_unchanged (g : Game)
    (q r : PlayerId) (units : Array ManaUnit)
    (hr : r.idx < g.players.size) (hne : r.idx ≠ q.idx) :
    let g' := g.applyPlayerManaEvent (.manaAdded q units)
    g'.players[r.idx]'(by rw [applyPlayerManaEvent_players_size]; exact hr) =
      g.players[r.idx]'hr := by
  intro g'
  by_cases hq : q.idx < g.players.size
  · simp only [g', Game.applyPlayerManaEvent, hq, ↓reduceDIte]
    exact Array.getElem_set_ne hq hr (Ne.symm hne)
  · simp [g', Game.applyPlayerManaEvent, hq]

/-- CR 106.13 (two distinct players): Applying `manaEmptied p lost false none`
followed by `manaAdded q lost` (with `p.idx ≠ q.idx`) empties `p`'s pool to
`ManaPool.empty` and appends `lost` verbatim onto `q`'s pool. -/
theorem Game.applyPlayerManaEvent_transfer_distinct_players (g : Game) (p q : PlayerId)
    (hp : p.idx < g.players.size) (hq : q.idx < g.players.size)
    (hnePQ : p.idx ≠ q.idx)
    (hnonEmpty : (g.players[p.idx]'hp).manaPool.isEmpty = false) :
    let lost := (g.players[p.idx]'hp).manaPool.toUnits
    let g1 := g.applyPlayerManaEvent (.manaEmptied p lost false none)
    let g2 := g1.applyPlayerManaEvent (.manaAdded q lost)
    (g2.players[p.idx]'(by rw [applyPlayerManaEvent_players_size, applyPlayerManaEvent_players_size]; exact hp)).manaPool =
        ManaPool.empty ∧
      (g2.players[q.idx]'(by rw [applyPlayerManaEvent_players_size, applyPlayerManaEvent_players_size]; exact hq)).manaPool.units =
        (g.players[q.idx]'hq).manaPool.units ++ lost := by
  intro lost g1 g2
  have hp1 : p.idx < g1.players.size := by rw [applyPlayerManaEvent_players_size]; exact hp
  have hq1 : q.idx < g1.players.size := by rw [applyPlayerManaEvent_players_size]; exact hq
  constructor
  · have hstep2 := Game.applyPlayerManaEvent_manaAdded_other_player_unchanged g1 q p lost hp1 hnePQ
    have hstep1 := Game.applyPlayerManaEvent_manaEmptied_self_empties g p hp hnonEmpty
    exact (congrArg Player.manaPool hstep2).trans hstep1
  · have hstep2 := Game.applyPlayerManaEvent_manaAdded_appends_verbatim g1 q lost hq1
    have hstep1 := Game.applyPlayerManaEvent_manaEmptied_other_player_unchanged g p q lost false none hq (Ne.symm hnePQ)
    rw [hstep2, hstep1]

/-- CR 106.13 ("Note that these may be the same player"): Applying
`manaEmptied p lost false none` followed by `manaAdded p lost` leaves `p`'s mana
pool equal to its exact original `ManaPool` (all `ManaUnit`s and every field
preserved identically in order). -/
theorem Game.applyPlayerManaEvent_transfer_same_player (g : Game) (p : PlayerId)
    (hp : p.idx < g.players.size)
    (hnonEmpty : (g.players[p.idx]'hp).manaPool.isEmpty = false) :
    let lost := (g.players[p.idx]'hp).manaPool.toUnits
    let g1 := g.applyPlayerManaEvent (.manaEmptied p lost false none)
    let g2 := g1.applyPlayerManaEvent (.manaAdded p lost)
    (g2.players[p.idx]'(by rw [applyPlayerManaEvent_players_size, applyPlayerManaEvent_players_size]; exact hp)).manaPool =
      (g.players[p.idx]'hp).manaPool := by
  intro lost g1 g2
  have hp1 : p.idx < g1.players.size := by rw [applyPlayerManaEvent_players_size]; exact hp
  have hstep1 := Game.applyPlayerManaEvent_manaEmptied_self_empties g p hp hnonEmpty
  have hstep2 := Game.applyPlayerManaEvent_manaAdded_appends_verbatim g1 p lost hp1
  have hu2 : (g2.players[p.idx]'(by rw [applyPlayerManaEvent_players_size, applyPlayerManaEvent_players_size]; exact hp)).manaPool.units =
      (g.players[p.idx]'hp).manaPool.units := by
    calc (g2.players[p.idx]'(by rw [applyPlayerManaEvent_players_size, applyPlayerManaEvent_players_size]; exact hp)).manaPool.units
        = (g1.players[p.idx]'hp1).manaPool.units ++ lost := hstep2
      _ = ManaPool.empty.units ++ lost := by rw [hstep1]
      _ = (g.players[p.idx]'hp).manaPool.units := by simp [ManaPool.empty, lost, ManaPool.toUnits]
  cases hm2 : (g2.players[p.idx]'(by rw [applyPlayerManaEvent_players_size, applyPlayerManaEvent_players_size]; exact hp)).manaPool with
  | mk us2 =>
    cases hm0 : (g.players[p.idx]'hp).manaPool with
    | mk us0 =>
      rw [hm2, hm0] at hu2
      exact congrArg ManaPool.mk hu2

/-- CR 106.13 / CR 810.5: A transfer from `p` to `q` leaves every third player
`r` (`r.idx ≠ p.idx ∧ r.idx ≠ q.idx`) completely unchanged. -/
theorem Game.applyPlayerManaEvent_transfer_third_player_unchanged (g : Game)
    (p q r : PlayerId) (lost : Array ManaUnit)
    (hr : r.idx < g.players.size) (hnp : r.idx ≠ p.idx) (hnq : r.idx ≠ q.idx) :
    let g1 := g.applyPlayerManaEvent (.manaEmptied p lost false none)
    let g2 := g1.applyPlayerManaEvent (.manaAdded q lost)
    g2.players[r.idx]'(by rw [applyPlayerManaEvent_players_size, applyPlayerManaEvent_players_size]; exact hr) =
      g.players[r.idx]'hr := by
  intro g1 g2
  have hr1 : r.idx < g1.players.size := by rw [applyPlayerManaEvent_players_size]; exact hr
  have h2 := Game.applyPlayerManaEvent_manaAdded_other_player_unchanged g1 q r lost hr1 hnq
  have h1 := Game.applyPlayerManaEvent_manaEmptied_other_player_unchanged g p r lost false none hr hnp
  exact h2.trans h1

/-- Lift `applyPlayerManaEvent_manaEmptied_self_empties` through full `Game.applyChange`. -/
theorem Game.applyChange_manaEmptied_self_empties (g : Game) (p : PlayerId)
    (evIdx : Option Nat) (hp : p.idx < g.players.size)
    (hne : (g.players[p.idx]'hp).manaPool.isEmpty = false) :
    let units := (g.players[p.idx]'hp).manaPool.toUnits
    let g' := g.applyChange (.rules (.player (.manaEmptied p units false none))) evIdx
    (g'.players[p.idx]'(by
      change (g.applyPlayerManaEvent (.manaEmptied p units false none)).players.size |> (p.idx < ·)
      rw [applyPlayerManaEvent_players_size]; exact hp)).manaPool = ManaPool.empty :=
  Game.applyPlayerManaEvent_manaEmptied_self_empties g p hp hne

/-- Lift `applyPlayerManaEvent_manaAdded_appends_verbatim` through full `Game.applyChange`. -/
theorem Game.applyChange_manaAdded_appends_verbatim (g : Game) (q : PlayerId)
    (units : Array ManaUnit) (evIdx : Option Nat) (hq : q.idx < g.players.size) :
    let g' := g.applyChange (.rules (.player (.manaAdded q units))) evIdx
    (g'.players[q.idx]'(by
      change (g.applyPlayerManaEvent (.manaAdded q units)).players.size |> (q.idx < ·)
      rw [applyPlayerManaEvent_players_size]; exact hq)).manaPool.units =
      (g.players[q.idx]'hq).manaPool.units ++ units :=
  Game.applyPlayerManaEvent_manaAdded_appends_verbatim g q units hq

/-- CR 106.13 / CR 106.4: Transferred mana carrying `keepUntilEndOfTurn = true`
continues to be retained across non-cleanup step/phase endings in the recipient's
mana pool (`applyPlayerManaEvent (.manaEmptied q #[] false none)`). -/
theorem Game.applyPlayerManaEvent_stepEnd_retains_transferred_keepUntilEndOfTurn
    (g : Game) (q : PlayerId) (u : ManaUnit)
    (hq : q.idx < g.players.size)
    (hstep : g.step ≠ .cleanup)
    (hkeep : u.keepUntilEndOfTurn = true)
    (hmem : u ∈ (g.players[q.idx]'hq).manaPool.units) :
    let g' := g.applyPlayerManaEvent (.manaEmptied q #[] false none)
    u ∈ (g'.players[q.idx]'(by rw [applyPlayerManaEvent_players_size]; exact hq)).manaPool.units := by
  intro g'
  have hneCl : (g.step != .cleanup) = true := by
    have hEqFalse : (g.step == .cleanup) = false := by
      cases hs : g.step <;> first | (exfalso; exact hstep hs) | rfl
    simp [bne, hEqFalse]
  let retPred : ManaUnit → Bool := fun x =>
    (x.keepUntilEndOfTurn && g.step != .cleanup) ||
    (x.keepUntilEndOfCombat &&
      (g.step == .beginningOfCombat || g.step == .declareAttackers ||
       g.step == .declareBlockers || g.step == .combatDamage)) ||
    g.activeEffects.any (fun (_, s) =>
      match s with
      | .playerRule q' (.dontLoseUnspentMana col?) d =>
        q' == q && g.durationActive d &&
          match col? with | none => true | some c => x.mana == .colored c
      | _ => false)
  have hret : retPred u = true := by
    simp [retPred, hkeep, hneCl]
  have hany : (g.players[q.idx]'hq).manaPool.units.any retPred = true := by
    rw [Array.any_eq_true]
    rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
    exact ⟨i, hi, heq ▸ hret⟩
  have hpool : (g'.players[q.idx]'(by rw [applyPlayerManaEvent_players_size]; exact hq)).manaPool.units =
      (g.players[q.idx]'hq).manaPool.units.filter retPred := by
    unfold g' Game.applyPlayerManaEvent
    simp only [hq, ↓reduceDIte, Array.getElem_set_self, Array.isEmpty_empty,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if (g.players[q.idx]'hq).manaPool.units.any retPred = true then
      { units := (g.players[q.idx]'hq).manaPool.units.filter retPred } else ManaPool.empty).units = _
    simp [hany]
  rw [hpool]
  exact Array.mem_filter.mpr ⟨hmem, hret⟩

/-- CR 106.13 / CR 702.189a: Transferred Firebending mana carrying
`keepUntilEndOfCombat = true` continues to be retained across pre-end-of-combat
steps (`beginningOfCombat`, `declareAttackers`, `declareBlockers`, `combatDamage`)
in the recipient's mana pool. -/
theorem Game.applyPlayerManaEvent_stepEnd_retains_transferred_keepUntilEndOfCombat
    (g : Game) (q : PlayerId) (u : ManaUnit)
    (hq : q.idx < g.players.size)
    (hstep : (g.step == .beginningOfCombat || g.step == .declareAttackers ||
              g.step == .declareBlockers || g.step == .combatDamage) = true)
    (hkeep : u.keepUntilEndOfCombat = true)
    (hmem : u ∈ (g.players[q.idx]'hq).manaPool.units) :
    let g' := g.applyPlayerManaEvent (.manaEmptied q #[] false none)
    u ∈ (g'.players[q.idx]'(by rw [applyPlayerManaEvent_players_size]; exact hq)).manaPool.units := by
  intro g'
  let retPred : ManaUnit → Bool := fun x =>
    (x.keepUntilEndOfTurn && g.step != .cleanup) ||
    (x.keepUntilEndOfCombat &&
      (g.step == .beginningOfCombat || g.step == .declareAttackers ||
       g.step == .declareBlockers || g.step == .combatDamage)) ||
    g.activeEffects.any (fun (_, s) =>
      match s with
      | .playerRule q' (.dontLoseUnspentMana col?) d =>
        q' == q && g.durationActive d &&
          match col? with | none => true | some c => x.mana == .colored c
      | _ => false)
  have hret : retPred u = true := by
    simp [retPred, hkeep, hstep]
  have hany : (g.players[q.idx]'hq).manaPool.units.any retPred = true := by
    rw [Array.any_eq_true]
    rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
    exact ⟨i, hi, heq ▸ hret⟩
  have hpool : (g'.players[q.idx]'(by rw [applyPlayerManaEvent_players_size]; exact hq)).manaPool.units =
      (g.players[q.idx]'hq).manaPool.units.filter retPred := by
    unfold g' Game.applyPlayerManaEvent
    simp only [hq, ↓reduceDIte, Array.getElem_set_self, Array.isEmpty_empty,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if (g.players[q.idx]'hq).manaPool.units.any retPred = true then
      { units := (g.players[q.idx]'hq).manaPool.units.filter retPred } else ManaPool.empty).units = _
    simp [hany]
  rw [hpool]
  exact Array.mem_filter.mpr ⟨hmem, hret⟩

/-! ### 4. Runtime Helpers (`emptyPlayerManaPools`, `addTransferredMana`, `loseAndTransferUnspentMana`) -/

theorem Game.emptyPlayerManaPools_empty (g : Game) (cause : EventCause) :
    g.emptyPlayerManaPools #[] cause = (g, #[]) := rfl

theorem Game.emptyPlayerManaPools_departed_noop (g : Game) (p : PlayerId)
    (cause : EventCause) (hdep : g.stillInGame p = false) :
    g.emptyPlayerManaPools #[p] cause = (g, #[]) := by
  simp [Game.emptyPlayerManaPools, hdep]

theorem Game.emptyPlayerManaPools_empty_pool_noop (g : Game) (p : PlayerId)
    (cause : EventCause)
    (hempty : ((g.findPlayer? p).map (·.manaPool)).getD {} = ManaPool.empty) :
    g.emptyPlayerManaPools #[p] cause = (g, #[]) := by
  unfold Game.emptyPlayerManaPools
  rw [← Array.foldl_toList]
  change (if !g.stillInGame p then (g, #[])
    else
      let pool := ((g.findPlayer? p).map (·.manaPool)).getD {}
      if pool.isEmpty then (g, #[])
      else
        let units := pool.toUnits
        let g' := (g.record (GameEvent.manaEmptied g.turnNumber p units false (cause := some cause)))
          |>.logMsg s!"{g.playerName p} loses all unspent mana"
        (g', #[] ++ units)) = (g, #[])
  by_cases hliv : g.stillInGame p = true
  · simp [hliv, hempty, ManaPool.empty, ManaPool.isEmpty]
  · simp [hliv]

theorem Game.emptyPlayerManaPools_singleton_nonempty (g : Game) (p : PlayerId)
    (cause : EventCause) (hliv : g.stillInGame p = true)
    (pl : Player) (hfind : g.findPlayer? p = some pl)
    (hne : pl.manaPool.isEmpty = false) :
    g.emptyPlayerManaPools #[p] cause =
      ((g.record (GameEvent.manaEmptied g.turnNumber p pl.manaPool.toUnits false (cause := some cause)))
        |>.logMsg s!"{g.playerName p} loses all unspent mana", pl.manaPool.toUnits) := by
  unfold Game.emptyPlayerManaPools
  simp [hliv, hfind, hne]

theorem Game.addTransferredMana_empty_units (g : Game) (toPlayers : Array PlayerId)
    (cause : EventCause) :
    g.addTransferredMana toPlayers #[] cause = g := by
  simp [Game.addTransferredMana]

theorem Game.addTransferredMana_empty_players (g : Game) (lostUnits : Array ManaUnit)
    (cause : EventCause) :
    g.addTransferredMana #[] lostUnits cause = g := by
  unfold Game.addTransferredMana
  by_cases h : lostUnits.isEmpty = true <;> simp [h]

theorem Game.addTransferredMana_departed_noop (g : Game) (q : PlayerId)
    (lostUnits : Array ManaUnit) (cause : EventCause)
    (hdep : g.stillInGame q = false) :
    g.addTransferredMana #[q] lostUnits cause = g := by
  unfold Game.addTransferredMana
  by_cases h : lostUnits.isEmpty = true <;> simp [h, hdep]

theorem Game.addTransferredMana_singleton_living (g : Game) (q : PlayerId)
    (lostUnits : Array ManaUnit) (cause : EventCause)
    (hne : lostUnits.isEmpty = false) (hliv : g.stillInGame q = true) :
    g.addTransferredMana #[q] lostUnits cause =
      ((g.record (GameEvent.manaAdded g.turnNumber q lostUnits (cause := some cause)))
        |>.logMsg s!"{g.playerName q} adds the mana lost this way") := by
  simp [Game.addTransferredMana, hne, hliv]

/-- CR 106.13: When no living player in `fromPlayers` has unspent mana (including
empty `fromPlayers`, departed players, or empty mana pools), `loseAndTransferUnspentMana`
is strictly a no-op returning `(g, #[])` with zero events emitted. -/
theorem Game.loseAndTransferUnspentMana_no_mana_eq_self (g : Game)
    (fromPlayers toPlayers : Array PlayerId) (cause : EventCause)
    (hnone : (Game.apnapLivingPlayers g fromPlayers).any (fun p =>
      ((g.findPlayer? p).map (!·.manaPool.isEmpty)).getD false) = false) :
    g.loseAndTransferUnspentMana fromPlayers toPlayers cause = (g, #[]) := by
  unfold Game.loseAndTransferUnspentMana
  simp [hnone]

private theorem applyChange_manaEmptied_eq (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (evIdx? : Option Nat) :
    g.applyChange (.rules (.player (.manaEmptied p units false none))) evIdx? =
      g.applyPlayerManaEvent (.manaEmptied p units false none) := rfl

private theorem applyChange_manaAdded_eq (g : Game) (q : PlayerId)
    (units : Array ManaUnit) (evIdx? : Option Nat) :
    g.applyChange (.rules (.player (.manaAdded q units))) evIdx? =
      g.applyPlayerManaEvent (.manaAdded q units) := rfl

private theorem applyChange_logMsg_players (g : Game) (msg : String) (evIdx? : Option Nat) :
    (g.applyChange (.engine (.logMsg msg)) evIdx?).players = g.players := rfl

private theorem applyChange_logMsg_currentBatch (g : Game) (msg : String) (evIdx? : Option Nat) :
    (g.applyChange (.engine (.logMsg msg)) evIdx?).currentBatch = g.currentBatch := rfl

private theorem applyChange_setPausedBatchCause_players (g : Game) (c? : Option EventCause)
    (evIdx? : Option Nat) :
    (g.applyChange (.engine (.setPausedBatchCause c?)) evIdx?).players = g.players := by
  change (match g.currentBatch with
    | some (bid, _) => { g with currentBatch := some (bid, c?) }
    | none => g).players = g.players
  cases g.currentBatch <;> rfl

private theorem applyPlayerManaEvent_manaEmptied_nonempty_players_congr
    (g1 g2 : Game) (p : PlayerId) (units : Array ManaUnit)
    (hpl : g1.players = g2.players) (hne : units.isEmpty = false) :
    (g1.applyPlayerManaEvent (.manaEmptied p units false none)).players =
      (g2.applyPlayerManaEvent (.manaEmptied p units false none)).players := by
  unfold Game.applyPlayerManaEvent
  by_cases hp : p.idx < g2.players.size
  · have hp1 : p.idx < g1.players.size := by rw [hpl]; exact hp
    simp only [hp1, hp, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hne, Bool.not_false]
    generalize g1.players = ps1 at hpl hp1 ⊢
    subst hpl
    rfl
  · have hp1 : ¬ p.idx < g1.players.size := by rw [hpl]; exact hp
    simp only [hp1, hp, ↓reduceDIte]
    exact hpl

private theorem applyPlayerManaEvent_manaAdded_players_congr
    (g1 g2 : Game) (q : PlayerId) (units : Array ManaUnit)
    (hpl : g1.players = g2.players) :
    (g1.applyPlayerManaEvent (.manaAdded q units)).players =
      (g2.applyPlayerManaEvent (.manaAdded q units)).players := by
  unfold Game.applyPlayerManaEvent
  by_cases hq : q.idx < g2.players.size
  · have hq1 : q.idx < g1.players.size := by rw [hpl]; exact hq
    simp only [hq1, hq, ↓reduceDIte]
    generalize g1.players = ps1 at hpl hq1 ⊢
    subst hpl
    rfl
  · have hq1 : ¬ q.idx < g1.players.size := by rw [hpl]; exact hq
    simp only [hq1, hq, ↓reduceDIte]
    exact hpl

private theorem record_openBatch_players_manaEmptied (g : Game)
    (bid : BatchId) (bc? : Option EventCause) (hbatch : g.currentBatch = some (bid, bc?))
    (p : PlayerId) (units : Array ManaUnit) (cause : EventCause)
    (hne : units.isEmpty = false) :
    (g.record (GameEvent.manaEmptied g.turnNumber p units false (cause := some cause))).players =
      (g.applyPlayerManaEvent (.manaEmptied p units false none)).players := by
  unfold Game.record Game.applyEvent Game.applySingleRulesEventInBatch
  simp only [GameEvent.manaEmptied, GameEvent.change, hbatch,
    Option.map_some, Option.join_some, Option.getD_some]
  cases hrc : g.resolveCauseInBatch bc? cause with
  | mk cause' rest =>
    cases rest with
    | mk bumpId? nextBc? =>
      dsimp only
      let gp : Game := g.pushEvent (.rules g.turnNumber (.player (.manaEmptied p units false none)) cause' (some bid))
      have hpl :
          ({ gp with
            nextBatchId := max gp.nextBatchId (bid.raw + 1)
            currentBatch := gp.currentBatch.map (fun (x : BatchId × Option EventCause) => (x.1, nextBc?)) }).players = g.players := rfl
      cases bumpId?
      · rw [applyChange_manaEmptied_eq]
        exact applyPlayerManaEvent_manaEmptied_nonempty_players_congr _ g p units hpl hne
      · rw [applyChange_manaEmptied_eq]
        exact applyPlayerManaEvent_manaEmptied_nonempty_players_congr _ g p units hpl hne

private theorem record_openBatch_players_manaAdded (g : Game)
    (bid : BatchId) (bc? : Option EventCause) (hbatch : g.currentBatch = some (bid, bc?))
    (q : PlayerId) (units : Array ManaUnit) (cause : EventCause) :
    (g.record (GameEvent.manaAdded g.turnNumber q units (cause := some cause))).players =
      (g.applyPlayerManaEvent (.manaAdded q units)).players := by
  unfold Game.record Game.applyEvent Game.applySingleRulesEventInBatch
  simp only [GameEvent.manaAdded, GameEvent.change, hbatch,
    Option.map_some, Option.join_some, Option.getD_some]
  cases hrc : g.resolveCauseInBatch bc? cause with
  | mk cause' rest =>
    cases rest with
    | mk bumpId? nextBc? =>
      dsimp only
      let gp : Game := g.pushEvent (.rules g.turnNumber (.player (.manaAdded q units)) cause' (some bid))
      have hpl :
          ({ gp with
            nextBatchId := max gp.nextBatchId (bid.raw + 1)
            currentBatch := gp.currentBatch.map (fun (x : BatchId × Option EventCause) => (x.1, nextBc?)) }).players = g.players := rfl
      cases bumpId?
      · rw [applyChange_manaAdded_eq]
        exact applyPlayerManaEvent_manaAdded_players_congr _ g q units hpl
      · rw [applyChange_manaAdded_eq]
        exact applyPlayerManaEvent_manaAdded_players_congr _ g q units hpl

private theorem record_openBatch_preserves_batch_manaEmptied (g : Game)
    (bid : BatchId) (bc? : Option EventCause) (hbatch : g.currentBatch = some (bid, bc?))
    (p : PlayerId) (units : Array ManaUnit) (cause : EventCause) :
    ∃ bc'?,
      (g.record (GameEvent.manaEmptied g.turnNumber p units false (cause := some cause))).currentBatch =
        some (bid, bc'?) := by
  unfold Game.record Game.applyEvent Game.applySingleRulesEventInBatch
  simp only [GameEvent.manaEmptied, GameEvent.change, hbatch,
    Option.map_some, Option.join_some, Option.getD_some]
  cases hrc : g.resolveCauseInBatch bc? cause with
  | mk cause' rest =>
    cases rest with
    | mk bumpId? nextBc? =>
      dsimp only
      refine ⟨nextBc?, ?_⟩
      have hcb : ∀ (st : Game), st.currentBatch = some (bid, nextBc?) →
          (st.applyPlayerManaEvent (.manaEmptied p units false none)).currentBatch = some (bid, nextBc?) := by
        intro st hst
        unfold Game.applyPlayerManaEvent
        by_cases hp : p.idx < st.players.size <;> simp [hp, hst]
      let gp : Game := g.pushEvent (.rules g.turnNumber (.player (.manaEmptied p units false none)) cause' (some bid))
      have hcb0 :
          ({ gp with
            nextBatchId := max gp.nextBatchId (bid.raw + 1)
            currentBatch := gp.currentBatch.map (fun (x : BatchId × Option EventCause) => (x.1, nextBc?)) }).currentBatch =
            some (bid, nextBc?) := by
        simp [gp, Game.pushEvent, hbatch]
      cases bumpId?
      · rw [applyChange_manaEmptied_eq]; exact hcb _ hcb0
      · rw [applyChange_manaEmptied_eq]; exact hcb _ hcb0

private theorem logMsg_preserves_players (g : Game) (msg : String) :
    (g.logMsg msg).players = g.players := by
  unfold Game.logMsg Game.change Game.applyEngineEvent
  dsimp only
  exact applyChange_logMsg_players _ msg _

private theorem logMsg_preserves_currentBatch (g : Game) (msg : String) :
    (g.logMsg msg).currentBatch = g.currentBatch := by
  unfold Game.logMsg Game.change Game.applyEngineEvent
  dsimp only
  exact applyChange_logMsg_currentBatch _ msg _

private theorem stillInGame_congr_players (g1 g2 : Game) (p : PlayerId)
    (h : g1.players = g2.players) :
    g1.stillInGame p = g2.stillInGame p := by
  unfold Game.stillInGame Game.HasPlayer Game.playerOf
  have aux : ∀ (ps1 ps2 : Array Player), ps1 = ps2 →
      (if hp : p.idx < ps1.size then !ps1[p.idx].lost && !ps1[p.idx].leftTheGame else false) =
      (if hp : p.idx < ps2.size then !ps2[p.idx].lost && !ps2[p.idx].leftTheGame else false) := by
    intro ps1 ps2 heq; subst heq; rfl
  exact aux g1.players g2.players h

private theorem logMsg_preserves_stillInGame (g : Game) (msg : String) (p : PlayerId) :
    (g.logMsg msg).stillInGame p = g.stillInGame p :=
  stillInGame_congr_players _ _ p (logMsg_preserves_players g msg)

private theorem applyPlayerManaEvent_preserves_stillInGame (g : Game) (e : PlayerEvent)
    (r : PlayerId) :
    (g.applyPlayerManaEvent e).stillInGame r = g.stillInGame r := by
  unfold Game.stillInGame Game.HasPlayer Game.playerOf
  unfold Game.applyPlayerManaEvent
  cases e with
  | manaAdded q units =>
    by_cases hq : q.idx < g.players.size
    · simp only [hq, ↓reduceDIte, Array.size_set]
      by_cases hr : r.idx < g.players.size
      · simp only [hr, ↓reduceDIte]
        by_cases heq : r.idx = q.idx
        · simp [heq]
        · rw [Array.getElem_set_ne hq hr (Ne.symm heq)]
      · simp [hr]
    · simp only [hq, ↓reduceDIte]; rfl
  | manaSpent q units fo =>
    by_cases hq : q.idx < g.players.size
    · simp only [hq, ↓reduceDIte, Array.size_set]
      by_cases hr : r.idx < g.players.size
      · simp only [hr, ↓reduceDIte]
        by_cases heq : r.idx = q.idx
        · simp [heq]
        · rw [Array.getElem_set_ne hq hr (Ne.symm heq)]
      · simp [hr]
    · simp only [hq, ↓reduceDIte]; rfl
  | manaEmptied q units kc kc? =>
    by_cases hq : q.idx < g.players.size
    · simp only [hq, ↓reduceDIte, Array.size_set]
      by_cases hr : r.idx < g.players.size
      · simp only [hr, ↓reduceDIte]
        by_cases heq : r.idx = q.idx
        · simp [heq]
        · rw [Array.getElem_set_ne hq hr (Ne.symm heq)]
      · simp [hr]
    · simp only [hq, ↓reduceDIte]; rfl
  | _ => rfl

private theorem record_openBatch_manaEmptied_preserves_stillInGame (g : Game)
    (bid : BatchId) (bc? : Option EventCause) (hbatch : g.currentBatch = some (bid, bc?))
    (p r : PlayerId) (units : Array ManaUnit) (cause : EventCause)
    (hne : units.isEmpty = false) :
    (g.record (GameEvent.manaEmptied g.turnNumber p units false (cause := some cause))).stillInGame r =
      g.stillInGame r :=
  (stillInGame_congr_players _ _ r
    (record_openBatch_players_manaEmptied g bid bc? hbatch p units cause hne)).trans
    (applyPlayerManaEvent_preserves_stillInGame g (.manaEmptied p units false none) r)

private theorem change_setPausedBatchCause_players (g : Game) (c? : Option EventCause) :
    (g.change (.setPausedBatchCause c?)).players = g.players := by
  unfold Game.change Game.applyEngineEvent
  dsimp only
  exact applyChange_setPausedBatchCause_players _ _ _

private theorem withBatchCoreReturn_openBatch_players {α : Type} (g : Game)
    (bid : BatchId) (bc? : Option EventCause) (hbatch : g.currentBatch = some (bid, bc?))
    (cause : Option EventCause) (f : Game → Game × α) (quiet : Bool) :
    let g0 : Game :=
      { g with
        currentBatch := some (bid, bc?.orElse (fun _ => cause))
        openBatchSuppressInteractive := quiet || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }
    (g.withBatchCoreReturn cause f quiet).1.players = (f g0).1.players ∧
      (g.withBatchCoreReturn cause f quiet).2 = (f g0).2 := by
  intro g0
  unfold Game.withBatchCoreReturn
  simp only [hbatch]
  cases hf : f g0 with
  | mk g1 res =>
    dsimp only
    cases hcb : g1.currentBatch with
    | none => exact ⟨rfl, rfl⟩
    | some cb =>
      dsimp only
      refine ⟨?_, rfl⟩
      split
      · have hite : ∀ (b : Bool) (x y : Game),
            x.players = g1.players → y.players = g1.players →
            (if b = true then x else y).players = g1.players := by
          intro b x y hx hy
          cases b
          · exact hy
          · exact hx
        apply hite
        · exact change_setPausedBatchCause_players g1 _
        · rfl
      · rfl

private theorem apnapLivingPlayers_singleton_living (g : Game) (p : PlayerId)
    (hliv : g.stillInGame p = true) :
    Game.apnapLivingPlayers g #[p] = #[p] := by
  simp [Game.apnapLivingPlayers, hliv]

private theorem apnapLivingPlayers_singleton_departed (g : Game) (p : PlayerId)
    (hdep : g.stillInGame p = false) :
    Game.apnapLivingPlayers g #[p] = #[] := by
  simp [Game.apnapLivingPlayers, hdep]

private theorem findPlayer?_of_lt (g : Game) (p : PlayerId) (hp : p.idx < g.players.size) :
    g.findPlayer? p = some (g.players[p.idx]'hp) := by
  simp [Game.findPlayer?, Game.HasPlayer, Game.playerOf, hp]
  rfl

/-- CR 106.13 end-to-end open-batch transfer (two distinct living players):
`g.loseAndTransferUnspentMana #[p] #[q] cause` empties `p`'s pool completely,
appends `p`'s exact `ManaUnit`s verbatim onto `q`'s pool, and returns `p`'s
exact lost `ManaUnit` array. -/
theorem Game.loseAndTransferUnspentMana_open_batch_two_players (g : Game)
    (bid : BatchId) (bc? : Option EventCause) (hbatch : g.currentBatch = some (bid, bc?))
    (p q : PlayerId) (cause : EventCause)
    (hp : p.idx < g.players.size) (hq : q.idx < g.players.size)
    (hnePQ : p.idx ≠ q.idx)
    (hlivP : g.stillInGame p = true) (hlivQ : g.stillInGame q = true)
    (hnonEmpty : (g.players[p.idx]'hp).manaPool.isEmpty = false) :
    let lost := (g.players[p.idx]'hp).manaPool.toUnits
    let res := g.loseAndTransferUnspentMana #[p] #[q] cause
    res.2 = lost ∧
      (∃ hp' : p.idx < res.1.players.size, (res.1.players[p.idx]'hp').manaPool = ManaPool.empty) ∧
      (∃ hq' : q.idx < res.1.players.size,
        (res.1.players[q.idx]'hq').manaPool.units = (g.players[q.idx]'hq).manaPool.units ++ lost) := by
  intro lost res
  have hfindP : g.findPlayer? p = some (g.players[p.idx]'hp) := findPlayer?_of_lt g p hp
  have hfrom : Game.apnapLivingPlayers g #[p] = #[p] :=
    apnapLivingPlayers_singleton_living g p hlivP
  have hto : Game.apnapLivingPlayers g #[q] = #[q] :=
    apnapLivingPlayers_singleton_living g q hlivQ
  have hany : (Game.apnapLivingPlayers g #[p]).any (fun r =>
      ((g.findPlayer? r).map (!·.manaPool.isEmpty)).getD false) = true := by
    simp [hfrom, hfindP, hnonEmpty]
  have hresEq : res = g.withBatchCoreReturn (some cause) (fun st =>
      let (st1, lu) := st.emptyPlayerManaPools #[p] cause
      (st1.addTransferredMana #[q] lu cause, lu)) := by
    unfold res Game.loseAndTransferUnspentMana
    dsimp only
    rw [hany]
    simp [hfrom, hto]
  rw [hresEq]
  let g0 : Game :=
    { g with
      currentBatch := some (bid, bc?.orElse (fun _ => some cause))
      openBatchSuppressInteractive := false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }
  have hw := withBatchCoreReturn_openBatch_players g bid bc? hbatch (some cause)
    (fun st =>
      let (st1, lu) := st.emptyPlayerManaPools #[p] cause
      (st1.addTransferredMana #[q] lu cause, lu)) false
  have hphase1 : g0.emptyPlayerManaPools #[p] cause =
      ((g0.record (GameEvent.manaEmptied g0.turnNumber p lost false (cause := some cause)))
        |>.logMsg s!"{g0.playerName p} loses all unspent mana", lost) :=
    Game.emptyPlayerManaPools_singleton_nonempty g0 p cause hlivP (g.players[p.idx]'hp) hfindP hnonEmpty
  let g1rec := g0.record (GameEvent.manaEmptied g0.turnNumber p lost false (cause := some cause))
  let g1 := g1rec.logMsg s!"{g0.playerName p} loses all unspent mana"
  rcases record_openBatch_preserves_batch_manaEmptied g0 bid (bc?.orElse (fun _ => some cause)) rfl p lost cause with ⟨bc1?, hbc1⟩
  have hg1Batch : g1.currentBatch = some (bid, bc1?) := by
    rw [logMsg_preserves_currentBatch]; exact hbc1
  have hg1LivQ : g1.stillInGame q = true := by
    rw [logMsg_preserves_stillInGame,
      record_openBatch_manaEmptied_preserves_stillInGame g0 bid (bc?.orElse (fun _ => some cause)) rfl p q lost cause hnonEmpty]
    exact hlivQ
  have hphase2 : g1.addTransferredMana #[q] lost cause =
      ((g1.record (GameEvent.manaAdded g1.turnNumber q lost (cause := some cause)))
        |>.logMsg s!"{g1.playerName q} adds the mana lost this way") :=
    Game.addTransferredMana_singleton_living g1 q lost cause hnonEmpty hg1LivQ
  have hplayers1 : g1.players = (g.applyPlayerManaEvent (.manaEmptied p lost false none)).players := by
    rw [logMsg_preserves_players,
      record_openBatch_players_manaEmptied g0 bid (bc?.orElse (fun _ => some cause)) rfl p lost cause hnonEmpty]
    exact applyPlayerManaEvent_manaEmptied_nonempty_players_congr g0 g p lost rfl hnonEmpty
  have hplayers2 : (g1.addTransferredMana #[q] lost cause).players =
      ((g.applyPlayerManaEvent (.manaEmptied p lost false none)).applyPlayerManaEvent (.manaAdded q lost)).players := by
    rw [hphase2, logMsg_preserves_players,
      record_openBatch_players_manaAdded g1 bid bc1? hg1Batch q lost cause]
    exact applyPlayerManaEvent_manaAdded_players_congr g1 _ q lost hplayers1
  have hplayersFinal :
      (g.withBatchCoreReturn (some cause) (fun st =>
        let (st1, lu) := st.emptyPlayerManaPools #[p] cause
        (st1.addTransferredMana #[q] lu cause, lu))).1.players =
      ((g.applyPlayerManaEvent (.manaEmptied p lost false none)).applyPlayerManaEvent (.manaAdded q lost)).players := by
    rw [hw.1, hphase1]
    exact hplayers2
  have hpair := Game.applyPlayerManaEvent_transfer_distinct_players g p q hp hq hnePQ hnonEmpty
  refine ⟨?_, ?_, ?_⟩
  · rw [hw.2, hphase1]
  · refine ⟨by rw [hplayersFinal, applyPlayerManaEvent_players_size, applyPlayerManaEvent_players_size]; exact hp, ?_⟩
    simpa [hplayersFinal] using hpair.1
  · refine ⟨by rw [hplayersFinal, applyPlayerManaEvent_players_size, applyPlayerManaEvent_players_size]; exact hq, ?_⟩
    simpa [hplayersFinal] using hpair.2

/-- CR 106.13 ("Note that these may be the same player") end-to-end open-batch
transfer: `g.loseAndTransferUnspentMana #[p] #[p] cause` returns `p`'s exact
lost `ManaUnit`s and leaves `p`'s mana pool identical to its original `ManaPool`. -/
theorem Game.loseAndTransferUnspentMana_open_batch_same_player (g : Game)
    (bid : BatchId) (bc? : Option EventCause) (hbatch : g.currentBatch = some (bid, bc?))
    (p : PlayerId) (cause : EventCause)
    (hp : p.idx < g.players.size) (hlivP : g.stillInGame p = true)
    (hnonEmpty : (g.players[p.idx]'hp).manaPool.isEmpty = false) :
    let lost := (g.players[p.idx]'hp).manaPool.toUnits
    let res := g.loseAndTransferUnspentMana #[p] #[p] cause
    res.2 = lost ∧
      ∃ hp' : p.idx < res.1.players.size,
        (res.1.players[p.idx]'hp').manaPool = (g.players[p.idx]'hp).manaPool := by
  intro lost res
  have hfindP : g.findPlayer? p = some (g.players[p.idx]'hp) := findPlayer?_of_lt g p hp
  have hfrom : Game.apnapLivingPlayers g #[p] = #[p] :=
    apnapLivingPlayers_singleton_living g p hlivP
  have hany : (Game.apnapLivingPlayers g #[p]).any (fun r =>
      ((g.findPlayer? r).map (!·.manaPool.isEmpty)).getD false) = true := by
    simp [hfrom, hfindP, hnonEmpty]
  have hresEq : res = g.withBatchCoreReturn (some cause) (fun st =>
      let (st1, lu) := st.emptyPlayerManaPools #[p] cause
      (st1.addTransferredMana #[p] lu cause, lu)) := by
    unfold res Game.loseAndTransferUnspentMana
    dsimp only
    rw [hany]
    simp [hfrom]
  rw [hresEq]
  let g0 : Game :=
    { g with
      currentBatch := some (bid, bc?.orElse (fun _ => some cause))
      openBatchSuppressInteractive := false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }
  have hw := withBatchCoreReturn_openBatch_players g bid bc? hbatch (some cause)
    (fun st =>
      let (st1, lu) := st.emptyPlayerManaPools #[p] cause
      (st1.addTransferredMana #[p] lu cause, lu)) false
  have hphase1 : g0.emptyPlayerManaPools #[p] cause =
      ((g0.record (GameEvent.manaEmptied g0.turnNumber p lost false (cause := some cause)))
        |>.logMsg s!"{g0.playerName p} loses all unspent mana", lost) :=
    Game.emptyPlayerManaPools_singleton_nonempty g0 p cause hlivP (g.players[p.idx]'hp) hfindP hnonEmpty
  let g1rec := g0.record (GameEvent.manaEmptied g0.turnNumber p lost false (cause := some cause))
  let g1 := g1rec.logMsg s!"{g0.playerName p} loses all unspent mana"
  rcases record_openBatch_preserves_batch_manaEmptied g0 bid (bc?.orElse (fun _ => some cause)) rfl p lost cause with ⟨bc1?, hbc1⟩
  have hg1Batch : g1.currentBatch = some (bid, bc1?) := by
    rw [logMsg_preserves_currentBatch]; exact hbc1
  have hg1LivP : g1.stillInGame p = true := by
    rw [logMsg_preserves_stillInGame,
      record_openBatch_manaEmptied_preserves_stillInGame g0 bid (bc?.orElse (fun _ => some cause)) rfl p p lost cause hnonEmpty]
    exact hlivP
  have hphase2 : g1.addTransferredMana #[p] lost cause =
      ((g1.record (GameEvent.manaAdded g1.turnNumber p lost (cause := some cause)))
        |>.logMsg s!"{g1.playerName p} adds the mana lost this way") :=
    Game.addTransferredMana_singleton_living g1 p lost cause hnonEmpty hg1LivP
  have hplayers1 : g1.players = (g.applyPlayerManaEvent (.manaEmptied p lost false none)).players := by
    rw [logMsg_preserves_players,
      record_openBatch_players_manaEmptied g0 bid (bc?.orElse (fun _ => some cause)) rfl p lost cause hnonEmpty]
    exact applyPlayerManaEvent_manaEmptied_nonempty_players_congr g0 g p lost rfl hnonEmpty
  have hplayersFinal :
      (g.withBatchCoreReturn (some cause) (fun st =>
        let (st1, lu) := st.emptyPlayerManaPools #[p] cause
        (st1.addTransferredMana #[p] lu cause, lu))).1.players =
      ((g.applyPlayerManaEvent (.manaEmptied p lost false none)).applyPlayerManaEvent (.manaAdded p lost)).players := by
    rw [hw.1, hphase1]
    dsimp only
    rw [hphase2, logMsg_preserves_players,
      record_openBatch_players_manaAdded g1 bid bc1? hg1Batch p lost cause]
    exact applyPlayerManaEvent_manaAdded_players_congr g1 _ p lost hplayers1
  have hsame := Game.applyPlayerManaEvent_transfer_same_player g p hp hnonEmpty
  refine ⟨?_, ?_⟩
  · rw [hw.2, hphase1]
  · refine ⟨by rw [hplayersFinal, applyPlayerManaEvent_players_size, applyPlayerManaEvent_players_size]; exact hp, ?_⟩
    simpa [hplayersFinal] using hsame

/-- CR 106.13 / CR 800.4a: When the recipient `q` has left the game
(`stillInGame q = false`), living player `p`'s mana pool is still emptied while
departed `q` receives zero mana (and no `.manaAdded` event is recorded). -/
theorem Game.loseAndTransferUnspentMana_open_batch_departed_recipient (g : Game)
    (bid : BatchId) (bc? : Option EventCause) (hbatch : g.currentBatch = some (bid, bc?))
    (p q : PlayerId) (cause : EventCause)
    (hp : p.idx < g.players.size) (hq : q.idx < g.players.size)
    (hnePQ : p.idx ≠ q.idx)
    (hlivP : g.stillInGame p = true) (hdepQ : g.stillInGame q = false)
    (hnonEmpty : (g.players[p.idx]'hp).manaPool.isEmpty = false) :
    let lost := (g.players[p.idx]'hp).manaPool.toUnits
    let res := g.loseAndTransferUnspentMana #[p] #[q] cause
    res.2 = lost ∧
      (∃ hp' : p.idx < res.1.players.size, (res.1.players[p.idx]'hp').manaPool = ManaPool.empty) ∧
      (∃ hq' : q.idx < res.1.players.size,
        (res.1.players[q.idx]'hq').manaPool = (g.players[q.idx]'hq).manaPool) := by
  intro lost res
  have hfindP : g.findPlayer? p = some (g.players[p.idx]'hp) := findPlayer?_of_lt g p hp
  have hfrom : Game.apnapLivingPlayers g #[p] = #[p] :=
    apnapLivingPlayers_singleton_living g p hlivP
  have hto : Game.apnapLivingPlayers g #[q] = #[] :=
    apnapLivingPlayers_singleton_departed g q hdepQ
  have hany : (Game.apnapLivingPlayers g #[p]).any (fun r =>
      ((g.findPlayer? r).map (!·.manaPool.isEmpty)).getD false) = true := by
    simp [hfrom, hfindP, hnonEmpty]
  have hresEq : res = g.withBatchCoreReturn (some cause) (fun st =>
      let (st1, lu) := st.emptyPlayerManaPools #[p] cause
      (st1.addTransferredMana #[] lu cause, lu)) := by
    unfold res Game.loseAndTransferUnspentMana
    dsimp only
    rw [hany]
    simp [hfrom, hto]
  rw [hresEq]
  let g0 : Game :=
    { g with
      currentBatch := some (bid, bc?.orElse (fun _ => some cause))
      openBatchSuppressInteractive := false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }
  have hw := withBatchCoreReturn_openBatch_players g bid bc? hbatch (some cause)
    (fun st =>
      let (st1, lu) := st.emptyPlayerManaPools #[p] cause
      (st1.addTransferredMana #[] lu cause, lu)) false
  have hphase1 : g0.emptyPlayerManaPools #[p] cause =
      ((g0.record (GameEvent.manaEmptied g0.turnNumber p lost false (cause := some cause)))
        |>.logMsg s!"{g0.playerName p} loses all unspent mana", lost) :=
    Game.emptyPlayerManaPools_singleton_nonempty g0 p cause hlivP (g.players[p.idx]'hp) hfindP hnonEmpty
  have hplayersFinal :
      (g.withBatchCoreReturn (some cause) (fun st =>
        let (st1, lu) := st.emptyPlayerManaPools #[p] cause
        (st1.addTransferredMana #[] lu cause, lu))).1.players =
      (g.applyPlayerManaEvent (.manaEmptied p lost false none)).players := by
    rw [hw.1, hphase1]
    dsimp only
    rw [Game.addTransferredMana_empty_players, logMsg_preserves_players,
      record_openBatch_players_manaEmptied g0 bid (bc?.orElse (fun _ => some cause)) rfl p lost cause hnonEmpty]
    exact applyPlayerManaEvent_manaEmptied_nonempty_players_congr g0 g p lost rfl hnonEmpty
  refine ⟨?_, ?_, ?_⟩
  · rw [hw.2, hphase1]
  · refine ⟨by rw [hplayersFinal, applyPlayerManaEvent_players_size]; exact hp, ?_⟩
    simpa [hplayersFinal] using Game.applyPlayerManaEvent_manaEmptied_self_empties g p hp hnonEmpty
  · refine ⟨by rw [hplayersFinal, applyPlayerManaEvent_players_size]; exact hq, ?_⟩
    have hother := Game.applyPlayerManaEvent_manaEmptied_other_player_unchanged g p q lost false none hq (Ne.symm hnePQ)
    simpa [hplayersFinal] using congrArg Player.manaPool hother

/-- CR 106.13 multi-player overlap (e.g. `"Each player loses all unspent mana and
you add the mana lost this way"`): Phase 1 empties EVERY player in `#[p, q]`
before Phase 2 adds `lostP ++ lostQ` to `q`, so `p` ends empty and `q` receives
exactly `lostP ++ lostQ` with zero double-counting. -/
theorem Game.loseAndTransferUnspentMana_open_batch_overlap_two_players (g : Game)
    (bid : BatchId) (bc? : Option EventCause) (hbatch : g.currentBatch = some (bid, bc?))
    (p q : PlayerId) (cause : EventCause)
    (hp : p.idx < g.players.size) (hq : q.idx < g.players.size)
    (hnePQ : p.idx ≠ q.idx)
    (hlivP : g.stillInGame p = true) (hlivQ : g.stillInGame q = true)
    (hnonEmptyP : (g.players[p.idx]'hp).manaPool.isEmpty = false)
    (hnonEmptyQ : (g.players[q.idx]'hq).manaPool.isEmpty = false)
    (hapnap : Game.apnapLivingPlayers g #[p, q] = #[p, q]) :
    let lostP := (g.players[p.idx]'hp).manaPool.toUnits
    let lostQ := (g.players[q.idx]'hq).manaPool.toUnits
    let res := g.loseAndTransferUnspentMana #[p, q] #[q] cause
    res.2 = lostP ++ lostQ ∧
      (∃ hp' : p.idx < res.1.players.size, (res.1.players[p.idx]'hp').manaPool = ManaPool.empty) ∧
      (∃ hq' : q.idx < res.1.players.size,
        (res.1.players[q.idx]'hq').manaPool.units = lostP ++ lostQ) := by
  intro lostP lostQ res
  have hfindP : g.findPlayer? p = some (g.players[p.idx]'hp) := findPlayer?_of_lt g p hp
  have hto : Game.apnapLivingPlayers g #[q] = #[q] :=
    apnapLivingPlayers_singleton_living g q hlivQ
  have hany : (Game.apnapLivingPlayers g #[p, q]).any (fun r =>
      ((g.findPlayer? r).map (!·.manaPool.isEmpty)).getD false) = true := by
    simp [hapnap, hfindP, hnonEmptyP]
  have hresEq : res = g.withBatchCoreReturn (some cause) (fun st =>
      let (st1, lu) := st.emptyPlayerManaPools #[p, q] cause
      (st1.addTransferredMana #[q] lu cause, lu)) := by
    unfold res Game.loseAndTransferUnspentMana
    dsimp only
    rw [hany]
    simp [hapnap, hto]
  rw [hresEq]
  let g0 : Game :=
    { g with
      currentBatch := some (bid, bc?.orElse (fun _ => some cause))
      openBatchSuppressInteractive := false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }
  have hw := withBatchCoreReturn_openBatch_players g bid bc? hbatch (some cause)
    (fun st =>
      let (st1, lu) := st.emptyPlayerManaPools #[p, q] cause
      (st1.addTransferredMana #[q] lu cause, lu)) false
  let g1rec := g0.record (GameEvent.manaEmptied g0.turnNumber p lostP false (cause := some cause))
  let g1 := g1rec.logMsg s!"{g0.playerName p} loses all unspent mana"
  rcases record_openBatch_preserves_batch_manaEmptied g0 bid (bc?.orElse (fun _ => some cause)) rfl p lostP cause with ⟨bc1?, hbc1⟩
  have hg1Batch : g1.currentBatch = some (bid, bc1?) := by
    rw [logMsg_preserves_currentBatch]; exact hbc1
  have hneArrP : lostP ≠ #[] := by
    intro h; dsimp only [lostP, ManaPool.toUnits] at h; rw [ManaPool.isEmpty, h] at hnonEmptyP; cases hnonEmptyP
  have hplayers1 : g1.players = (g.applyPlayerManaEvent (.manaEmptied p lostP false none)).players := by
    rw [logMsg_preserves_players,
      record_openBatch_players_manaEmptied g0 bid (bc?.orElse (fun _ => some cause)) rfl p lostP cause hnonEmptyP]
    exact applyPlayerManaEvent_manaEmptied_nonempty_players_congr g0 g p lostP rfl hnonEmptyP
  have hg1FindQ : g1.findPlayer? q = some (g.players[q.idx]'hq) := by
    have hq1 : q.idx < g1.players.size := by
      rw [hplayers1, applyPlayerManaEvent_players_size]; exact hq
    rw [findPlayer?_of_lt g1 q hq1]
    have hother := Game.applyPlayerManaEvent_manaEmptied_other_player_unchanged g p q lostP false none hq (Ne.symm hnePQ)
    simpa [hplayers1] using congrArg some hother
  have hg1LivQ : g1.stillInGame q = true := by
    rw [logMsg_preserves_stillInGame,
      record_openBatch_manaEmptied_preserves_stillInGame g0 bid (bc?.orElse (fun _ => some cause)) rfl p q lostP cause hnonEmptyP]
    exact hlivQ
  let g2rec := g1.record (GameEvent.manaEmptied g1.turnNumber q lostQ false (cause := some cause))
  let g2 := g2rec.logMsg s!"{g1.playerName q} loses all unspent mana"
  have hphase1 : g0.emptyPlayerManaPools #[p, q] cause = (g2, lostP ++ lostQ) := by
    unfold Game.emptyPlayerManaPools
    rw [← Array.foldl_toList]
    change List.foldl _ (g0, #[]) [p, q] = (g2, lostP ++ lostQ)
    simp only [List.foldl_cons, List.foldl_nil]
    have hstepP : g0.stillInGame p = true := hlivP
    have hfindP0 : g0.findPlayer? p = some (g.players[p.idx]'hp) := hfindP
    simp only [hstepP, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfindP0,
      Option.map_some, Option.getD_some, hnonEmptyP, Array.empty_append]
    change (if (!g1.stillInGame q) = true then (g1, lostP)
      else
        let pool := ((g1.findPlayer? q).map (·.manaPool)).getD {}
        if pool.isEmpty = true then (g1, lostP)
        else
          let units := pool.toUnits
          let g' := (g1.record (GameEvent.manaEmptied g1.turnNumber q units false (cause := some cause)))
            |>.logMsg s!"{g1.playerName q} loses all unspent mana"
          (g', lostP ++ units)) = (g2, lostP ++ lostQ)
    simp [hg1LivQ, hg1FindQ, hnonEmptyQ, g2, g2rec, lostQ]
  rcases record_openBatch_preserves_batch_manaEmptied g1 bid bc1? hg1Batch q lostQ cause with ⟨bc2?, hbc2⟩
  have hg2Batch : g2.currentBatch = some (bid, bc2?) := by
    rw [logMsg_preserves_currentBatch]; exact hbc2
  have hg2LivQ : g2.stillInGame q = true := by
    rw [logMsg_preserves_stillInGame,
      record_openBatch_manaEmptied_preserves_stillInGame g1 bid bc1? hg1Batch q q lostQ cause hnonEmptyQ]
    exact hg1LivQ
  have hneBoth : (lostP ++ lostQ).isEmpty = false := by
    have hpPos : lostP.size > 0 := by
      cases hsz : lostP.size with
      | zero =>
        have : lostP = #[] := Array.eq_empty_of_size_eq_zero hsz
        exact absurd this hneArrP
      | succ k => omega
    have hszPos : (lostP ++ lostQ).size ≠ 0 := by
      rw [Array.size_append]; omega
    simp only [Array.isEmpty]
    exact beq_false_of_ne hszPos
  have hphase2 : g2.addTransferredMana #[q] (lostP ++ lostQ) cause =
      ((g2.record (GameEvent.manaAdded g2.turnNumber q (lostP ++ lostQ) (cause := some cause)))
        |>.logMsg s!"{g2.playerName q} adds the mana lost this way") :=
    Game.addTransferredMana_singleton_living g2 q (lostP ++ lostQ) cause hneBoth hg2LivQ
  let m1 := g.applyPlayerManaEvent (.manaEmptied p lostP false none)
  let m2 := m1.applyPlayerManaEvent (.manaEmptied q lostQ false none)
  let m3 := m2.applyPlayerManaEvent (.manaAdded q (lostP ++ lostQ))
  have hp1 : p.idx < m1.players.size := by rw [applyPlayerManaEvent_players_size]; exact hp
  have hq1 : q.idx < m1.players.size := by rw [applyPlayerManaEvent_players_size]; exact hq
  have hp2 : p.idx < m2.players.size := by rw [applyPlayerManaEvent_players_size]; exact hp1
  have hq2 : q.idx < m2.players.size := by rw [applyPlayerManaEvent_players_size]; exact hq1
  have hp3 : p.idx < m3.players.size := by rw [applyPlayerManaEvent_players_size]; exact hp2
  have hq3 : q.idx < m3.players.size := by rw [applyPlayerManaEvent_players_size]; exact hq2
  have hplayers2 : g2.players = m2.players := by
    rw [logMsg_preserves_players,
      record_openBatch_players_manaEmptied g1 bid bc1? hg1Batch q lostQ cause hnonEmptyQ]
    exact applyPlayerManaEvent_manaEmptied_nonempty_players_congr g1 m1 q lostQ hplayers1 hnonEmptyQ
  have hplayersFinal :
      (g.withBatchCoreReturn (some cause) (fun st =>
        let (st1, lu) := st.emptyPlayerManaPools #[p, q] cause
        (st1.addTransferredMana #[q] lu cause, lu))).1.players = m3.players := by
    rw [hw.1, hphase1]
    dsimp only
    rw [hphase2, logMsg_preserves_players,
      record_openBatch_players_manaAdded g2 bid bc2? hg2Batch q (lostP ++ lostQ) cause]
    exact applyPlayerManaEvent_manaAdded_players_congr g2 m2 q (lostP ++ lostQ) hplayers2
  have hm1P : (m1.players[p.idx]'hp1).manaPool = ManaPool.empty :=
    Game.applyPlayerManaEvent_manaEmptied_self_empties g p hp hnonEmptyP
  have hm1Q : m1.players[q.idx]'hq1 = g.players[q.idx]'hq :=
    Game.applyPlayerManaEvent_manaEmptied_other_player_unchanged g p q lostP false none hq (Ne.symm hnePQ)
  have hm2P : (m2.players[p.idx]'hp2).manaPool = ManaPool.empty := by
    have h := Game.applyPlayerManaEvent_manaEmptied_other_player_unchanged m1 q p lostQ false none hp1 hnePQ
    exact (congrArg Player.manaPool h).trans hm1P
  have hm2Q : (m2.players[q.idx]'hq2).manaPool = ManaPool.empty := by
    have hqNe1 : (m1.players[q.idx]'hq1).manaPool.isEmpty = false := by
      rw [hm1Q]; exact hnonEmptyQ
    have hEqLostQ : (m1.players[q.idx]'hq1).manaPool.toUnits = lostQ := by
      rw [hm1Q]
    have h := Game.applyPlayerManaEvent_manaEmptied_self_empties m1 q hq1 hqNe1
    simpa [m2, hEqLostQ] using h
  have hm3P : (m3.players[p.idx]'hp3).manaPool = ManaPool.empty := by
    have h := Game.applyPlayerManaEvent_manaAdded_other_player_unchanged m2 q p (lostP ++ lostQ) hp2 hnePQ
    exact (congrArg Player.manaPool h).trans hm2P
  have hm3Q : (m3.players[q.idx]'hq3).manaPool.units = lostP ++ lostQ := by
    have h := Game.applyPlayerManaEvent_manaAdded_appends_verbatim m2 q (lostP ++ lostQ) hq2
    calc (m3.players[q.idx]'hq3).manaPool.units
        = (m2.players[q.idx]'hq2).manaPool.units ++ (lostP ++ lostQ) := h
      _ = ManaPool.empty.units ++ (lostP ++ lostQ) := by rw [hm2Q]
      _ = lostP ++ lostQ := by simp [ManaPool.empty]
  refine ⟨?_, ?_, ?_⟩
  · rw [hw.2, hphase1]
  · refine ⟨by rw [hplayersFinal]; exact hp3, ?_⟩
    simpa [hplayersFinal] using hm3P
  · refine ⟨by rw [hplayersFinal]; exact hq3, ?_⟩
    simpa [hplayersFinal] using hm3Q

/-! ### 5. Interpreter, Trigger Matching & Cross-Turn Producer-Ability Guard -/

/-- When no living player evaluated by `whoExpr` has unspent mana, `execPlayer`
for `.emptyManaPool whoExpr transferTo?` leaves `g` completely unchanged. -/
theorem Game.execPlayer_emptyManaPool_transfer_no_mana (g : Game) (ctx : InterpCtx)
    (whoExpr : PlayerExpr) (transferTo? : Option PlayerExpr)
    (hnone :
      let env := interpEnv g ctx
      let livingFrom := Game.apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
      (Game.apnapLivingPlayers g livingFrom).any (fun p =>
        ((g.findPlayer? p).map (!·.manaPool.isEmpty)).getD false) = false) :
    let env := interpEnv g ctx
    let livingFrom := Game.apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    g.execPlayer ctx (.emptyManaPool whoExpr transferTo?) =
      (g, some { players := livingFrom, succeeded := !livingFrom.isEmpty }, #[]) := by
  rw [Game.execPlayer_emptyManaPool]
  dsimp only
  rw [Game.loseAndTransferUnspentMana_no_mana_eq_self _ _ _ _ hnone]

private theorem matchTriggerPlayerFilter_any_eq_stillInGame
    (post : Game) (src : GameObject) (srcCtrl q : PlayerId) :
    post.matchTriggerPlayerFilter src srcCtrl .any q none none = post.stillInGame q := by
  unfold Game.matchTriggerPlayerFilter Game.matchStaticPlayerFilterL5 Game.matchStaticPlayerFilterCore
  simp [EvalExpr.matchesPlayerFilterWith, EvalExpr.matchesPlayerFilterFuel,
    EvalExpr.defaultEvalFuel, EvalExpr.matchesPlayerRelation,
    EvalExpr.evalPlayerPredFuel, EvalExpr.evalPlayerPredLeaf,
    EvalExpr.boardState, Game.staticEvalEnv, PlayerFilter.any]

/-- CR 106.13 / CR 603.2: A non-empty `PlayerEvent.manaAdded q lostUnits` event
recorded by lost-mana transfer matches `TriggerPattern.playerAction .any .manaAdded`
for living `q`. -/
theorem Game.matchStepAndMiscPattern_manaAdded_transfer_hit
    (pre : GameSnapshot) (post : Game) (src : GameObject) (srcCtrl q : PlayerId)
    (lostUnits : Array ManaUnit) (cause : EventCause) (b? : Option BatchId)
    (hne : lostUnits.isEmpty = false)
    (hliv : post.stillInGame q = true) :
    let ev : GameEvent := .rules post.turnNumber (.player (.manaAdded q lostUnits)) cause b?
    matchStepAndMiscPattern pre post #[ev] src srcCtrl
      (.playerAction .any .manaAdded false false) =
      #[{ eventIdx := 0, causeController := some q, groupPlayer? := some q }] := by
  intro ev
  have hflt : post.matchTriggerPlayerFilter src srcCtrl .any q none none = true := by
    rw [matchTriggerPlayerFilter_any_eq_stillInGame, hliv]
  have hneArr : lostUnits ≠ #[] := by
    intro h; simp [h] at hne
  simp [matchStepAndMiscPattern, ev, GameEvent.change, hneArr, hflt]

/-- CR 106.13 / CR 603.2: An empty `PlayerEvent.manaAdded q #[]` never matches
`TriggerPattern.playerAction who .manaAdded`. -/
theorem Game.matchStepAndMiscPattern_manaAdded_empty_none
    (pre : GameSnapshot) (post : Game) (src : GameObject) (srcCtrl q : PlayerId)
    (who : PlayerFilter) (duringYourTurn firstTime : Bool)
    (cause : EventCause) (b? : Option BatchId) :
    let ev : GameEvent := .rules post.turnNumber (.player (.manaAdded q #[])) cause b?
    matchStepAndMiscPattern pre post #[ev] src srcCtrl
      (.playerAction who .manaAdded duringYourTurn firstTime) = #[] := by
  intro ev
  simp [matchStepAndMiscPattern, ev, GameEvent.change]

/-- CR 106.13 / *Carpet of Flowers* guard: A `GameEvent.manaAdded` event caused
by a different one-shot source (`drainId ≠ sid`, e.g. *Drain Power* transferring
mana originally produced by `sid` on an earlier turn) does NOT satisfy
`EventHistoryPred.thisAbilityAddedManaThisTurn` for `sid`. -/
theorem EvalExpr.thisAbilityAddedManaThisTurn_transfer_other_source_false
    (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (sid drainId : ObjectId)
    (eid : EffectId) (ctrl recipient : PlayerId) (u : ManaUnit)
    (hboard : env.lookBackState? = none)
    (hsrc : env.sourceId = some sid)
    (hne : drainId ≠ sid)
    (hevs : g.events = #[GameEvent.manaAdded g.turnNumber recipient #[{ u with source := some sid }]
      (cause := some (.oneShotEffect (some eid) (some drainId) (some ctrl)))])
    (hlo : (g.turnEventRange g.turnNumber).1 = 0)
    (hhi : (g.turnEventRange g.turnNumber).2 = 1) :
    EvalExpr.evalEventHistoryWith ops g env .thisAbilityAddedManaThisTurn = false := by
  unfold EvalExpr.evalEventHistoryWith
  dsimp only
  have hst : EvalExpr.boardState g env = g := by
    simp [EvalExpr.boardState, hboard]
  rw [hst, hsrc, hlo, hhi, hevs]
  have hneq : (drainId == sid) = false := by
    cases drainId with | mk r1 =>
    cases sid with | mk r2 =>
    have hneRaw : r1 ≠ r2 := fun h => hne (congrArg ObjectId.mk h)
    change (r1 == r2) = false
    exact beq_false_of_ne hneRaw
  simp [GameEvent.foldTurnRange, GameEvent.manaAdded, EventCause.oneShotSourceId?, hneq]

/-! ### 6. Concrete End-to-End Non-Vacuity Witnesses -/

private def cr106_13RichUnits : Array ManaUnit :=
  #[
    { mana := .colored .blue, source := some ⟨10⟩, fromSnow := true },
    { mana := .colored .green, source := some ⟨11⟩,
      restriction := some (.onlyForSpells (.hasType .creature) #[.cantBeCountered]),
      riders := #[.gainsHaste, .entersWithPlusOneCounters 1] },
    { mana := .colored .red, source := some ⟨12⟩,
      fromTreasure := true, fromArtifact := true,
      sourceSubtypes := #[.treasure, .desert],
      keepUntilEndOfCombat := true },
    { mana := .colorless, source := some ⟨13⟩,
      fromLegendary := true, fromLifeLossAbility := true,
      keepUntilEndOfTurn := true }
  ]

private def cr106_13Game (ap : PlayerId) (m0 m1 m2 : ManaPool) : Game :=
  let p0 : Player := { id := ⟨0⟩, name := "Alice", manaPool := m0 }
  let p1 : Player := { id := ⟨1⟩, name := "Bob", manaPool := m1 }
  let p2 : Player := { id := ⟨2⟩, name := "Cara", manaPool := m2 }
  { players := #[p0, p1, p2]
    activePlayer := ap
    priority := ⟨0⟩
    turnNumber := 1
    step := .precombatMain
    currentBatch := some (⟨1⟩, none) }

private def cr106_13BaseGame : Game :=
  cr106_13Game ⟨0⟩
    { units := #[{ mana := .colored .white }] }
    { units := cr106_13RichUnits }
    { units := #[{ mana := .colored .black }] }

private def cr106_13BobActiveGame : Game :=
  cr106_13Game ⟨1⟩
    { units := #[{ mana := .colored .white }] }
    { units := cr106_13RichUnits }
    { units := #[{ mana := .colored .black }] }

/-- Concrete witness (two distinct players): transferring Bob's rich 4-unit pool
to Alice empties Bob's pool completely and appends all 4 `ManaUnit`s verbatim
(preserving every source, snow/treasure/artifact/legendary/subtype/life-loss
flag, spending restriction, spell rider, and retention flag) onto Alice's pool. -/
theorem Game.concrete_cr106_13_two_player_rich_transfer_witness :
    let cause : EventCause := .oneShotEffect (some ⟨1⟩) (some ⟨99⟩) (some ⟨0⟩)
    let res := cr106_13BaseGame.loseAndTransferUnspentMana #[⟨1⟩] #[⟨0⟩] cause
    res.2 = cr106_13RichUnits ∧
      (∃ hp1 : 1 < res.1.players.size, (res.1.players[1]'hp1).manaPool = ManaPool.empty) ∧
      (∃ hp0 : 0 < res.1.players.size,
        (res.1.players[0]'hp0).manaPool.units = #[{ mana := .colored .white }] ++ cr106_13RichUnits) :=
  Game.loseAndTransferUnspentMana_open_batch_two_players cr106_13BaseGame ⟨1⟩ none rfl
    ⟨1⟩ ⟨0⟩ (.oneShotEffect (some ⟨1⟩) (some ⟨99⟩) (some ⟨0⟩))
    (by decide) (by decide) (by decide) rfl rfl rfl

/-- Concrete witness (same player, CR 106.13 parenthetical): Bob loses all
unspent mana and Bob adds the mana lost this way — Bob's pool retains exact
`cr106_13RichUnits`. -/
theorem Game.concrete_cr106_13_same_player_transfer_witness :
    let cause : EventCause := .oneShotEffect (some ⟨1⟩) (some ⟨99⟩) (some ⟨1⟩)
    let res := cr106_13BaseGame.loseAndTransferUnspentMana #[⟨1⟩] #[⟨1⟩] cause
    res.2 = cr106_13RichUnits ∧
      ∃ hp1 : 1 < res.1.players.size,
        (res.1.players[1]'hp1).manaPool = { units := cr106_13RichUnits } :=
  Game.loseAndTransferUnspentMana_open_batch_same_player cr106_13BaseGame ⟨1⟩ none rfl
    ⟨1⟩ (.oneShotEffect (some ⟨1⟩) (some ⟨99⟩) (some ⟨1⟩))
    (by decide) rfl rfl

private theorem cr106_13_apnap_bob_active (m0 m1 m2 : ManaPool) :
    Game.apnapLivingPlayers (cr106_13Game ⟨1⟩ m0 m1 m2) #[⟨1⟩, ⟨0⟩] = #[⟨1⟩, ⟨0⟩] := by
  let g := cr106_13Game ⟨1⟩ m0 m1 m2
  have htm : ∀ p, g.teamMembers p = #[p] := by
    intro p
    by_cases hp : p.idx ≥ 3
    · simp [g, cr106_13Game, Game.teamMembers, hp]
    · simp [g, cr106_13Game, Game.teamMembers, hp]
  have hliv0 : g.stillInGame ⟨0⟩ = true := by
    simp [g, cr106_13Game, Game.stillInGame, Game.HasPlayer, Game.playerOf]
  have hliv1 : g.stillInGame ⟨1⟩ = true := by
    simp [g, cr106_13Game, Game.stillInGame, Game.HasPlayer, Game.playerOf]
  have hadd1 : Game.apnapAddTeam g #[⟨1⟩] #[] #[] = (#[⟨1⟩], #[⟨1⟩]) := by
    simp [g, cr106_13Game, Game.apnapAddTeam, Game.playerOf]
  have hadd2 : Game.apnapAddTeam g #[⟨2⟩] #[⟨1⟩] #[⟨1⟩] = (#[⟨1⟩, ⟨2⟩], #[⟨1⟩, ⟨2⟩]) := by
    simp [g, cr106_13Game, Game.apnapAddTeam, Game.playerOf]; decide
  have hadd0 : Game.apnapAddTeam g #[⟨0⟩] #[⟨1⟩, ⟨2⟩] #[⟨1⟩, ⟨2⟩] =
      (#[⟨1⟩, ⟨2⟩, ⟨0⟩], #[⟨1⟩, ⟨2⟩, ⟨0⟩]) := by
    simp [g, cr106_13Game, Game.apnapAddTeam, Game.playerOf]; decide
  have hloop : Game.apnapPlayers g = #[⟨1⟩, ⟨2⟩, ⟨0⟩] := by
    unfold Game.apnapPlayers
    have hpos : 0 < g.players.size := by show 0 < 3; omega
    have hsz : g.players.size = 3 := rfl
    have hc0 : (#[] : Array PlayerId).contains ⟨1⟩ = false := by simp
    have hc1 : (#[⟨1⟩] : Array PlayerId).contains ⟨2⟩ = false := by simp; decide
    have hc2 : (#[⟨1⟩, ⟨2⟩] : Array PlayerId).contains ⟨0⟩ = false := by simp; decide
    simp only [hpos, ↓reduceDIte, htm]
    change Game.apnapPlayersLoop g 1 hpos 0 #[] #[] = #[⟨1⟩, ⟨2⟩, ⟨0⟩]
    rw [Game.apnapPlayersLoop]
    simp only [hsz, show (0 : Nat) < 3 by omega, ↓reduceIte,
      show (1 + 0) % 3 = 1 from rfl, hc0, Bool.false_eq_true, htm, hadd1]
    rw [Game.apnapPlayersLoop]
    simp only [hsz, show (0 + 1 : Nat) < 3 by omega, ↓reduceIte,
      show (1 + (0 + 1)) % 3 = 2 from rfl, hc1, Bool.false_eq_true, htm, hadd2]
    rw [Game.apnapPlayersLoop]
    simp only [hsz, show (0 + 1 + 1 : Nat) < 3 by omega, ↓reduceIte,
      show (1 + (0 + 1 + 1)) % 3 = 0 from rfl, hc2, Bool.false_eq_true, htm, hadd0]
    rw [Game.apnapPlayersLoop]
    simp only [hsz, show ¬ (0 + 1 + 1 + 1 : Nat) < 3 by omega, ↓reduceIte]
  unfold Game.apnapLivingPlayers Game.apnapOrder
  rw [hloop]
  have hfilt : Array.filter g.stillInGame #[⟨1⟩, ⟨0⟩] = #[⟨1⟩, ⟨0⟩] := by
    simp [hliv0, hliv1]
  rw [hfilt]
  have hf1 : (#[⟨1⟩, ⟨0⟩] : Array PlayerId).contains ⟨1⟩ = true := by simp; decide
  have hf2 : (#[⟨1⟩, ⟨0⟩] : Array PlayerId).contains ⟨2⟩ = false := by simp; decide
  have hf0 : (#[⟨1⟩, ⟨0⟩] : Array PlayerId).contains ⟨0⟩ = true := by simp; decide
  simp [hf1, hf2, hf0]

/-- Concrete witness (overlapping multi-player APNAP transfer): `"Alice and Bob
lose all unspent mana and Alice adds the mana lost this way"` empties both in
Phase 1 before adding all 5 units to Alice in Phase 2 (zero double-counting). -/
theorem Game.concrete_cr106_13_overlap_apnap_no_double_count_witness :
    let cause : EventCause := .oneShotEffect (some ⟨1⟩) (some ⟨99⟩) (some ⟨0⟩)
    let res := cr106_13BobActiveGame.loseAndTransferUnspentMana #[⟨1⟩, ⟨0⟩] #[⟨0⟩] cause
    res.2 = cr106_13RichUnits ++ #[{ mana := .colored .white }] ∧
      (∃ hp1 : 1 < res.1.players.size, (res.1.players[1]'hp1).manaPool = ManaPool.empty) ∧
      (∃ hp0 : 0 < res.1.players.size,
        (res.1.players[0]'hp0).manaPool.units = cr106_13RichUnits ++ #[{ mana := .colored .white }]) :=
  Game.loseAndTransferUnspentMana_open_batch_overlap_two_players
    cr106_13BobActiveGame ⟨1⟩ none rfl
    ⟨1⟩ ⟨0⟩ (.oneShotEffect (some ⟨1⟩) (some ⟨99⟩) (some ⟨0⟩))
    (show (1 : Nat) < 3 by omega)
    (show (0 : Nat) < 3 by omega)
    (show (1 : Nat) ≠ 0 by omega)
    rfl rfl rfl rfl
    (cr106_13_apnap_bob_active _ _ _)

/-- Concrete witness (`Game.replayEvents` determinism): replaying the two
CR 106.13 events (`manaEmptied` then `manaAdded`) onto `cr106_13BaseGame`
reconstructs Bob's empty pool, Alice's verbatim received pool, and Cara's
untouched pool identically to `applyPlayerManaEvent`. -/
theorem Game.concrete_cr106_13_replay_determinism_witness :
    let cause : EventCause := .oneShotEffect (some ⟨1⟩) (some ⟨99⟩) (some ⟨0⟩)
    let evs : Array GameEvent := #[
      GameEvent.manaEmptied 1 ⟨1⟩ cr106_13RichUnits false (cause := some cause),
      GameEvent.manaAdded 1 ⟨0⟩ cr106_13RichUnits (cause := some cause)
    ]
    let replayed := Game.replayEvents evs cr106_13BaseGame
    let direct :=
      (cr106_13BaseGame.applyPlayerManaEvent (.manaEmptied ⟨1⟩ cr106_13RichUnits false none))
        |>.applyPlayerManaEvent (.manaAdded ⟨0⟩ cr106_13RichUnits)
    replayed.players = direct.players := by
  intro cause evs replayed direct
  simp only [replayed, direct, evs, Game.replayEvents, Game.replayEvent, Game.replayEventCore,
    GameEvent.manaEmptied, GameEvent.manaAdded, Game.applyChange, Game.pushEvent]
  rfl

end Mtg.Engine
