import Mtg.Engine.Card.AstTraverse
import Mtg.Engine.Card.Effect
import Mtg.Engine.Game.Layers.EvalExpr
import Mtg.Engine.Game.SacrificeDiscard
import Mtg.Engine.Game.ResolutionChoices.BoolAndObjects
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.CardAstExprTransform

/-!
# CR 700.8 Party Contracts (`Mtg.Engine.Proofs.RulesParty`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 700.8**
(*"Some cards refer to a player's party. A player's party consists of up to one
Cleric creature that player controls, up to one Rogue creature they control, up
to one Warrior creature they control, and up to one Wizard creature they
control."*), including **CR 700.8a–d**:

- **Card AST, `ExprFold`, `ExprTransform`, `AstFold`, `AstTransform`, & Layer-3 `HasTextChange` (CR 612.2 / 613.1c / 605.1a)**:
  - `hasFullParty_applyTextChanges_empty`, `partySize_applyTextChanges_empty`,
    `choosePartyThenSacrificeRest_applyTextChanges`,
    `choosePartyThenSacrificeRest_applyTextChanges_eachPlayer`,
    `ValueExpr.mentionsTarget_partySize_you`, `Instruction.movesToOrFromLibrary_choosePartyThenSacrificeRest`,
    `foldPlayerPred_hasFullParty`, `mapPlayerPred_hasFullParty`,
    `foldPlayerOp_choosePartyThenSacrificeRest`, `mapPlayerOp_choosePartyThenSacrificeRest`.
- **CR 700.8a–c Exact Bipartite-Matching DP Specification (`partyDpStep`, `partyDpOfRoles`, `partyDpMaxSize`, `partySizeOfRoles`)**:
  - `PartyRole`, `PartyRole.bit`, `roleSatisfies`, `maskPopcount`, `ReachableRoles`,
  - `partyDpStep_toNat_lt`, `partyDpStep_testBit_lt16`, `partyDpStep_false`,
    `partyDpStep_comm`, `partyDpStep_bit0`,
  - `partyDpOfRoles_toNat_lt`, `partyDpOfRoles_bit0`,
    `partyDpOfRoles_testBit_iff_reachable` (exact soundness & completeness of the 16-state DP),
  - `partyDpMaxSize_le_four`, `partyDpMaxSize_eq_four_iff_isFull`,
    `partyDpMaxSize_spec` (exact maximum popcount over all reachable masks),
  - `partySizeOfRoles_le_four`, `partySizeOfRoles_le_size`,
    `partySizeOfRoles_singleton_le_one` (CR 700.8b single-creature cap even for 4-role/Changeling creatures),
    `partySizeOfRoles_eq_max_reachable` (CR 700.8a–b optimal assignment),
    `partySizeOfRoles_push_ge`, `partySizeOfRoles_push_le_succ`,
    `partySizeOfRoles_empty`.
- **CR 700.8d Valid Party Selection (`rolesFormValidParty`, `Game.isValidPartySelection`, `Game.defaultPartySelection`)**:
  - `rolesFormValidParty_empty`, `rolesFormValidParty_false_of_size_gt_four`,
    `rolesFormValidParty_iff_reachable_full_length`,
    `rolesFormValidParty_false_of_nonparty_mem`,
  - `Game.isValidPartySelection_empty`, `Game.isValidPartySelection_size_le_four`,
    `Game.defaultPartySelection_size_le_four`, `Game.defaultPartySelection_valid`.
- **Runtime `Game`, `EvalExpr`, Layer 4, & CR 700.8d Resolution Contracts**:
  - `Game.partyRoleFlagsOf_noncreature`, `Game.permanentPartyRoles_offBattlefield`,
    `Game.permanentPartyRoles_noncreature`,
  - `Game.partySize_le_four`, `Game.partySize_le_battlefield_size`,
    `Game.hasFullParty_iff_partySize_eq_four`,
  - `EvalExpr.evalPlayerMetricSingleWith_partySize`,
    `EvalExpr.evalPlayerPredLeaf_hasFullParty`,
    `EvalExpr.evalPlayerPredLeaf_hasFullParty_iff_partySize_eq_four`,
  - `Game.matchPlayerFilterL4_hasFullParty_you`,
    `Game.matchPlayerFilterL4_not_hasFullParty_you`,
    `Game.matchPlayerFilterL4_partySize_you`,
    `Game.evalCondL4_hasFullParty_you`,
    `Game.evalCondL4_not_hasFullParty_you`,
    `Game.evalCondL4_partySize_you`,
  - `Game.stepChooseParty_empty`, `Game.answerChooseObjects_chooseParty_decline_ok`,
    `Game.answerChooseObjects_chooseParty_invalid_error`,
    `Game.answerChooseObjects_chooseParty_valid_ok`.
-/

namespace Mtg.Engine

/-! ### 1. Card AST, Fold/Transform, CR 605.1a, & Layer-3 `HasTextChange` (CR 612.2 / 613.1c) -/

/-- CR 612.2 / 613.1c: Empty Layer-3 text change leaves `PlayerPred.hasFullParty` unchanged. -/
theorem hasFullParty_applyTextChanges_empty :
    HasTextChange.applyTextChanges #[] PlayerPred.hasFullParty = .hasFullParty := rfl

/-- CR 612.2 / 613.1c: Empty Layer-3 text change leaves `ValueExpr.playerMetric .partySize .you` unchanged. -/
theorem partySize_applyTextChanges_empty :
    HasTextChange.applyTextChanges #[] (ValueExpr.playerMetric .partySize .you) =
      .playerMetric .partySize .you := rfl

/-- CR 612.2 / 613.1c: Layer-3 text changes propagate functorially into `who` of
`PlayerOp.choosePartyThenSacrificeRest`. -/
theorem choosePartyThenSacrificeRest_applyTextChanges (tcs : Array TextChange)
    (who : PlayerExpr) :
    HasTextChange.applyTextChanges tcs (PlayerOp.choosePartyThenSacrificeRest who) =
      .choosePartyThenSacrificeRest (HasTextChange.applyTextChanges tcs who) := by
  change (if tcs.isEmpty then PlayerOp.choosePartyThenSacrificeRest who
          else PlayerOp.choosePartyThenSacrificeRest (HasTextChange.applyTextChanges tcs who)) = _
  split
  · rename_i hemp
    have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs
    rfl
  · rfl

theorem choosePartyThenSacrificeRest_applyTextChanges_empty (who : PlayerExpr) :
    HasTextChange.applyTextChanges #[] (PlayerOp.choosePartyThenSacrificeRest who) =
      .choosePartyThenSacrificeRest who := rfl

/-- `ValueExpr.playerMetric .partySize .you` never references a target (CR 700.8a / 115.10a). -/
theorem ValueExpr.mentionsTarget_partySize_you :
    (ValueExpr.playerMetric .partySize .you).mentionsTarget = false :=
  ValueExpr.mentionsTarget_playerMetric_you .partySize

/-- CR 605.1a: `PlayerOp.choosePartyThenSacrificeRest` never moves cards to or from a library. -/
theorem Instruction.movesToOrFromLibrary_choosePartyThenSacrificeRest (who : PlayerExpr) :
    Instruction.movesToOrFromLibrary (.player (.choosePartyThenSacrificeRest who)) = false := by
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
  have hpe : Instruction.movesToOrFromLibraryFold.expr.foldPlayerExpr false who = false :=
    (ExprFold.foldPlayerExpr_rel hpres false who).symm
  unfold Instruction.movesToOrFromLibrary
  simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf, AstFold.foldPlayerOp]
  change Instruction.movesToOrFromLibraryFold.expr.foldPlayerExpr false who = false
  exact hpe

theorem foldPlayerPred_hasFullParty {α : Type} (f : ExprFold α) (acc : α) :
    f.foldPlayerPred acc .hasFullParty = acc := by
  rw [ExprFold.foldPlayerPred]
  · rfl
  all_goals intro; simp

theorem mapPlayerPred_hasFullParty (tr : ExprTransform) :
    tr.mapPlayerPred .hasFullParty = tr.onPlayerPred .hasFullParty := by
  rw [ExprTransform.mapPlayerPred]
  all_goals first | rfl | (intro; simp)

theorem foldPlayerOp_choosePartyThenSacrificeRest {α : Type} (f : AstFold α) (acc : α)
    (who : PlayerExpr) :
    f.foldPlayerOp acc (.choosePartyThenSacrificeRest who) = f.expr.foldPlayerExpr acc who := rfl

theorem mapPlayerOp_choosePartyThenSacrificeRest (tr : AstTransform) (who : PlayerExpr) :
    tr.mapPlayerOp (.choosePartyThenSacrificeRest who) =
      .choosePartyThenSacrificeRest (tr.expr.mapPlayerExpr who) := rfl

/-! ### 2. Exact Mathematical Specification of CR 700.8a–b Bipartite Matching DP -/

/-- The four CR 700.8 party roles. -/
inductive PartyRole where
  | cleric
  | rogue
  | warrior
  | wizard
deriving DecidableEq, Repr

/-- Bit position (0..3) of each party role in the 4-bit role-subset mask. -/
def PartyRole.bit : PartyRole → Nat
  | .cleric => 0
  | .rogue => 1
  | .warrior => 2
  | .wizard => 3

/-- Whether role tuple `(isCleric, isRogue, isWarrior, isWizard)` can fill `role`. -/
def roleSatisfies (r : Bool × Bool × Bool × Bool) : PartyRole → Bool
  | .cleric => r.1
  | .rogue => r.2.1
  | .warrior => r.2.2.1
  | .wizard => r.2.2.2

/-- Number of party roles (0..4) present in a 4-bit role-subset mask `m`. -/
def maskPopcount (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) +
  (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) +
  (if m.testBit 3 then 1 else 0)

theorem maskPopcount_le_four (m : Nat) : maskPopcount m ≤ 4 := by
  unfold maskPopcount
  split <;> split <;> split <;> split <;> omega

/-- Pure relational specification of CR 700.8a–b role-subset reachability:
`ReachableRoles roles m` holds iff distinct creatures from `roles` can be injectively
assigned to fill exactly the role subset encoded by bitmask `m` (with each creature filling
at most one role that it satisfies). -/
inductive ReachableRoles : List (Bool × Bool × Bool × Bool) → Nat → Prop where
  | nil : ReachableRoles [] 0
  | skip {r : Bool × Bool × Bool × Bool} {rs : List (Bool × Bool × Bool × Bool)} {m : Nat} :
      ReachableRoles rs m → ReachableRoles (r :: rs) m
  | assign {r : Bool × Bool × Bool × Bool} {rs : List (Bool × Bool × Bool × Bool)}
      {m : Nat} (role : PartyRole) :
      ReachableRoles rs m →
      roleSatisfies r role = true →
      m.testBit role.bit = false →
      ReachableRoles (r :: rs) (m ||| (1 <<< role.bit))

private theorem maskPopcount_or_bit_fin (m : Fin 16) (role : PartyRole) :
    m.val.testBit role.bit = false →
    maskPopcount (m.val ||| (1 <<< role.bit)) = maskPopcount m.val + 1 := by
  cases role <;> revert m <;> decide

private theorem maskPopcount_or_bit (m : Nat) (role : PartyRole) (hm : m < 16)
    (hzero : m.testBit role.bit = false) :
    maskPopcount (m ||| (1 <<< role.bit)) = maskPopcount m + 1 :=
  maskPopcount_or_bit_fin ⟨m, hm⟩ role hzero

theorem reachableRoles_lt16 {rs : List (Bool × Bool × Bool × Bool)} {m : Nat}
    (h : ReachableRoles rs m) : m < 16 := by
  induction h with
  | nil => decide
  | skip _ ih => exact ih
  | assign role _ _ _ ih =>
    have hbit : (1 <<< role.bit) < 16 := by cases role <;> decide
    exact Nat.or_lt_two_pow (n := 4) ih hbit

theorem reachableRoles_popcount_le_length {rs : List (Bool × Bool × Bool × Bool)} {m : Nat}
    (h : ReachableRoles rs m) : maskPopcount m ≤ rs.length := by
  induction h with
  | nil => decide
  | skip _ ih => simp; omega
  | assign role hprev _ hzero ih =>
    have hstep := maskPopcount_or_bit _ role (reachableRoles_lt16 hprev) hzero
    simp [hstep]
    omega

theorem reachableRoles_zero (rs : List (Bool × Bool × Bool × Bool)) :
    ReachableRoles rs 0 := by
  induction rs with
  | nil => exact .nil
  | cons _ _ ih => exact .skip ih

theorem reachableRoles_append_right {rs : List (Bool × Bool × Bool × Bool)}
    {r : Bool × Bool × Bool × Bool} {m : Nat} :
    ReachableRoles (rs ++ [r]) m ↔
      ReachableRoles rs m ∨
        ∃ (role : PartyRole) (m' : Nat),
          ReachableRoles rs m' ∧ roleSatisfies r role = true ∧
          m'.testBit role.bit = false ∧ m = (m' ||| (1 <<< role.bit)) := by
  induction rs generalizing m with
  | nil =>
    constructor
    · intro h
      cases h with
      | skip hnil =>
        cases hnil
        exact Or.inl .nil
      | assign role hnil hsat hzero =>
        cases hnil
        exact Or.inr ⟨role, 0, .nil, hsat, hzero, rfl⟩
    · intro h
      rcases h with hnil | ⟨role, m', hnil, hsat, hzero, rfl⟩
      · cases hnil
        exact .skip .nil
      · cases hnil
        exact .assign role .nil hsat hzero
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | skip htail =>
        rcases (ih.mp htail) with hxs | ⟨role, m', hxs, hsat, hzero, rfl⟩
        · exact Or.inl (.skip hxs)
        · exact Or.inr ⟨role, m', .skip hxs, hsat, hzero, rfl⟩
      | assign role1 htail hsat1 hzero1 =>
        rcases (ih.mp htail) with hxs | ⟨role2, m', hxs, hsat2, hzero2, hmeq⟩
        · exact Or.inl (.assign role1 hxs hsat1 hzero1)
        · subst hmeq
          have hne : role1 ≠ role2 := by
            intro heq
            subst heq
            have htb : (m' ||| (1 <<< role1.bit)).testBit role1.bit = true := by
              rw [Nat.testBit_or]
              have : (1 <<< role1.bit).testBit role1.bit = true := by cases role1 <;> decide
              simp [this]
            rw [htb] at hzero1
            cases hzero1
          have hzero1' : m'.testBit role1.bit = false := by
            rw [Nat.testBit_or] at hzero1
            exact (Bool.or_eq_false_iff.mp hzero1).1
          have hzero2' : (m' ||| (1 <<< role1.bit)).testBit role2.bit = false := by
            rw [Nat.testBit_or, hzero2]
            have hdisj : (1 <<< role1.bit).testBit role2.bit = false := by
              cases role1 <;> cases role2 <;> first | exact absurd rfl hne | decide
            simp [hdisj]
          have hor_comm : (m' ||| (1 <<< role2.bit)) ||| (1 <<< role1.bit) =
              (m' ||| (1 <<< role1.bit)) ||| (1 <<< role2.bit) := by
            rw [Nat.or_assoc, Nat.or_comm (1 <<< role2.bit), ← Nat.or_assoc]
          exact Or.inr ⟨role2, m' ||| (1 <<< role1.bit),
            .assign role1 hxs hsat1 hzero1', hsat2, hzero2', hor_comm⟩
    · intro h
      rcases h with hcons | ⟨role2, m', hcons, hsat2, hzero2, rfl⟩
      · cases hcons with
        | skip hxs => exact .skip (ih.mpr (Or.inl hxs))
        | assign role1 hxs hsat1 hzero1 => exact .assign role1 (ih.mpr (Or.inl hxs)) hsat1 hzero1
      · cases hcons with
        | skip hxs => exact .skip (ih.mpr (Or.inr ⟨role2, m', hxs, hsat2, hzero2, rfl⟩))
        | assign role1 hxs hsat1 hzero1 =>
          rename_i m0
          have hne : role1 ≠ role2 := by
            intro heq
            subst heq
            have htb : (m0 ||| (1 <<< role1.bit)).testBit role1.bit = true := by
              rw [Nat.testBit_or]
              have : (1 <<< role1.bit).testBit role1.bit = true := by cases role1 <;> decide
              simp [this]
            rw [htb] at hzero2
            cases hzero2
          have hzero2' : m0.testBit role2.bit = false := by
            rw [Nat.testBit_or] at hzero2
            exact (Bool.or_eq_false_iff.mp hzero2).1
          have hzero1' : (m0 ||| (1 <<< role2.bit)).testBit role1.bit = false := by
            rw [Nat.testBit_or, hzero1]
            have hdisj : (1 <<< role2.bit).testBit role1.bit = false := by
              cases role1 <;> cases role2 <;> first | exact absurd rfl hne | decide
            simp [hdisj]
          have hor_comm : (m0 ||| (1 <<< role1.bit)) ||| (1 <<< role2.bit) =
              (m0 ||| (1 <<< role2.bit)) ||| (1 <<< role1.bit) := by
            rw [Nat.or_assoc, Nat.or_comm (1 <<< role1.bit), ← Nat.or_assoc]
          rw [hor_comm]
          exact .assign role1 (ih.mpr (Or.inr ⟨role2, m0, hxs, hsat2, hzero2', rfl⟩)) hsat1 hzero1'

/-! ### 3. Bit-Level Soundness, Completeness, & Invariants of `partyDpStep` / `partyDpMaxSize` -/

private theorem uint32_toNat_shiftLeft_small (x : UInt32) (k : UInt32) (hk : k.toNat < 32) :
    (x <<< k).toNat = (x.toNat <<< k.toNat) % 2^32 := by
  have hmod : k.toNat % 32 = k.toNat := Nat.mod_eq_of_lt hk
  rw [UInt32.toNat_shiftLeft, hmod]

private theorem testBit_uint32_toNat_shiftLeft (x : UInt32) (k : UInt32) (m : Nat)
    (hk : k.toNat < 32) (hm : m < 32) :
    (x <<< k).toNat.testBit m = (decide (k.toNat ≤ m) && x.toNat.testBit (m - k.toNat)) := by
  rw [uint32_toNat_shiftLeft_small x k hk, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  simp [hm]

private theorem partyDpStep_branch_lt (dp mask shift : UInt32)
    (hbound : (mask.toNat <<< shift.toNat) < 65536) (hs : shift.toNat < 32) :
    ((dp &&& mask) <<< shift).toNat < 65536 := by
  rw [uint32_toNat_shiftLeft_small (dp &&& mask) shift hs]
  have hle : (dp &&& mask).toNat ≤ mask.toNat := by
    rw [UInt32.toNat_and]
    exact Nat.and_le_right
  have hsh : ((dp &&& mask).toNat <<< shift.toNat) ≤ (mask.toNat <<< shift.toNat) := by
    simp only [Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_right _ hle
  have hlt : ((dp &&& mask).toNat <<< shift.toNat) < 65536 := Nat.lt_of_le_of_lt hsh hbound
  have hlt32 : ((dp &&& mask).toNat <<< shift.toNat) < 2^32 := by omega
  rw [Nat.mod_eq_of_lt hlt32]
  exact hlt

/-- `partyDpStep` keeps all bits strictly within the low 16 bits (`< 65536`). -/
theorem partyDpStep_toNat_lt (dp : UInt32) (c rg w wz : Bool) (hdp : dp.toNat < 65536) :
    (Game.partyDpStep dp c rg w wz).toNat < 65536 := by
  unfold Game.partyDpStep
  have hor : ∀ a b : UInt32, a.toNat < 65536 → b.toNat < 65536 → (a ||| b).toNat < 65536 := by
    intro a b ha hb
    rw [UInt32.toNat_or]
    exact Nat.or_lt_two_pow (n := 16) ha hb
  have hc : (if c then (dp &&& 0x5555) <<< 1 else 0).toNat < 65536 := by
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]; decide
    · exact partyDpStep_branch_lt dp 0x5555 1 (by decide) (by decide)
  have hrg : (if rg then (dp &&& 0x3333) <<< 2 else 0).toNat < 65536 := by
    cases rg
    · simp only [Bool.false_eq_true, ↓reduceIte]; decide
    · exact partyDpStep_branch_lt dp 0x3333 2 (by decide) (by decide)
  have hw : (if w then (dp &&& 0x0F0F) <<< 4 else 0).toNat < 65536 := by
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte]; decide
    · exact partyDpStep_branch_lt dp 0x0F0F 4 (by decide) (by decide)
  have hwz : (if wz then (dp &&& 0x00FF) <<< 8 else 0).toNat < 65536 := by
    cases wz
    · simp only [Bool.false_eq_true, ↓reduceIte]; decide
    · exact partyDpStep_branch_lt dp 0x00FF 8 (by decide) (by decide)
  exact hor _ _ (hor _ _ (hor _ _ (hor _ _ hdp hc) hrg) hw) hwz

/-- A creature with none of the four party subtypes leaves the DP state unchanged. -/
theorem partyDpStep_false (dp : UInt32) :
    Game.partyDpStep dp false false false false = dp := by
  unfold Game.partyDpStep
  simp

/-- `partyDpStep` preserves bit 0 (the empty-party mask `0` is always reachable). -/
theorem partyDpStep_bit0 (dp : UInt32) (c rg w wz : Bool)
    (h0 : dp.toNat.testBit 0 = true) :
    (Game.partyDpStep dp c rg w wz).toNat.testBit 0 = true := by
  unfold Game.partyDpStep
  simp only [UInt32.toNat_or, Nat.testBit_or, h0, Bool.true_or]

private theorem shift_mask_bit_0 (m : Fin 16) :
    (decide (1 ≤ m.val) && (0x5555 : UInt32).toNat.testBit (m.val - 1)) = m.val.testBit 0 := by
  revert m; decide

private theorem shift_mask_bit_1 (m : Fin 16) :
    (decide (2 ≤ m.val) && (0x3333 : UInt32).toNat.testBit (m.val - 2)) = m.val.testBit 1 := by
  revert m; decide

private theorem shift_mask_bit_2 (m : Fin 16) :
    (decide (4 ≤ m.val) && (0x0F0F : UInt32).toNat.testBit (m.val - 4)) = m.val.testBit 2 := by
  revert m; decide

private theorem shift_mask_bit_3 (m : Fin 16) :
    (decide (8 ≤ m.val) && (0x00FF : UInt32).toNat.testBit (m.val - 8)) = m.val.testBit 3 := by
  revert m; decide

/-- Exact bit-level characterization of `partyDpStep` for every role-subset mask `m < 16`:
bit `m` is set after processing a creature with `(c, rg, w, wz)` iff `m` was already set or
some role `role` satisfied by the creature is present in `m` and `m` without `role` was set. -/
theorem partyDpStep_testBit_lt16 (dp : UInt32) (c rg w wz : Bool) (m : Nat) (hm : m < 16) :
    (Game.partyDpStep dp c rg w wz).toNat.testBit m =
      (dp.toNat.testBit m ||
       (c  && m.testBit 0 && dp.toNat.testBit (m - 1)) ||
       (rg && m.testBit 1 && dp.toNat.testBit (m - 2)) ||
       (w  && m.testBit 2 && dp.toNat.testBit (m - 4)) ||
       (wz && m.testBit 3 && dp.toNat.testBit (m - 8))) := by
  unfold Game.partyDpStep
  simp only [UInt32.toNat_or, Nat.testBit_or]
  have hm32 : m < 32 := by omega
  have hbranch : ∀ (b : Bool) (mask shift : UInt32) (bitIdx : Nat),
      shift.toNat < 32 →
      (decide (shift.toNat ≤ m) && mask.toNat.testBit (m - shift.toNat)) = m.testBit bitIdx →
      (if b then (dp &&& mask) <<< shift else 0).toNat.testBit m =
        (b && m.testBit bitIdx && dp.toNat.testBit (m - shift.toNat)) := by
    intro b mask shift bitIdx hsh hmask
    cases b
    · simp
    · simp only [ite_true, Bool.true_and,
        testBit_uint32_toNat_shiftLeft (dp &&& mask) shift m hsh hm32,
        UInt32.toNat_and, Nat.testBit_and]
      rw [Bool.and_comm (dp.toNat.testBit (m - shift.toNat)), ← Bool.and_assoc, hmask]
  rw [hbranch c 0x5555 1 0 (by decide) (shift_mask_bit_0 ⟨m, hm⟩),
      hbranch rg 0x3333 2 1 (by decide) (shift_mask_bit_1 ⟨m, hm⟩),
      hbranch w 0x0F0F 4 2 (by decide) (shift_mask_bit_2 ⟨m, hm⟩),
      hbranch wz 0x00FF 8 3 (by decide) (shift_mask_bit_3 ⟨m, hm⟩)]
  rfl

private theorem sub_bit_testBit_and_or_fin (m : Fin 16) (role : PartyRole) :
    m.val.testBit role.bit = true →
    (m.val - (1 <<< role.bit)).testBit role.bit = false ∧
      m.val = ((m.val - (1 <<< role.bit)) ||| (1 <<< role.bit)) := by
  cases role <;> revert m <;> decide

private theorem or_bit_testBit_and_sub_fin (m : Fin 16) (role : PartyRole) :
    m.val.testBit role.bit = false →
    (m.val ||| (1 <<< role.bit)).testBit role.bit = true ∧
      (m.val ||| (1 <<< role.bit)) - (1 <<< role.bit) = m.val := by
  cases role <;> revert m <;> decide

private theorem partyDpStep_testBit_iff_roles (dp : UInt32) (r : Bool × Bool × Bool × Bool)
    (m : Nat) (hm : m < 16) :
    (Game.partyDpStep dp r.1 r.2.1 r.2.2.1 r.2.2.2).toNat.testBit m = true ↔
      dp.toNat.testBit m = true ∨
        ∃ (role : PartyRole) (m' : Nat),
          m' < 16 ∧ dp.toNat.testBit m' = true ∧ roleSatisfies r role = true ∧
          m'.testBit role.bit = false ∧ m = (m' ||| (1 <<< role.bit)) := by
  rw [partyDpStep_testBit_lt16 dp r.1 r.2.1 r.2.2.1 r.2.2.2 m hm]
  constructor
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (((h0 | ⟨⟨hc, hm0⟩, hsub⟩) | ⟨⟨hrg, hm1⟩, hsub⟩) | ⟨⟨hw, hm2⟩, hsub⟩) | ⟨⟨hwz, hm3⟩, hsub⟩
    · exact Or.inl h0
    · have hfin := sub_bit_testBit_and_or_fin ⟨m, hm⟩ .cleric hm0
      exact Or.inr ⟨.cleric, m - 1, by omega, hsub, hc, hfin.1, hfin.2⟩
    · have hfin := sub_bit_testBit_and_or_fin ⟨m, hm⟩ .rogue hm1
      exact Or.inr ⟨.rogue, m - 2, by omega, hsub, hrg, hfin.1, hfin.2⟩
    · have hfin := sub_bit_testBit_and_or_fin ⟨m, hm⟩ .warrior hm2
      exact Or.inr ⟨.warrior, m - 4, by omega, hsub, hw, hfin.1, hfin.2⟩
    · have hfin := sub_bit_testBit_and_or_fin ⟨m, hm⟩ .wizard hm3
      exact Or.inr ⟨.wizard, m - 8, by omega, hsub, hwz, hfin.1, hfin.2⟩
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h0 | ⟨role, m', hm', hdp', hsat, hzero, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
    · have ⟨htb, hsub⟩ := or_bit_testBit_and_sub_fin ⟨m', hm'⟩ role hzero
      dsimp only [Fin.val_mk] at htb hsub
      cases role
      · dsimp only [PartyRole.bit] at htb hsub ⊢
        left; left; left; right
        exact ⟨⟨hsat, htb⟩, by rw [show (m' ||| 1 <<< 0) - 1 = (m' ||| 1 <<< 0) - 1 <<< 0 from rfl, hsub]; exact hdp'⟩
      · dsimp only [PartyRole.bit] at htb hsub ⊢
        left; left; right
        exact ⟨⟨hsat, htb⟩, by rw [show (m' ||| 1 <<< 1) - 2 = (m' ||| 1 <<< 1) - 1 <<< 1 from rfl, hsub]; exact hdp'⟩
      · dsimp only [PartyRole.bit] at htb hsub ⊢
        left; right
        exact ⟨⟨hsat, htb⟩, by rw [show (m' ||| 1 <<< 2) - 4 = (m' ||| 1 <<< 2) - 1 <<< 2 from rfl, hsub]; exact hdp'⟩
      · dsimp only [PartyRole.bit] at htb hsub ⊢
        right
        exact ⟨⟨hsat, htb⟩, by rw [show (m' ||| 1 <<< 3) - 8 = (m' ||| 1 <<< 3) - 1 <<< 3 from rfl, hsub]; exact hdp'⟩

/-- `partyDpOfRoles` preserves `< 65536`. -/
theorem partyDpOfRoles_toNat_lt (roles : Array (Bool × Bool × Bool × Bool)) :
    (Game.partyDpOfRoles roles).toNat < 65536 := by
  unfold Game.partyDpOfRoles
  rw [← Array.foldl_toList]
  have hgen : ∀ (l : List (Bool × Bool × Bool × Bool)) (dp : UInt32),
      dp.toNat < 65536 →
      (l.foldl (fun d r => Game.partyDpStep d r.1 r.2.1 r.2.2.1 r.2.2.2) dp).toNat < 65536 := by
    intro l
    induction l with
    | nil => intro dp h; exact h
    | cons x xs ih =>
      intro dp h
      exact ih _ (partyDpStep_toNat_lt dp x.1 x.2.1 x.2.2.1 x.2.2.2 h)
  exact hgen roles.toList 1 (by decide)

/-- `partyDpOfRoles` always has bit 0 set (empty party is always reachable). -/
theorem partyDpOfRoles_bit0 (roles : Array (Bool × Bool × Bool × Bool)) :
    (Game.partyDpOfRoles roles).toNat.testBit 0 = true := by
  unfold Game.partyDpOfRoles
  rw [← Array.foldl_toList]
  have hgen : ∀ (l : List (Bool × Bool × Bool × Bool)) (dp : UInt32),
      dp.toNat.testBit 0 = true →
      (l.foldl (fun d r => Game.partyDpStep d r.1 r.2.1 r.2.2.1 r.2.2.2) dp).toNat.testBit 0 = true := by
    intro l
    induction l with
    | nil => intro dp h; exact h
    | cons x xs ih =>
      intro dp h
      exact ih _ (partyDpStep_bit0 dp x.1 x.2.1 x.2.2.1 x.2.2.2 h)
  exact hgen roles.toList 1 (by decide)

private theorem list_snoc_induction {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) (l : List α) : P l := by
  have hrev : ∀ r : List α, P r.reverse := by
    intro r
    induction r with
    | nil => exact hnil
    | cons x xs ih =>
      rw [List.reverse_cons]
      exact hsnoc xs.reverse x ih
  have := hrev l.reverse
  rwa [List.reverse_reverse] at this

private theorem testBit_one_eq_zero (m : Fin 16) :
    (1 : UInt32).toNat.testBit m.val = true → m.val = 0 := by
  revert m; decide

/-- **Core CR 700.8a–b Soundness & Completeness Theorem**:
For any sequence `roles` of creatures' party-role tuples and any role-subset mask `m < 16`,
bit `m` of `Game.partyDpOfRoles roles` is set iff `ReachableRoles roles.toList m` holds
(i.e. distinct creatures from `roles` can be injectively assigned to fill exactly mask `m`). -/
theorem partyDpOfRoles_testBit_iff_reachable (roles : Array (Bool × Bool × Bool × Bool))
    (m : Nat) (hm : m < 16) :
    (Game.partyDpOfRoles roles).toNat.testBit m = true ↔ ReachableRoles roles.toList m := by
  unfold Game.partyDpOfRoles
  rw [← Array.foldl_toList]
  have hlist : ∀ (l : List (Bool × Bool × Bool × Bool)),
      ∀ (m : Nat), m < 16 →
      ((l.foldl (fun dp (c, rg, w, wz) => Game.partyDpStep dp c rg w wz) 1).toNat.testBit m = true ↔
        ReachableRoles l m) := by
    intro l
    refine list_snoc_induction
      (P := fun l => ∀ (m : Nat), m < 16 →
        ((l.foldl (fun dp (c, rg, w, wz) => Game.partyDpStep dp c rg w wz) 1).toNat.testBit m = true ↔
          ReachableRoles l m)) ?_ ?_ l
    · intro m hm
      simp only [List.foldl_nil]
      constructor
      · intro h
        have hzero : m = 0 := testBit_one_eq_zero ⟨m, hm⟩ h
        subst hzero
        exact .nil
      · intro h
        cases h
        decide
    · intro xs r ih m hm
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases r with ⟨c, rg, w, wz⟩
      rw [partyDpStep_testBit_iff_roles _ (c, rg, w, wz) m hm, reachableRoles_append_right]
      constructor
      · intro h
        rcases h with h1 | ⟨role, m', hm', htb, hsat, hzero, heq⟩
        · exact Or.inl ((ih m hm).mp h1)
        · exact Or.inr ⟨role, m', (ih m' hm').mp htb, hsat, hzero, heq⟩
      · intro h
        rcases h with h1 | ⟨role, m', hreach, hsat, hzero, heq⟩
        · exact Or.inl ((ih m hm).mpr h1)
        · have hm' : m' < 16 := reachableRoles_lt16 hreach
          exact Or.inr ⟨role, m', hm', (ih m' hm').mpr hreach, hsat, hzero, heq⟩
  exact hlist roles.toList m hm

private theorem uint32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.toNat_inj.mp h

/-- CR 700.8a–b: `partyDpStep` is commutative on valid 16-bit DP states (battlefield order never
affects party size). -/
theorem partyDpStep_comm (dp : UInt32) (r1 r2 : Bool × Bool × Bool × Bool)
    (hdp : dp.toNat < 65536) :
    Game.partyDpStep (Game.partyDpStep dp r1.1 r1.2.1 r1.2.2.1 r1.2.2.2)
      r2.1 r2.2.1 r2.2.2.1 r2.2.2.2 =
    Game.partyDpStep (Game.partyDpStep dp r2.1 r2.2.1 r2.2.2.1 r2.2.2.2)
      r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 := by
  have h1 := partyDpStep_toNat_lt _ r2.1 r2.2.1 r2.2.2.1 r2.2.2.2
    (partyDpStep_toNat_lt dp r1.1 r1.2.1 r1.2.2.1 r1.2.2.2 hdp)
  have h2 := partyDpStep_toNat_lt _ r1.1 r1.2.1 r1.2.2.1 r1.2.2.2
    (partyDpStep_toNat_lt dp r2.1 r2.2.1 r2.2.2.1 r2.2.2.2 hdp)
  apply uint32_eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < 16
  · apply Bool.eq_iff_iff.mpr
    rw [partyDpStep_testBit_iff_roles _ r2 m hm, partyDpStep_testBit_iff_roles _ r1 m hm,
        partyDpStep_testBit_iff_roles _ r1 m hm, partyDpStep_testBit_iff_roles _ r2 m hm]
    have swap_step : ∀ (a b : Bool × Bool × Bool × Bool),
        (dp.toNat.testBit m = true ∨
          ∃ (role : PartyRole) (m' : Nat),
            m' < 16 ∧ dp.toNat.testBit m' = true ∧ roleSatisfies a role = true ∧
            m'.testBit role.bit = false ∧ m = (m' ||| (1 <<< role.bit))) ∨
        (∃ (role : PartyRole) (m' : Nat),
          m' < 16 ∧
          (dp.toNat.testBit m' = true ∨
            ∃ (role2 : PartyRole) (m0 : Nat),
              m0 < 16 ∧ dp.toNat.testBit m0 = true ∧ roleSatisfies a role2 = true ∧
              m0.testBit role2.bit = false ∧ m' = (m0 ||| (1 <<< role2.bit))) ∧
          roleSatisfies b role = true ∧ m'.testBit role.bit = false ∧ m = (m' ||| (1 <<< role.bit))) →
        (dp.toNat.testBit m = true ∨
          ∃ (role : PartyRole) (m' : Nat),
            m' < 16 ∧ dp.toNat.testBit m' = true ∧ roleSatisfies b role = true ∧
            m'.testBit role.bit = false ∧ m = (m' ||| (1 <<< role.bit))) ∨
        (∃ (role : PartyRole) (m' : Nat),
          m' < 16 ∧
          (dp.toNat.testBit m' = true ∨
            ∃ (role2 : PartyRole) (m0 : Nat),
              m0 < 16 ∧ dp.toNat.testBit m0 = true ∧ roleSatisfies b role2 = true ∧
              m0.testBit role2.bit = false ∧ m' = (m0 ||| (1 <<< role2.bit))) ∧
          roleSatisfies a role = true ∧ m'.testBit role.bit = false ∧ m = (m' ||| (1 <<< role.bit))) := by
      intro a b h
      rcases h with (h0 | ⟨role, m', hm', htb', hsat, hzero, heq⟩) |
        ⟨role, m', hm', hprev, hsat, hzero, heq⟩
      · exact Or.inl (Or.inl h0)
      · exact Or.inr ⟨role, m', hm', Or.inl htb', hsat, hzero, heq⟩
      · rcases hprev with htb' | ⟨role2, m0, hm0, htb0, hsat2, hzero2, hm'eq⟩
        · exact Or.inl (Or.inr ⟨role, m', hm', htb', hsat, hzero, heq⟩)
        · subst hm'eq
          have hne : role2 ≠ role := by
            intro heq'
            subst heq'
            have htb := (or_bit_testBit_and_sub_fin ⟨m0, hm0⟩ role2 hzero2).1
            dsimp at htb
            rw [htb] at hzero
            cases hzero
          have hzero' : m0.testBit role.bit = false := by
            rw [Nat.testBit_or] at hzero
            exact (Bool.or_eq_false_iff.mp hzero).1
          have hzero2' : (m0 ||| (1 <<< role.bit)).testBit role2.bit = false := by
            rw [Nat.testBit_or, hzero2]
            have hdisj : (1 <<< role.bit).testBit role2.bit = false := by
              cases role <;> cases role2 <;> first | exact absurd rfl hne | decide
            simp [hdisj]
          have hm1 : (m0 ||| (1 <<< role.bit)) < 16 := by
            have hbit : (1 <<< role.bit) < 16 := by cases role <;> decide
            exact Nat.or_lt_two_pow (n := 4) hm0 hbit
          have hor_comm : (m0 ||| (1 <<< role2.bit)) ||| (1 <<< role.bit) =
              (m0 ||| (1 <<< role.bit)) ||| (1 <<< role2.bit) := by
            rw [Nat.or_assoc, Nat.or_comm (1 <<< role2.bit), ← Nat.or_assoc]
          exact Or.inr ⟨role2, m0 ||| (1 <<< role.bit), hm1,
            Or.inr ⟨role, m0, hm0, htb0, hsat, hzero', rfl⟩,
            hsat2, hzero2', heq.trans hor_comm⟩
    constructor
    · intro h
      have h' := swap_step r1 r2 (by
        rcases h with h1 | ⟨role, m', hm', htb', hsat, hzero, heq⟩
        · exact Or.inl h1
        · exact Or.inr ⟨role, m', hm', (partyDpStep_testBit_iff_roles dp r1 m' hm').mp htb', hsat, hzero, heq⟩)
      rcases h' with h1 | ⟨role, m', hm', hprev, hsat, hzero, heq⟩
      · exact Or.inl h1
      · exact Or.inr ⟨role, m', hm', (partyDpStep_testBit_iff_roles dp r2 m' hm').mpr hprev, hsat, hzero, heq⟩
    · intro h
      have h' := swap_step r2 r1 (by
        rcases h with h1 | ⟨role, m', hm', htb', hsat, hzero, heq⟩
        · exact Or.inl h1
        · exact Or.inr ⟨role, m', hm', (partyDpStep_testBit_iff_roles dp r2 m' hm').mp htb', hsat, hzero, heq⟩)
      rcases h' with h1 | ⟨role, m', hm', hprev, hsat, hzero, heq⟩
      · exact Or.inl h1
      · exact Or.inr ⟨role, m', hm', (partyDpStep_testBit_iff_roles dp r1 m' hm').mpr hprev, hsat, hzero, heq⟩
  · have hpow : 65536 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ m)
    have hzero1 : (Game.partyDpStep (Game.partyDpStep dp r1.1 r1.2.1 r1.2.2.1 r1.2.2.2)
        r2.1 r2.2.1 r2.2.2.1 r2.2.2.2).toNat.testBit m = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 hpow)
    have hzero2 : (Game.partyDpStep (Game.partyDpStep dp r2.1 r2.2.1 r2.2.2.1 r2.2.2.2)
        r1.1 r1.2.1 r1.2.2.1 r1.2.2.2).toNat.testBit m = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 hpow)
    rw [hzero1, hzero2]

/-- CR 700.8a: `partyDpMaxSize` is always bounded by `4`. -/
theorem partyDpMaxSize_le_four (dp : UInt32) : Game.partyDpMaxSize dp ≤ 4 := by
  unfold Game.partyDpMaxSize
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

/-- CR 700.8c: `partyDpMaxSize dp = 4` iff `partyDpIsFull dp = true`. -/
theorem partyDpMaxSize_eq_four_iff_isFull (dp : UInt32) :
    Game.partyDpMaxSize dp = 4 ↔ Game.partyDpIsFull dp = true := by
  unfold Game.partyDpMaxSize Game.partyDpIsFull
  split
  · rename_i h; simp [h]
  · rename_i h
    simp only [h, Bool.false_eq_true, iff_false]
    split
    · omega
    · split
      · omega
      · split <;> omega

private theorem uint32_and_ne_zero_iff_exists_bit (dp mask : UInt32) (hmask : mask.toNat < 65536) :
    ((dp &&& mask) != 0) = true ↔
      ∃ m : Nat, m < 16 ∧ dp.toNat.testBit m = true ∧ mask.toNat.testBit m = true := by
  constructor
  · intro hne
    have hpos : (dp &&& mask).toNat ≠ 0 := by
      intro hz
      have : (dp &&& mask) = 0 := uint32_eq_of_toNat_eq hz
      simp [this] at hne
    apply Classical.byContradiction
    intro hall
    apply hpos
    apply Nat.eq_of_testBit_eq
    intro m
    rw [Nat.zero_testBit, UInt32.toNat_and, Nat.testBit_and]
    by_cases hm : m < 16
    · cases htb : dp.toNat.testBit m
      · rfl
      · cases hmtb : mask.toNat.testBit m
        · rfl
        · exfalso; exact hall ⟨m, hm, htb, hmtb⟩
    · have hpow : 65536 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ m)
      have hmz : mask.toNat.testBit m = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmask hpow)
      simp [hmz]
  · rintro ⟨m, _, hdp, hm⟩
    have htb : (dp &&& mask).toNat.testBit m = true := by
      rw [UInt32.toNat_and, Nat.testBit_and, hdp, hm]; rfl
    have hne : (dp &&& mask) ≠ 0 := by
      intro hz
      rw [hz] at htb
      simp at htb
    exact bne_iff_ne.mpr hne

private theorem popcount_eq_4_iff_mask (m : Fin 16) :
    (0x8000 : UInt32).toNat.testBit m.val = true ↔ maskPopcount m.val = 4 := by
  revert m; decide

private theorem popcount_eq_3_iff_mask (m : Fin 16) :
    (0x6880 : UInt32).toNat.testBit m.val = true ↔ maskPopcount m.val = 3 := by
  revert m; decide

private theorem popcount_eq_2_iff_mask (m : Fin 16) :
    (0x1668 : UInt32).toNat.testBit m.val = true ↔ maskPopcount m.val = 2 := by
  revert m; decide

private theorem popcount_eq_1_iff_mask (m : Fin 16) :
    (0x0116 : UInt32).toNat.testBit m.val = true ↔ maskPopcount m.val = 1 := by
  revert m; decide

/-- Exact specification of `Game.partyDpMaxSize`: for any DP state with bit 0 set,
`partyDpMaxSize dp` equals the maximum `maskPopcount m` over all `m < 16` with bit `m` set in `dp`. -/
theorem partyDpMaxSize_spec (dp : UInt32) (h0 : dp.toNat.testBit 0 = true) :
    (∃ m : Nat, m < 16 ∧ dp.toNat.testBit m = true ∧ maskPopcount m = Game.partyDpMaxSize dp) ∧
    (∀ m : Nat, m < 16 → dp.toNat.testBit m = true → maskPopcount m ≤ Game.partyDpMaxSize dp) := by
  have no_pop4 : ((dp &&& 0x8000) != 0) ≠ true →
      ∀ m : Nat, m < 16 → dp.toNat.testBit m = true → maskPopcount m ≠ 4 := by
    intro hno m hm htb hpop
    exact hno ((uint32_and_ne_zero_iff_exists_bit dp 0x8000 (by decide)).mpr
      ⟨m, hm, htb, (popcount_eq_4_iff_mask ⟨m, hm⟩).mpr hpop⟩)
  have no_pop3 : ((dp &&& 0x6880) != 0) ≠ true →
      ∀ m : Nat, m < 16 → dp.toNat.testBit m = true → maskPopcount m ≠ 3 := by
    intro hno m hm htb hpop
    exact hno ((uint32_and_ne_zero_iff_exists_bit dp 0x6880 (by decide)).mpr
      ⟨m, hm, htb, (popcount_eq_3_iff_mask ⟨m, hm⟩).mpr hpop⟩)
  have no_pop2 : ((dp &&& 0x1668) != 0) ≠ true →
      ∀ m : Nat, m < 16 → dp.toNat.testBit m = true → maskPopcount m ≠ 2 := by
    intro hno m hm htb hpop
    exact hno ((uint32_and_ne_zero_iff_exists_bit dp 0x1668 (by decide)).mpr
      ⟨m, hm, htb, (popcount_eq_2_iff_mask ⟨m, hm⟩).mpr hpop⟩)
  have no_pop1 : ((dp &&& 0x0116) != 0) ≠ true →
      ∀ m : Nat, m < 16 → dp.toNat.testBit m = true → maskPopcount m ≠ 1 := by
    intro hno m hm htb hpop
    exact hno ((uint32_and_ne_zero_iff_exists_bit dp 0x0116 (by decide)).mpr
      ⟨m, hm, htb, (popcount_eq_1_iff_mask ⟨m, hm⟩).mpr hpop⟩)
  unfold Game.partyDpMaxSize
  split
  · rename_i h4
    rcases (uint32_and_ne_zero_iff_exists_bit dp 0x8000 (by decide)).mp h4 with ⟨m, hm, htb, hmask⟩
    exact ⟨⟨m, hm, htb, (popcount_eq_4_iff_mask ⟨m, hm⟩).mp hmask⟩,
      fun m' _ _ => maskPopcount_le_four m'⟩
  · rename_i h4
    split
    · rename_i h3
      rcases (uint32_and_ne_zero_iff_exists_bit dp 0x6880 (by decide)).mp h3 with ⟨m, hm, htb, hmask⟩
      refine ⟨⟨m, hm, htb, (popcount_eq_3_iff_mask ⟨m, hm⟩).mp hmask⟩, fun m' hm' htb' => ?_⟩
      have hle4 := maskPopcount_le_four m'
      have hne4 := no_pop4 h4 m' hm' htb'
      omega
    · rename_i h3
      split
      · rename_i h2
        rcases (uint32_and_ne_zero_iff_exists_bit dp 0x1668 (by decide)).mp h2 with ⟨m, hm, htb, hmask⟩
        refine ⟨⟨m, hm, htb, (popcount_eq_2_iff_mask ⟨m, hm⟩).mp hmask⟩, fun m' hm' htb' => ?_⟩
        have hle4 := maskPopcount_le_four m'
        have hne4 := no_pop4 h4 m' hm' htb'
        have hne3 := no_pop3 h3 m' hm' htb'
        omega
      · rename_i h2
        split
        · rename_i h1
          rcases (uint32_and_ne_zero_iff_exists_bit dp 0x0116 (by decide)).mp h1 with ⟨m, hm, htb, hmask⟩
          refine ⟨⟨m, hm, htb, (popcount_eq_1_iff_mask ⟨m, hm⟩).mp hmask⟩, fun m' hm' htb' => ?_⟩
          have hle4 := maskPopcount_le_four m'
          have hne4 := no_pop4 h4 m' hm' htb'
          have hne3 := no_pop3 h3 m' hm' htb'
          have hne2 := no_pop2 h2 m' hm' htb'
          omega
        · rename_i h1
          refine ⟨⟨0, by decide, h0, by decide⟩, fun m' hm' htb' => ?_⟩
          have hle4 := maskPopcount_le_four m'
          have hne4 := no_pop4 h4 m' hm' htb'
          have hne3 := no_pop3 h3 m' hm' htb'
          have hne2 := no_pop2 h2 m' hm' htb'
          have hne1 := no_pop1 h1 m' hm' htb'
          omega

/-- **CR 700.8a–b Exact Optimal Assignment Theorem**:
`Game.partySizeOfRoles roles` equals the exact maximum `maskPopcount m` over all role subsets
`m` reachable by assigning distinct creatures in `roles` to at most one party role each. -/
theorem partySizeOfRoles_eq_max_reachable (roles : Array (Bool × Bool × Bool × Bool)) :
    (∃ m : Nat, ReachableRoles roles.toList m ∧ maskPopcount m = Game.partySizeOfRoles roles) ∧
    (∀ m : Nat, ReachableRoles roles.toList m → maskPopcount m ≤ Game.partySizeOfRoles roles) := by
  have ⟨⟨m, hm, htb, hpop⟩, hmax⟩ := partyDpMaxSize_spec (Game.partyDpOfRoles roles) (partyDpOfRoles_bit0 roles)
  constructor
  · exact ⟨m, (partyDpOfRoles_testBit_iff_reachable roles m hm).mp htb, hpop⟩
  · intro m' hreach
    have hm' := reachableRoles_lt16 hreach
    exact hmax m' hm' ((partyDpOfRoles_testBit_iff_reachable roles m' hm').mpr hreach)

/-- CR 700.8a: `partySizeOfRoles` is always between `0` and `4`. -/
theorem partySizeOfRoles_le_four (roles : Array (Bool × Bool × Bool × Bool)) :
    Game.partySizeOfRoles roles ≤ 4 :=
  partyDpMaxSize_le_four _

/-- CR 700.8b: Each creature can fill at most one role, so `partySizeOfRoles roles ≤ roles.size`. -/
theorem partySizeOfRoles_le_size (roles : Array (Bool × Bool × Bool × Bool)) :
    Game.partySizeOfRoles roles ≤ roles.size := by
  rcases (partySizeOfRoles_eq_max_reachable roles).1 with ⟨m, hreach, hpop⟩
  have hle := reachableRoles_popcount_le_length hreach
  rw [hpop, Array.length_toList] at hle
  exact hle

/-- CR 700.8b: A single creature — even one with all four party types (e.g. Changeling,
*Tajuru Paragon*, *Burakos, Party Leader*) — contributes at most `1` to party size. -/
theorem partySizeOfRoles_singleton_le_one (r : Bool × Bool × Bool × Bool) :
    Game.partySizeOfRoles #[r] ≤ 1 :=
  partySizeOfRoles_le_size #[r]

theorem partySizeOfRoles_empty : Game.partySizeOfRoles #[] = 0 := by
  decide

/-- Adding a creature never decreases party size. -/
theorem partySizeOfRoles_push_ge (roles : Array (Bool × Bool × Bool × Bool))
    (r : Bool × Bool × Bool × Bool) :
    Game.partySizeOfRoles roles ≤ Game.partySizeOfRoles (roles.push r) := by
  rcases (partySizeOfRoles_eq_max_reachable roles).1 with ⟨m, hreach, hpop⟩
  have hreach' : ReachableRoles (roles.push r).toList m := by
    rw [Array.toList_push, reachableRoles_append_right]
    exact Or.inl hreach
  have hle := (partySizeOfRoles_eq_max_reachable (roles.push r)).2 m hreach'
  omega

/-- Adding a single creature increases party size by at most `1` (CR 700.8b). -/
theorem partySizeOfRoles_push_le_succ (roles : Array (Bool × Bool × Bool × Bool))
    (r : Bool × Bool × Bool × Bool) :
    Game.partySizeOfRoles (roles.push r) ≤ Game.partySizeOfRoles roles + 1 := by
  rcases (partySizeOfRoles_eq_max_reachable (roles.push r)).1 with ⟨m, hreach, hpop⟩
  rw [Array.toList_push, reachableRoles_append_right] at hreach
  rcases hreach with hprev | ⟨role, m', hprev, _, hzero, rfl⟩
  · have hle := (partySizeOfRoles_eq_max_reachable roles).2 m hprev
    omega
  · have hpopStep := maskPopcount_or_bit m' role (reachableRoles_lt16 hprev) hzero
    have hle := (partySizeOfRoles_eq_max_reachable roles).2 m' hprev
    omega

/-! ### 4. CR 700.8d Valid Party Selection Contracts (`rolesFormValidParty`, `isValidPartySelection`) -/

/-- CR 700.8d: Choosing 0 creatures ("up to one" of each role) is always a valid party. -/
theorem rolesFormValidParty_empty : Game.rolesFormValidParty #[] = true := by
  decide

/-- CR 700.8d: More than 4 creatures can never form a valid party. -/
theorem rolesFormValidParty_false_of_size_gt_four (roles : Array (Bool × Bool × Bool × Bool))
    (hgt : 4 < roles.size) : Game.rolesFormValidParty roles = false := by
  unfold Game.rolesFormValidParty
  have hnot : ¬ (roles.size ≤ 4) := by omega
  simp [hnot]

/-- **CR 700.8d Soundness & Completeness**: `rolesFormValidParty roles = true` iff all `roles.size`
creatures can simultaneously be assigned distinct party roles from `{Cleric, Rogue, Warrior, Wizard}`. -/
theorem rolesFormValidParty_iff_reachable_full_length (roles : Array (Bool × Bool × Bool × Bool)) :
    Game.rolesFormValidParty roles = true ↔
      ∃ m : Nat, ReachableRoles roles.toList m ∧ maskPopcount m = roles.size := by
  unfold Game.rolesFormValidParty
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨_, heq⟩
    rcases (partySizeOfRoles_eq_max_reachable roles).1 with ⟨m, hreach, hpop⟩
    exact ⟨m, hreach, hpop.trans heq⟩
  · rintro ⟨m, hreach, hpop⟩
    have hle4 : roles.size ≤ 4 := by
      rw [← hpop]
      exact maskPopcount_le_four m
    have hge := (partySizeOfRoles_eq_max_reachable roles).2 m hreach
    have hle := partySizeOfRoles_le_size roles
    exact ⟨hle4, by omega⟩

/-- CR 700.8d: A non-party creature (`(false, false, false, false)`) can never belong to a valid
party selection. -/
theorem rolesFormValidParty_false_of_nonparty_mem (roles : Array (Bool × Bool × Bool × Bool))
    (hmem : (false, false, false, false) ∈ roles.toList) :
    Game.rolesFormValidParty roles = false := by
  cases h : Game.rolesFormValidParty roles
  · rfl
  · rcases (rolesFormValidParty_iff_reachable_full_length roles).mp h with ⟨m, hreach, hpop⟩
    have hstrict : ∀ (l : List (Bool × Bool × Bool × Bool)) (m : Nat),
        (false, false, false, false) ∈ l → ReachableRoles l m → maskPopcount m < l.length := by
      intro l m hmem' hreach'
      induction hreach' with
      | nil => cases hmem'
      | @skip r rs m0 hr ih =>
        have hle := reachableRoles_popcount_le_length hr
        simp; omega
      | @assign r rs m0 role hr hsat hzero ih =>
        simp only [List.mem_cons] at hmem'
        rcases hmem' with rfl | htail
        · cases role <;> cases hsat
        · have hlt := ih htail
          have hstep := maskPopcount_or_bit m0 role (reachableRoles_lt16 hr) hzero
          simp [hstep]
          omega
    have hlt := hstrict roles.toList m hmem hreach
    rw [Array.length_toList] at hlt
    omega

/-- CR 700.8d: Choosing no creatures (`#[]`) is always a valid party selection for any player. -/
theorem Game.isValidPartySelection_empty (g : Game) (p : PlayerId) :
    g.isValidPartySelection p #[] = true := by
  unfold Game.isValidPartySelection
  have hdup : Game.isValidPartySelection.hasDup #[] 0 = false := by
    unfold Game.isValidPartySelection.hasDup
    simp
  simp [hdup, Game.rolesFormValidParty, Game.partySizeOfRoles, Game.partyDpOfRoles, Game.partyDpMaxSize]

/-- CR 700.8d: Any valid party selection has at most `4` creatures. -/
theorem Game.isValidPartySelection_size_le_four (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (h : g.isValidPartySelection p ids = true) : ids.size ≤ 4 := by
  unfold Game.isValidPartySelection at h
  by_cases hgt : ids.size > 4
  · simp [hgt] at h
  · omega

private theorem isValidPartySelection_hasDup_false (ids : Array ObjectId)
    (hpw : ∀ (i j : Nat) (hi : i < ids.size) (hj : j < ids.size), i < j → (ids[j] == ids[i]) = false) :
    Game.isValidPartySelection.hasDup ids 0 = false := by
  have hcheck : ∀ (i j : Nat) (hi : i < ids.size), i < j →
      Game.isValidPartySelection.hasDup.check ids ids[i] j = false := by
    intro i j hi hlt
    have hgo : ∀ (k : Nat) (j : Nat), ids.size - j ≤ k → i < j →
        Game.isValidPartySelection.hasDup.check ids ids[i] j = false := by
      intro k
      induction k with
      | zero =>
        intro j hle _
        unfold Game.isValidPartySelection.hasDup.check
        have hnj : ¬ j < ids.size := by omega
        simp [hnj]
      | succ k ih =>
        intro j hle hlt
        unfold Game.isValidPartySelection.hasDup.check
        by_cases hj : j < ids.size
        · simp only [hj, ↓reduceDIte, hpw i j hi hj hlt, Bool.false_eq_true, ↓reduceIte]
          exact ih (j + 1) (by omega) (by omega)
        · simp [hj]
    exact hgo (ids.size - j) j (Nat.le_refl _) hlt
  have hloop : ∀ (k : Nat) (i : Nat), ids.size - i ≤ k →
      Game.isValidPartySelection.hasDup ids i = false := by
    intro k
    induction k with
    | zero =>
      intro i hle
      unfold Game.isValidPartySelection.hasDup
      have hni : ¬ i < ids.size := by omega
      simp [hni]
    | succ k ih =>
      intro i hle
      unfold Game.isValidPartySelection.hasDup
      by_cases hi : i < ids.size
      · simp only [hi, ↓reduceDIte, hcheck i (i + 1) hi (Nat.lt_succ_self i),
          Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) (by omega)
      · simp [hi]
  exact hloop ids.size 0 (Nat.le_refl _)

private theorem array_contains_false_getElem (xs : Array ObjectId) (x : ObjectId)
    (h : xs.contains x = false) (i : Nat) (hi : i < xs.size) :
    (x == xs[i]) = false := by
  cases hcmp : (x == xs[i])
  · rfl
  · exfalso
    have hmem : xs[i] ∈ xs := Array.getElem_mem hi
    have hcont : xs.contains x = true := by
      rw [Array.contains_iff_exists_mem_beq]
      exact ⟨xs[i], hmem, hcmp⟩
    rw [hcont] at h
    cases h

/-- CR 700.8d: `Game.defaultPartySelection` always returns a valid party selection for `p`
(distinct phased-in party-eligible creatures controlled by `p`, at most 4, admitting an injective
role assignment). -/
theorem Game.defaultPartySelection_valid (g : Game) (p : PlayerId)
    (cands : Array ObjectId) :
    g.isValidPartySelection p (g.defaultPartySelection p cands) = true := by
  let roleStep (acc? : Option (Array (Bool × Bool × Bool × Bool))) (oid : ObjectId) :
      Option (Array (Bool × Bool × Bool × Bool)) :=
    acc?.bind fun acc =>
      match g.findObject? oid with
      | some o =>
        if o.isOnBattlefield && g.controllerOf o == some p && g.isCreature o then
          let r := g.permanentPartyRoles o
          if r.1 || r.2.1 || r.2.2.1 || r.2.2.2 then some (acc.push r) else none
        else none
      | none => none
  let Inv (kept : Array ObjectId) (dp : UInt32) : Prop :=
    kept.size ≤ 4 ∧
    (∀ (i j : Nat) (hi : i < kept.size) (hj : j < kept.size), i < j → (kept[j] == kept[i]) = false) ∧
    ∃ roles : Array (Bool × Bool × Bool × Bool),
      kept.foldl roleStep (some #[]) = some roles ∧
      roles.size = kept.size ∧
      Game.partyDpOfRoles roles = dp ∧
      Game.partyDpMaxSize dp = kept.size
  let stepFn (acc : Array ObjectId × UInt32) (oid : ObjectId) : Array ObjectId × UInt32 :=
    let (kept, dp) := acc
    if kept.size ≥ 4 || kept.contains oid then acc
    else
      match g.findObject? oid with
      | some o =>
        if o.isOnBattlefield && g.controllerOf o == some p && g.isCreature o then
          let (c, rg, w, wz) := g.permanentPartyRoles o
          if c || rg || w || wz then
            let nextDp := Game.partyDpStep dp c rg w wz
            if Game.partyDpMaxSize nextDp > kept.size then
              (kept.push oid, nextDp)
            else acc
          else acc
        else acc
      | none => acc
  have hstep : ∀ (acc : Array ObjectId × UInt32) (oid : ObjectId),
      Inv acc.1 acc.2 → Inv (stepFn acc oid).1 (stepFn acc oid).2 := by
    intro ⟨kept, dp⟩ oid ⟨hsz4, hpw, roles, hfold, hrsz, hdp, hmax⟩
    dsimp only [stepFn]
    by_cases hskip : (decide (kept.size ≥ 4) || kept.contains oid) = true
    · simp only [hskip, ↓reduceIte]
      exact ⟨hsz4, hpw, roles, hfold, hrsz, hdp, hmax⟩
    · have hskipF : (decide (kept.size ≥ 4) || kept.contains oid) = false :=
        Bool.eq_false_iff.mpr hskip
      simp only [hskipF, Bool.false_eq_true, ↓reduceIte]
      have hlt4 : kept.size < 4 := by
        have : ¬ (kept.size ≥ 4) := by
          intro hge
          apply hskip
          simp [hge]
        omega
      have hnotcont : kept.contains oid = false := by
        cases hc : kept.contains oid
        · rfl
        · exfalso; apply hskip; simp [hc]
      cases hfind : g.findObject? oid with
      | none => exact ⟨hsz4, hpw, roles, hfold, hrsz, hdp, hmax⟩
      | some o =>
        by_cases helig : (o.isOnBattlefield && g.controllerOf o == some p && g.isCreature o) = true
        · simp only [helig, ↓reduceIte]
          cases hroles : g.permanentPartyRoles o with
          | mk c rest =>
            cases rest with
            | mk rg rest2 =>
              cases rest2 with
              | mk w wz =>
                by_cases hany : (c || rg || w || wz) = true
                · simp only [hany, ↓reduceIte]
                  by_cases hgt : Game.partyDpMaxSize (Game.partyDpStep dp c rg w wz) > kept.size
                  · simp only [hgt, ↓reduceIte]
                    refine ⟨by simp; omega, ?_, roles.push (c, rg, w, wz), ?_, ?_, ?_, ?_⟩
                    · intro i j hi hj hij
                      rw [Array.size_push] at hi hj
                      by_cases hjlt : j < kept.size
                      · have hilt : i < kept.size := by omega
                        rw [Array.getElem_push_lt hilt, Array.getElem_push_lt hjlt]
                        exact hpw i j hilt hjlt hij
                      · have hjeq : j = kept.size := by omega
                        have hilt : i < kept.size := by omega
                        subst hjeq
                        rw [Array.getElem_push_eq, Array.getElem_push_lt hilt]
                        exact array_contains_false_getElem kept oid hnotcont i hilt
                    · rw [Array.foldl_push, hfold]
                      simp only [roleStep, Option.bind_some, hfind, helig, hroles, hany, ↓reduceIte]
                    · simp [hrsz]
                    · unfold Game.partyDpOfRoles
                      rw [Array.foldl_push]
                      exact congrArg (fun d => Game.partyDpStep d c rg w wz) hdp
                    · have hle_succ : Game.partyDpMaxSize (Game.partyDpStep dp c rg w wz) ≤ kept.size + 1 := by
                        have hdp_eq : Game.partyDpOfRoles (roles.push (c, rg, w, wz)) =
                            Game.partyDpStep dp c rg w wz := by
                          unfold Game.partyDpOfRoles
                          rw [Array.foldl_push]
                          exact congrArg (fun d => Game.partyDpStep d c rg w wz) hdp
                        have hpush := partySizeOfRoles_push_le_succ roles (c, rg, w, wz)
                        unfold Game.partySizeOfRoles at hpush
                        rw [hdp_eq, hdp, hmax] at hpush
                        exact hpush
                      simp; omega
                  · simp only [hgt, ↓reduceIte]
                    exact ⟨hsz4, hpw, roles, hfold, hrsz, hdp, hmax⟩
                · simp only [hany]
                  exact ⟨hsz4, hpw, roles, hfold, hrsz, hdp, hmax⟩
        · simp only [helig]
          exact ⟨hsz4, hpw, roles, hfold, hrsz, hdp, hmax⟩
  have hfoldInv : ∀ (l : List ObjectId) (acc : Array ObjectId × UInt32),
      Inv acc.1 acc.2 → Inv (l.foldl stepFn acc).1 (l.foldl stepFn acc).2 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h
      exact ih (stepFn acc x) (hstep acc x h)
  have hinit : Inv #[] 1 := by
    refine ⟨by decide, fun _ _ hi => by simp at hi, #[], rfl, rfl, rfl, by decide⟩
  have hfinal : Inv (g.defaultPartySelection p cands)
      (cands.foldl stepFn (#[], 1)).2 := by
    have := hfoldInv cands.toList (#[], 1) hinit
    rw [Array.foldl_toList] at this
    exact this
  rcases hfinal with ⟨hsz4, hpw, roles, hfold, hrsz, hdp, hmax⟩
  unfold Game.isValidPartySelection
  have hng4 : ¬ ((g.defaultPartySelection p cands).size > 4) := by omega
  have hnodup := isValidPartySelection_hasDup_false (g.defaultPartySelection p cands) hpw
  simp only [hng4, hnodup, ↓reduceIte]
  change (match (g.defaultPartySelection p cands).foldl roleStep (some #[]) with
    | some rs => Game.rolesFormValidParty rs
    | none => false) = true
  rw [hfold]
  dsimp only
  unfold Game.rolesFormValidParty Game.partySizeOfRoles
  rw [hdp, hmax, hrsz]
  simp [hsz4]

/-- CR 700.8d: `Game.defaultPartySelection` always selects at most `4` creatures. -/
theorem Game.defaultPartySelection_size_le_four (g : Game) (p : PlayerId)
    (cands : Array ObjectId) :
    (g.defaultPartySelection p cands).size ≤ 4 :=
  Game.isValidPartySelection_size_le_four g p _ (Game.defaultPartySelection_valid g p cands)

/-! ### 5. Runtime `Game`, `EvalExpr`, Layer 4, & CR 700.8d Resolution Contracts -/

/-- CR 700.8: Non-creature objects contribute no party roles regardless of subtypes (e.g., Kindred
non-creature permanents). -/
theorem Game.partyRoleFlagsOf_noncreature (hasSub : CardSubtype → Bool) :
    Game.partyRoleFlagsOf false hasSub = (false, false, false, false) := rfl

/-- CR 700.8 / 110.1 / 702.26b: Off-battlefield and phased-out objects contribute no party roles. -/
theorem Game.permanentPartyRoles_offBattlefield (g : Game) (o : GameObject)
    (hoff : o.isOnBattlefield = false) :
    g.permanentPartyRoles o = (false, false, false, false) := by
  unfold Game.permanentPartyRoles
  simp [hoff]

/-- CR 700.8: Non-creature permanents contribute no party roles. -/
theorem Game.permanentPartyRoles_noncreature (g : Game) (o : GameObject)
    (hnc : g.isCreature o = false) :
    g.permanentPartyRoles o = (false, false, false, false) := by
  unfold Game.permanentPartyRoles Game.partyRoleFlagsOf
  simp [hnc]

/-- CR 700.8a: `Game.partySize g p` is always in `0..4`. -/
theorem Game.partySize_le_four (g : Game) (p : PlayerId) :
    g.partySize p ≤ 4 :=
  partyDpMaxSize_le_four _

/-- CR 700.8a–b: `Game.partySize g p` never exceeds the number of phased-in battlefield permanents. -/
theorem Game.partySize_le_battlefield_size (g : Game) (p : PlayerId) :
    g.partySize p ≤ g.battlefield.size := by
  unfold Game.partySize
  let f : UInt32 → GameObject → UInt32 := fun dp o =>
    if g.controllerOf o == some p then
      let (c, rg, w, wz) := g.permanentPartyRoles o
      if c || rg || w || wz then Game.partyDpStep dp c rg w wz else dp
    else dp
  have hstep_max : ∀ (dp : UInt32) (o : GameObject),
      dp.toNat.testBit 0 = true →
      (f dp o).toNat.testBit 0 = true ∧ Game.partyDpMaxSize (f dp o) ≤ Game.partyDpMaxSize dp + 1 := by
    intro dp o h0
    dsimp only [f]
    split
    · split
      · refine ⟨partyDpStep_bit0 dp _ _ _ _ h0, ?_⟩
        rcases (partyDpMaxSize_spec (Game.partyDpStep dp _ _ _ _)
          (partyDpStep_bit0 dp _ _ _ _ h0)).1 with ⟨m, hm, htb, hpop⟩
        rw [← hpop]
        rcases (partyDpStep_testBit_iff_roles dp (g.permanentPartyRoles o) m hm).mp htb with
          hprev | ⟨role, m', hm', htb', _, hzero, rfl⟩
        · have hle := (partyDpMaxSize_spec dp h0).2 m hm hprev
          omega
        · have hpopStep := maskPopcount_or_bit m' role hm' hzero
          have hle := (partyDpMaxSize_spec dp h0).2 m' hm' htb'
          omega
      · exact ⟨h0, Nat.le_succ _⟩
    · exact ⟨h0, Nat.le_succ _⟩
  rw [← Array.foldl_toList]
  have hgen : ∀ (l : List GameObject) (dp : UInt32),
      dp.toNat.testBit 0 = true →
      Game.partyDpMaxSize (l.foldl f dp) ≤ Game.partyDpMaxSize dp + l.length := by
    intro l
    induction l with
    | nil => intro dp _; simp
    | cons x xs ih =>
      intro dp h0
      simp only [List.foldl_cons, List.length_cons]
      have ⟨h0', hle'⟩ := hstep_max dp x h0
      have hrec := ih (f dp x) h0'
      omega
  have hres := hgen g.battlefield.toList 1 (by decide)
  have h1 : Game.partyDpMaxSize 1 = 0 := by decide
  rw [h1, Nat.zero_add, Array.length_toList] at hres
  exact hres

/-- CR 700.8c: A player has a full party iff there are four creatures in that player's party. -/
theorem Game.hasFullParty_iff_partySize_eq_four (g : Game) (p : PlayerId) :
    g.hasFullParty p = true ↔ g.partySize p = 4 := by
  unfold Game.hasFullParty
  exact beq_iff_eq

/-- CR 700.8a: Evaluating `PlayerMetric.partySize` for player `p` returns
`Int.ofNat ((boardState g env).partySize p)` independently of `CharacteristicOps`. -/
theorem EvalExpr.evalPlayerMetricSingleWith_partySize (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (p : PlayerId) :
    EvalExpr.evalPlayerMetricSingleWith ops g env .partySize p =
      Int.ofNat ((EvalExpr.boardState g env).partySize p) := rfl

/-- CR 700.8c: Evaluating `PlayerPred.hasFullParty` in `EvalExpr` equals `st.hasFullParty p`. -/
theorem EvalExpr.evalPlayerPredLeaf_hasFullParty (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (st : Game) (p : PlayerId) :
    EvalExpr.evalPlayerPredLeaf ops g env st p .hasFullParty = st.hasFullParty p := rfl

/-- CR 700.8c: `EvalExpr.evalPlayerPredLeaf ... .hasFullParty = true ↔ st.partySize p = 4`. -/
theorem EvalExpr.evalPlayerPredLeaf_hasFullParty_iff_partySize_eq_four
    (ops : EvalExpr.CharacteristicOps) (g : Game) (env : EvalEnv) (st : Game) (p : PlayerId) :
    EvalExpr.evalPlayerPredLeaf ops g env st p .hasFullParty = true ↔ st.partySize p = 4 :=
  Game.hasFullParty_iff_partySize_eq_four st p

private theorem playerId_beq_self (p : PlayerId) : (p == p) = true := by
  cases p with | mk idx => exact Nat.beq_refl idx

/-- CR 700.8a–b: `Game.partySizeBase` is always bounded above by 4. -/
theorem Game.partySizeBase_le_four (g : Game) (p : PlayerId)
    (curObj? : Option (ObjectId × (Array CardType × Array CardSubtype × Array Supertype)) := none) :
    g.partySizeBase p curObj? ≤ 4 := by
  unfold Game.partySizeBase
  exact partyDpMaxSize_le_four _

/-- CR 700.8a–b: `Game.partySizeFromRoleTable` is always bounded above by 4. -/
theorem Game.partySizeFromRoleTable_le_four
    (tbl : Array (ObjectId × PlayerId × (Bool × Bool × Bool × Bool)))
    (p : PlayerId)
    (curObj? : Option (ObjectId × (Array CardType × Array CardSubtype × Array Supertype)) := none) :
    Game.partySizeFromRoleTable tbl p curObj? ≤ 4 := by
  unfold Game.partySizeFromRoleTable
  exact partyDpMaxSize_le_four _

/-- CR 700.8a: An empty Layer-4 party-role table always produces party size 0. -/
theorem Game.partySizeFromRoleTable_empty (p : PlayerId)
    (curObj? : Option (ObjectId × (Array CardType × Array CardSubtype × Array Supertype)) := none) :
    Game.partySizeFromRoleTable #[] p curObj? = 0 := by
  unfold Game.partySizeFromRoleTable
  simp only [Array.foldl_empty]
  decide

/-- CR 700.8a–b: `Game.partySizeOfBoard` is always bounded above by 4. -/
theorem Game.partySizeOfBoard_le_four (state : Array Game.BoardL4Obj) (p : PlayerId)
    (curObj? : Option (ObjectId × (Array CardType × Array CardSubtype × Array Supertype)) := none) :
    Game.partySizeOfBoard state p curObj? ≤ 4 := by
  unfold Game.partySizeOfBoard
  exact partyDpMaxSize_le_four _

/-- CR 700.8a: An empty board-wide Layer-4 state always produces party size 0. -/
theorem Game.partySizeOfBoard_empty (p : PlayerId)
    (curObj? : Option (ObjectId × (Array CardType × Array CardSubtype × Array Supertype)) := none) :
    Game.partySizeOfBoard #[] p curObj? = 0 := by
  unfold Game.partySizeOfBoard
  simp only [Array.foldl_empty]
  decide

/-- CR 700.8a–b: `Game.partySizeL4` (using `evalLayer4Board` when party-gated Layer-4 statics
exist and a single peer Layer-4 pass otherwise) is always bounded above by 4. -/
theorem Game.partySizeL4_le_four (g : Game) (p : PlayerId)
    (curObj? : Option (ObjectId × (Array CardType × Array CardSubtype × Array Supertype)) := none) :
    g.partySizeL4 p curObj? ≤ 4 := by
  unfold Game.partySizeL4
  dsimp only
  split
  · exact Game.partySizeOfBoard_le_four _ p curObj?
  · exact Game.partySizeFromRoleTable_le_four _ p curObj?

/-- CR 700.8c: Parameterized Layer-4 player-filter matching on `.hasFullParty` evaluates
`partyOf srcCtrl == 4`. -/
theorem Game.matchPlayerFilterL4With_hasFullParty_you (g : Game) (partyOf : PlayerId → Nat)
    (srcCtrl : PlayerId) :
    g.matchPlayerFilterL4With partyOf srcCtrl { relation := .you, pred := .hasFullParty } srcCtrl =
      (partyOf srcCtrl == 4) := by
  unfold Game.matchPlayerFilterL4With
  simp [playerId_beq_self]

/-- CR 700.8c: Layer-4 player-filter matching on `.hasFullParty` evaluates `g.partySizeL4 srcCtrl == 4`. -/
theorem Game.matchPlayerFilterL4_hasFullParty_you (g : Game) (srcCtrl : PlayerId) :
    g.matchPlayerFilterL4 srcCtrl { relation := .you, pred := .hasFullParty } srcCtrl =
      (g.partySizeL4 srcCtrl == 4) := by
  unfold Game.matchPlayerFilterL4
  exact Game.matchPlayerFilterL4With_hasFullParty_you g (fun p => g.partySizeL4 p none) srcCtrl

/-- CR 700.8c: Layer-4 player-filter matching on `.not .hasFullParty` negates `.hasFullParty`. -/
theorem Game.matchPlayerFilterL4_not_hasFullParty_you (g : Game) (srcCtrl : PlayerId) :
    g.matchPlayerFilterL4 srcCtrl { relation := .you, pred := .not .hasFullParty } srcCtrl =
      !(g.matchPlayerFilterL4 srcCtrl { relation := .you, pred := .hasFullParty } srcCtrl) := by
  unfold Game.matchPlayerFilterL4 Game.matchPlayerFilterL4With
  simp [playerId_beq_self, bne]

/-- CR 700.8a: Layer-4 player-filter matching on `PlayerMetric.partySize` compares
`Int.ofNat (g.partySizeL4 srcCtrl)` against `n`. -/
theorem Game.matchPlayerFilterL4_partySize_you (g : Game) (srcCtrl : PlayerId) (n : Int) :
    g.matchPlayerFilterL4 srcCtrl
      { relation := .you, pred := .metric .partySize .ge (.const n) } srcCtrl =
      decide (Int.ofNat (g.partySizeL4 srcCtrl) ≥ n) := by
  unfold Game.matchPlayerFilterL4 Game.matchPlayerFilterL4With
  simp only [playerId_beq_self]
  rfl

/-- CR 700.8c: Parameterized Layer-4 condition evaluation on `.playerPred .you .hasFullParty`
checks `partyOf srcCtrl (some (o.id, cur)) == 4`. -/
theorem Game.evalCondL4With_hasFullParty_you (g : Game) (partyOf : Game.PartySizeOracle)
    (src : GameObject) (srcCtrl : PlayerId) (o : GameObject)
    (cur : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalCondL4With partyOf src srcCtrl o cur (.playerPred .you .hasFullParty) =
      (partyOf srcCtrl (some (o.id, cur)) == 4) := by
  unfold Game.evalCondL4With Game.evalCondL4AtomWith
  rfl

/-- CR 700.8a: Parameterized Layer-4 condition evaluation on
`.cmp .ge (.playerMetric .partySize .you) (.const n)` compares
`Int.ofNat (partyOf srcCtrl (some (o.id, cur)))` against `n`. -/
theorem Game.evalCondL4With_partySize_you (g : Game) (partyOf : Game.PartySizeOracle)
    (src : GameObject) (srcCtrl : PlayerId) (o : GameObject)
    (cur : Array CardType × Array CardSubtype × Array Supertype) (n : Int) :
    g.evalCondL4With partyOf src srcCtrl o cur (.cmp .ge (.playerMetric .partySize .you) (.const n)) =
      decide (Int.ofNat (partyOf srcCtrl (some (o.id, cur))) ≥ n) := by
  unfold Game.evalCondL4With Game.evalCondL4AtomWith
  rfl

/-- CR 700.8c: Layer-4 condition evaluation on `.playerPred .you .hasFullParty` checks
`g.partySizeL4 srcCtrl (some (o.id, cur)) == 4`. -/
theorem Game.evalCondL4_hasFullParty_you (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (o : GameObject) (cur : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalCondL4 src srcCtrl o cur (.playerPred .you .hasFullParty) =
      (g.partySizeL4 srcCtrl (some (o.id, cur)) == 4) :=
  Game.evalCondL4With_hasFullParty_you g (fun p cur? => g.partySizeL4 p cur?) src srcCtrl o cur

/-- CR 700.8c: Layer-4 condition evaluation on `.not (.playerPred .you .hasFullParty)` negates it. -/
theorem Game.evalCondL4_not_hasFullParty_you (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (o : GameObject) (cur : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalCondL4 src srcCtrl o cur (.not (.playerPred .you .hasFullParty)) =
      !(g.partySizeL4 srcCtrl (some (o.id, cur)) == 4) := by
  unfold Game.evalCondL4
  rw [Game.evalCondL4With]
  exact congrArg (!·) (Game.evalCondL4_hasFullParty_you g src srcCtrl o cur)

/-- CR 700.8a: Layer-4 condition evaluation on `.cmp .ge (.playerMetric .partySize .you) (.const n)`
compares `Int.ofNat (g.partySizeL4 srcCtrl (some (o.id, cur)))` against `n`. -/
theorem Game.evalCondL4_partySize_you (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (o : GameObject) (cur : Array CardType × Array CardSubtype × Array Supertype) (n : Int) :
    g.evalCondL4 src srcCtrl o cur (.cmp .ge (.playerMetric .partySize .you) (.const n)) =
      decide (Int.ofNat (g.partySizeL4 srcCtrl (some (o.id, cur))) ≥ n) :=
  Game.evalCondL4With_partySize_you g (fun p cur? => g.partySizeL4 p cur?) src srcCtrl o cur n

/-- CR 700.8d: `Game.stepChooseParty` with no affected or remaining players leaves the game unchanged. -/
theorem Game.stepChooseParty_empty (g : Game) (chosen : Array (PlayerId × Array ObjectId))
    (cause : EventCause) :
    g.stepChooseParty #[] #[] chosen cause = g := by
  unfold Game.stepChooseParty
  simp

end Mtg.Engine
