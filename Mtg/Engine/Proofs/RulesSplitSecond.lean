import Mtg.Engine.Game.Activation
import Mtg.Engine.Game.CastSpell
import Mtg.Engine.Proofs.RulesSplitSecondLayer6

/-!
# CR 702.61 Split Second Casting, Activation & Special-Action Proofs (`Mtg.Engine.Proofs.RulesSplitSecond`)

Re-exports `Mtg.Engine.Proofs.RulesSplitSecondLayer6` (AST, redundancy, keyword counters, and
CR 613.1f Layer 6) and proves CR 702.61a–b stack-only `Game.splitSecondOnStack`, spell-casting,
non-mana activation blocking, mana abilities, and special actions (`Game/Timing.lean`,
`Game/Activation.lean`, `Game/CastSpell.lean`).
-/

namespace Mtg.Engine
namespace Game

private theorem zone_beq_self_splitSecond (z : Zone) : (z == z) = true := by
  cases z with
  | battlefield | stack | exile | command | ante => rfl
  | library p | hand p | graveyard p | outside p =>
    cases p with
    | mk idx => exact beq_self_eq_true idx

private theorem ite_bool_false {α : Type} (a b : α) :
    (if false = true then a else b) = b := rfl

private theorem ite_bool_true {α : Type} (a b : α) :
    (if true = true then a else b) = a := rfl

private theorem except_ite_isOk_false {ε β : Type} (c : Bool) (t e : Except ε β)
    (ht : t.isOk = false) (he : e.isOk = false) :
    (if c = true then t else e).isOk = false := by
  cases c with
  | true => exact ht
  | false => exact he

private theorem except_ite_false_eq {α : Type} {c : Bool} (hc : c = false) {t e val : α}
    (he : e = val) :
    (if c = true then t else e) = val := by
  rw [hc]; exact he

private theorem except_ite_true_eq {α : Type} {c : Bool} (hc : c = true) {t e val : α}
    (ht : t = val) :
    (if c = true then t else e) = val := by
  rw [hc]; exact ht

private theorem except_ite_false_isOk {ε β : Type} {c : Bool} (hc : c = false) {t e : Except ε β}
    {b : Bool} (he : e.isOk = b) :
    (if c = true then t else e).isOk = b := by
  rw [hc]; exact he

private theorem except_ite_true_isOk {ε β : Type} {c : Bool} (hc : c = true) {t e : Except ε β}
    {b : Bool} (ht : t.isOk = b) :
    (if c = true then t else e).isOk = b := by
  rw [hc]; exact ht

private theorem except_throw_bind_isOk_false {ε α β : Type} (msg : ε) (k : α → Except ε β) :
    ((throw msg : Except ε α) >>= k).isOk = false := rfl

private theorem nonEmpty_of_getElem?_some {α : Type} {xs : Array α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : xs.isEmpty = false := by
  cases hemp : xs.isEmpty with
  | false => rfl
  | true =>
    have hsz : xs.size = 0 := by simpa [Array.isEmpty] using hemp
    have hnone : xs[i]? = none := Array.getElem?_eq_none (by omega)
    rw [hnone] at h
    exact nomatch h

/-! ### 5. CR 702.61a — Stack-Only Spell Detection (`Game.splitSecondOnStack`) -/

/-- CR 702.61a (exact characterization): `Game.splitSecondOnStack g = true` if and only if
there is a stack entry `e ∈ g.stack` whose live object `o` is a spell (`o.abilityEffect = none`
and `o.triggeredAbility = none`) with split second (`g.hasSplitSecond o = true`). -/
theorem splitSecondOnStack_iff (g : Game) :
    g.splitSecondOnStack = true ↔
      ∃ e ∈ g.stack, ∃ o,
        g.findObject? e.objectId = some o ∧
          o.abilityEffect = none ∧
          o.triggeredAbility = none ∧
          g.hasSplitSecond o = true := by
  unfold splitSecondOnStack
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨e, hmem, hcond⟩
    cases hfind : g.findObject? e.objectId with
    | none => simp [hfind] at hcond
    | some o =>
      simp only [hfind, Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
      exact ⟨e, Array.mem_toList_iff.mp hmem, o, hfind, hcond.1.1, hcond.1.2, hcond.2⟩
  · rintro ⟨e, hmem, o, hfind, hab, htrig, hss⟩
    refine ⟨e, Array.mem_toList_iff.mpr hmem, ?_⟩
    simp [hfind, hab, htrig, hss]

/-- CR 702.61a (sufficiency): Any spell on `g.stack` with `g.hasSplitSecond o = true` makes
`Game.splitSecondOnStack g = true`. -/
theorem splitSecondOnStack_of_spell (g : Game) (e : StackEntry) (o : GameObject)
    (hmem : e ∈ g.stack)
    (hfind : g.findObject? e.objectId = some o)
    (hab : o.abilityEffect = none)
    (htrig : o.triggeredAbility = none)
    (hss : g.hasSplitSecond o = true) :
    g.splitSecondOnStack = true :=
  (splitSecondOnStack_iff g).mpr ⟨e, hmem, o, hfind, hab, htrig, hss⟩

/-- CR 702.61a: Whenever `g.stack` is empty, `Game.splitSecondOnStack g = false` (split second
functions only while a spell with split second is on the stack, not in hand, library, graveyard,
exile, command, or on the battlefield). -/
theorem splitSecondOnStack_false_of_empty_stack (g : Game) (hemp : g.stack.isEmpty = true) :
    g.splitSecondOnStack = false := by
  have hsz : g.stack.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : g.stack = #[] := Array.eq_empty_of_size_eq_zero hsz
  unfold splitSecondOnStack
  rw [hnil]
  simp

/-- CR 702.61a: If `Game.splitSecondOnStack g = true`, then `g.stack` is non-empty. -/
theorem stack_not_empty_of_splitSecondOnStack (g : Game)
    (hss : g.splitSecondOnStack = true) :
    g.stack.isEmpty = false := by
  cases hemp : g.stack.isEmpty with
  | false => rfl
  | true =>
    exact absurd ((splitSecondOnStack_false_of_empty_stack g hemp) ▸ hss) Bool.noConfusion

/-- CR 702.61a: Stack entries that represent activated or triggered abilities (rather than
spells) never activate `Game.splitSecondOnStack`. -/
theorem splitSecondOnStack_false_of_all_abilities (g : Game)
    (h : ∀ e ∈ g.stack, ∀ o, g.findObject? e.objectId = some o →
      o.abilityEffect.isSome = true ∨ o.triggeredAbility.isSome = true) :
    g.splitSecondOnStack = false := by
  apply Bool.eq_false_iff.mpr
  intro hss
  rcases (splitSecondOnStack_iff g).mp hss with ⟨e, hmem, o, hfind, hab, htrig, _⟩
  rcases h e hmem o hfind with h1 | h2
  · rw [hab] at h1; exact Bool.noConfusion h1
  · rw [htrig] at h2; exact Bool.noConfusion h2

/-- CR 702.61a: If no object currently on `g.stack` has split second, then
`Game.splitSecondOnStack g = false`. -/
theorem splitSecondOnStack_false_of_no_splitSecond_on_stack (g : Game)
    (h : ∀ e ∈ g.stack, ∀ o, g.findObject? e.objectId = some o → g.hasSplitSecond o = false) :
    g.splitSecondOnStack = false := by
  apply Bool.eq_false_iff.mpr
  intro hss
  rcases (splitSecondOnStack_iff g).mp hss with ⟨e, hmem, o, hfind, _, _, hhas⟩
  exact Bool.noConfusion ((h e hmem o hfind).symm.trans hhas)

/-! ### 6. CR 702.61a — Blocking Spell Casting & Non-Mana Ability Activation -/

/-- CR 702.61a / 601.3: While a spell with split second is on the stack, `Game.canCastFrontFace`
rejects casting any spell. -/
theorem canCastFrontFace_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (hss : g.splitSecondOnStack = true) :
    g.canCastFrontFace p o = false := by
  unfold canCastFrontFace
  simp [hss]

/-- CR 702.61a / 601.3 / 702.37a: While a spell with split second is on the stack,
`Game.canCastMorphFaceDown` rejects casting a spell face down via Morph. -/
theorem canCastMorphFaceDown_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (hss : g.splitSecondOnStack = true) :
    g.canCastMorphFaceDown p o = false := by
  unfold canCastMorphFaceDown
  simp [hss]

/-- CR 702.61a / 601.3 / 702.162a: While a spell with split second is on the stack,
`Game.canCastMoreThanMeetsTheEye` rejects casting a spell converted via More Than Meets the Eye. -/
theorem canCastMoreThanMeetsTheEye_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (hss : g.splitSecondOnStack = true) :
    g.canCastMoreThanMeetsTheEye p o = false := by
  unfold canCastMoreThanMeetsTheEye
  dsimp only
  cases (g.playBaseCard o).otherFace with
  | none => rfl
  | some _ =>
    dsimp only
    split
    · rfl
    · simp [hss]

/-- CR 702.61a / 601.3: While a spell with split second is on the stack, `Game.canCast`
rejects casting any spell (front face, face-down Morph, or converted More Than Meets the Eye). -/
theorem canCast_false_of_splitSecondOnStack (g : Game) (p : PlayerId) (o : GameObject)
    (hss : g.splitSecondOnStack = true) :
    g.canCast p o = false := by
  unfold canCast
  rw [canCastFrontFace_false_of_splitSecondOnStack g p o hss,
    canCastMorphFaceDown_false_of_splitSecondOnStack g p o hss,
    canCastMoreThanMeetsTheEye_false_of_splitSecondOnStack g p o hss]
  rfl

/-- CR 702.61a / 712.8b: While a spell with split second is on the stack, `Game.canCastBackFace`
rejects casting the back face of a modal double-faced card. -/
theorem canCastBackFace_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (hss : g.splitSecondOnStack = true) :
    g.canCastBackFace p o = false := by
  unfold canCastBackFace
  cases g.modalBackFaceCardDef? o with
  | none => rfl
  | some backFace => exact canCastFrontFace_false_of_splitSecondOnStack g p _ hss

/-- CR 702.61a / 709.3a: While a spell with split second is on the stack,
`Game.canCastSplitRight` rejects casting the right half of a split card. -/
theorem canCastSplitRight_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (hss : g.splitSecondOnStack = true) :
    g.canCastSplitRight p o = false := by
  unfold canCastSplitRight
  cases (g.playBaseCard o).rightSplitCardDef? with
  | none => rfl
  | some rightFace => exact canCastFrontFace_false_of_splitSecondOnStack g p _ hss

/-- CR 702.61a / 702.102a: While a spell with split second is on the stack, `Game.canCastFused`
rejects casting a fused split card. -/
theorem canCastFused_false_of_splitSecondOnStack (g : Game) (p : PlayerId) (o : GameObject)
    (hss : g.splitSecondOnStack = true) :
    g.canCastFused p o = false := by
  unfold canCastFused
  split
  · rfl
  · cases fusedCardDef? (g.baseCard o) with
    | none => rfl
    | some fusedFace => exact canCastFrontFace_false_of_splitSecondOnStack g p _ hss

/-- CR 702.61a / 716.3: While a spell with split second is on the stack,
`Game.canCastAdventure` rejects casting an Adventure spell. -/
theorem canCastAdventure_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (hss : g.splitSecondOnStack = true) :
    g.canCastAdventure p o = false := by
  unfold canCastAdventure
  cases (g.playBaseCard o).adventure with
  | none => rfl
  | some adv => simp [hss]

/-- CR 702.61a / 601.2: When `p` has priority and is not prevented from casting spells this
turn, `Game.castSpell` fails with the CR 702.61a split second error whenever
`g.splitSecondOnStack = true`. -/
theorem castSpell_err_of_splitSecondOnStack (g : Game) (p : PlayerId) (id : ObjectId)
    (asAdventure : Bool := false) (sneakAttacker : Option ObjectId := none)
    (beamMeUpCreature : Option ObjectId := none) (asBackFace : Bool := false)
    (asSplitRight : Bool := false) (asFused : Bool := false)
    (hprio : g.hasPriority p = true)
    (hcan : g.cantCastSpellsThisTurn p = false)
    (hss : g.splitSecondOnStack = true) :
    g.castSpell p id asAdventure sneakAttacker beamMeUpCreature asBackFace asSplitRight
        asFused =
      .error "A spell with split second is on the stack (CR 702.61a)" := by
  delta castSpell; dsimp only
  apply except_ite_false_eq (by rw [hprio]; rfl)
  apply except_ite_false_eq hcan
  apply except_ite_true_eq hss
  rfl

/-- CR 702.61a / 601.2: While a spell with split second is on the stack, `Game.castSpell`
rejects casting any spell across all face/split/alternative-cast modes. -/
theorem castSpell_not_ok_of_splitSecondOnStack (g : Game) (p : PlayerId) (id : ObjectId)
    (asAdventure : Bool := false) (sneakAttacker : Option ObjectId := none)
    (beamMeUpCreature : Option ObjectId := none) (asBackFace : Bool := false)
    (asSplitRight : Bool := false) (asFused : Bool := false)
    (hss : g.splitSecondOnStack = true) :
    (g.castSpell p id asAdventure sneakAttacker beamMeUpCreature asBackFace asSplitRight
      asFused).isOk = false := by
  delta castSpell; dsimp only
  apply except_ite_isOk_false _ _ _ (except_throw_bind_isOk_false _ _)
  apply except_ite_isOk_false _ _ _ (except_throw_bind_isOk_false _ _)
  apply except_ite_true_isOk hss
  rfl

/-- CR 702.61a / 608.2g: While a spell with split second is on the stack,
`Game.mayCastFromLookedError` always returns an error (`isSome = true`), blocking mid-resolution
looked-card casting. -/
theorem mayCastFromLookedError_isSome_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (ids : Array ObjectId) (maxMv : Int) (id : ObjectId)
    (hss : g.splitSecondOnStack = true) :
    (g.mayCastFromLookedError p ids maxMv id).isSome = true := by
  cases hmem : ids.contains id with
  | false =>
    unfold mayCastFromLookedError
    simp only [hmem, Bool.not_false, ↓reduceIte, Option.isSome_some]
  | true =>
    cases hcant : g.cantCastSpellsThisTurn p with
    | true =>
      unfold mayCastFromLookedError
      simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcant, Option.isSome_some]
    | false =>
      cases hzone : g.cantCastFromZoneByRule p .library with
      | true =>
        unfold mayCastFromLookedError
        simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcant, hzone,
          Option.isSome_some]
      | false =>
        unfold mayCastFromLookedError
        simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcant, hzone, hss,
          Option.isSome_some]

/-- CR 702.61a / 608.2g: When `id` is among the looked cards and casting from library is not
otherwise blocked, `Game.mayCastFromLookedError` returns the CR 702.61a split second error
whenever `g.splitSecondOnStack = true`. -/
theorem mayCastFromLookedError_eq_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (ids : Array ObjectId) (maxMv : Int) (id : ObjectId)
    (hmem : ids.contains id = true)
    (hcan : g.cantCastSpellsThisTurn p = false)
    (hzone : g.cantCastFromZoneByRule p .library = false)
    (hss : g.splitSecondOnStack = true) :
    g.mayCastFromLookedError p ids maxMv id =
      some "A spell with split second is on the stack (CR 702.61a)" := by
  unfold mayCastFromLookedError
  simp [hmem, hcan, hzone, hss]

/-- CR 702.61a / 702.62a / 116.2f: Because CR 702.62a permits taking the Suspend special action
only any time you could begin to cast the card, `Game.suspendCard` rejects suspending a card
while a spell with split second is on the stack. -/
theorem suspendCard_not_ok_of_splitSecondOnStack (g : Game) (p : PlayerId) (id : ObjectId)
    (hss : g.splitSecondOnStack = true) :
    (g.suspendCard p id).isOk = false := by
  delta suspendCard; dsimp only
  apply except_ite_isOk_false _ _ _ (except_throw_bind_isOk_false _ _)
  apply except_ite_isOk_false _ _ _ (except_throw_bind_isOk_false _ _)
  apply except_ite_true_isOk hss
  rfl

/-- CR 702.61a / 702.62a: When `p` has priority and is not prevented from casting spells this
turn, `Game.suspendCard` fails with the CR 702.61a split second error whenever
`g.splitSecondOnStack = true`. -/
theorem suspendCard_err_of_splitSecondOnStack (g : Game) (p : PlayerId) (id : ObjectId)
    (hprio : g.hasPriority p = true)
    (hcan : g.cantCastSpellsThisTurn p = false)
    (hss : g.splitSecondOnStack = true) :
    g.suspendCard p id =
      .error "A spell with split second is on the stack (CR 702.61a)" := by
  delta suspendCard; dsimp only
  apply except_ite_false_eq (by rw [hprio]; rfl)
  apply except_ite_false_eq hcan
  apply except_ite_true_eq hss
  rfl

/-- CR 702.61a / 602.5 / 605.1a: When `p` has priority and `ab` is not a mana ability (neither
registered in `g.manaAbilityDefs o` nor satisfying `isManaActivation`), `Game.validateActivation`
fails with the CR 702.61a split second error whenever `g.splitSecondOnStack = true`. -/
theorem validateActivation_err_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hprio : g.hasPriority p = true)
    (hnotDef : (g.manaAbilityDefs o).any (fun d =>
        d.activatedIdx.isSome &&
          d.activatedIdx ==
            idx?.orElse (fun _ => (g.activatedAbilitiesOf o).findIdx? (· == ab))) = false)
    (hss : g.splitSecondOnStack = true)
    (hnonMana : isManaActivation ab = false) :
    g.validateActivation p o ab idx? =
      .error "A spell with split second is on the stack (CR 702.61a)" := by
  delta validateActivation; dsimp only
  apply except_ite_false_eq (by rw [hprio]; rfl)
  apply except_ite_false_eq hnotDef
  apply except_ite_true_eq (by rw [hss, hnonMana]; rfl)
  rfl

/-- CR 702.61a / 602.5 / 605.1a: While a spell with split second is on the stack,
`Game.validateActivation` rejects activating any non-mana ability
(`Game.isManaActivation ab = false`). -/
theorem validateActivation_not_ok_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hss : g.splitSecondOnStack = true)
    (hnonMana : isManaActivation ab = false) :
    (g.validateActivation p o ab idx?).isOk = false := by
  delta validateActivation; dsimp only
  apply except_ite_isOk_false _ _ _ (except_throw_bind_isOk_false _ _)
  apply except_ite_isOk_false _ _ _ (except_throw_bind_isOk_false _ _)
  apply except_ite_true_isOk (by rw [hss, hnonMana]; rfl)
  rfl

/-- CR 702.61a / 602.5: While a spell with split second is on the stack, `Game.canActivate`
returns `false` for any non-mana ability (`isManaActivation ab = false`) that is not a CR 116.2b
face-down turn-face-up special action (`(o.status.faceDown && ab.isTurnFaceUp) = false`). -/
theorem canActivate_false_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hss : g.splitSecondOnStack = true)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (hnonMana : isManaActivation ab = false) :
    g.canActivate p o ab idx? = false := by
  unfold canActivate
  simp only [hnotTurnUp, Bool.false_eq_true, ↓reduceIte]
  exact validateActivation_not_ok_of_splitSecondOnStack g p o ab idx? hss hnonMana

/-- CR 702.61a / 602.5: While a spell with split second is on the stack, `Game.activateAbility`
rejects activating any non-mana ability on `id` that is neither a CR 116.2b face-down
turn-face-up special action nor dispatched as a CR 605 mana ability in `manaAbilityDefs`. -/
theorem activateAbility_not_ok_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (id : ObjectId) (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hnotTurnUp : (o.status.faceDown && ab.isTurnFaceUp) = false)
    (hnotManaDef :
      (g.manaAbilityDefs o).findIdx? (fun d => d.activatedIdx == some abilityIdx) = none)
    (hss : g.splitSecondOnStack = true)
    (hnonMana : isManaActivation ab = false) :
    (g.activateAbility p id abilityIdx).isOk = false := by
  have hne := nonEmpty_of_getElem?_some hab
  have hval := validateActivation_not_ok_of_splitSecondOnStack g p o ab (some abilityIdx) hss hnonMana
  delta activateAbility
  rw [hfind]; dsimp only
  apply except_ite_false_isOk hne
  rw [hab]; dsimp only
  apply except_ite_false_isOk hnotTurnUp
  rw [hnotManaDef]; dsimp only
  apply except_ite_isOk_false _ _ _ (except_throw_bind_isOk_false _ _)
  cases hve : g.validateActivation p o ab (some abilityIdx) with
  | error _ => rfl
  | ok _ => rw [hve] at hval; exact Bool.noConfusion hval

/-! ### 7. CR 702.61b — Mana Abilities & Special Actions Permitted Under Split Second -/

/-- CR 702.61b / 605.3a: Whenever player `p` has priority, `Game.canActivateManaAbility g p` is
`true` unconditionally — independent of `Game.splitSecondOnStack`. -/
theorem canActivateManaAbility_of_hasPriority (g : Game) (p : PlayerId)
    (hprio : g.hasPriority p = true) :
    g.canActivateManaAbility p = true := by
  have hnotOver : g.over = false := by
    unfold hasPriority at hprio
    cases ho : g.over with
    | false => rfl
    | true => simp [ho] at hprio
  unfold canActivateManaAbility
  simp [hnotOver, hprio]

/-- CR 702.61b / 605.3a: Players may still activate mana abilities while a spell with split
second is on the stack (`g.splitSecondOnStack = true`). -/
theorem canActivateManaAbility_of_hasPriority_and_splitSecondOnStack (g : Game) (p : PlayerId)
    (hprio : g.hasPriority p = true) (_hss : g.splitSecondOnStack = true) :
    g.canActivateManaAbility p = true :=
  canActivateManaAbility_of_hasPriority g p hprio

/-- CR 702.61b / 116.2b / 702.37e / 702.168d / 701.40b / 701.58b (exact characterization): For a
face-down permanent's turn-face-up special action (`o.status.faceDown = true` and
`ab.isTurnFaceUp = true`), `Game.canActivate` checks only priority, battlefield presence, control,
and a legal Morph/Disguise unmasked face or manifested/cloaked printed creature card — completely
independent of `Game.splitSecondOnStack`. -/
theorem canActivate_turnFaceUp_iff (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (idx? : Option Nat := none)
    (hfd : o.status.faceDown = true)
    (hturn : ab.isTurnFaceUp = true) :
    g.canActivate p o ab idx? = true ↔
      g.hasPriority p = true ∧
        o.isOnBattlefield = true ∧
        g.controlledBy o p = true ∧
        g.cantBeTurnedFaceUp o = false ∧
        (((g.evalLayer6Fast o).strippedAllAbilities = false ∧
            (g.unmaskedCopiableValues o).morphCost?.isSome = true) ∨
          (o.status.manifested = true ∧
            o.printed.isToken = false ∧
            o.printed.types.contains .creature = true ∧
            o.printed.manaCost.symbols.isEmpty = false)) := by
  unfold canActivate
  simp only [hfd, hturn, Bool.and_self, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    rcases h5 with ⟨hns, hm⟩ | ⟨⟨⟨h6, htok⟩, h7⟩, h8⟩
    · exact Or.inl ⟨hns, hm⟩
    · exact Or.inr ⟨h6, htok, h7, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩
    rcases h5 with ⟨hns, hm⟩ | ⟨h6, htok, h7, h8⟩
    · exact Or.inl ⟨hns, hm⟩
    · exact Or.inr ⟨⟨⟨h6, htok⟩, h7⟩, h8⟩

/-- CR 702.61b / 116.2b / 702.37e / 702.168d: A player with priority may turn a face-down Morph or
Disguise permanent they control face up as a special action even while a spell with split second is
on the stack (`g.splitSecondOnStack = true`), provided its abilities have not been stripped in
Layer 6. -/
theorem canActivate_turnFaceUp_morph_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (_hss : g.splitSecondOnStack = true)
    (hfd : o.status.faceDown = true)
    (hturn : ab.isTurnFaceUp = true)
    (hprio : g.hasPriority p = true)
    (hbf : o.isOnBattlefield = true)
    (hctrl : g.controlledBy o p = true)
    (hcanTurn : g.cantBeTurnedFaceUp o = false)
    (hnotStripped : (g.evalLayer6Fast o).strippedAllAbilities = false)
    (hmorph : (g.unmaskedCopiableValues o).morph.isSome = true) :
    g.canActivate p o ab idx? = true := by
  have hmc : (g.unmaskedCopiableValues o).morphCost?.isSome = true := by
    unfold CardDef.morph at hmorph
    simpa [Option.isSome_map] using hmorph
  exact (canActivate_turnFaceUp_iff g p o ab idx? hfd hturn).mpr
    ⟨hprio, hbf, hctrl, hcanTurn, Or.inl ⟨hnotStripped, hmc⟩⟩

/-- CR 702.61b / 116.2b / 701.40b / 701.58b: A player with priority may turn a face-down manifested
or cloaked creature card (with a non-empty mana cost) they control face up as a special action even
while a spell with split second is on the stack (`g.splitSecondOnStack = true`). -/
theorem canActivate_turnFaceUp_manifest_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (o : GameObject) (ab : ActivatedAbility) (idx? : Option Nat := none)
    (_hss : g.splitSecondOnStack = true)
    (hfd : o.status.faceDown = true)
    (hturn : ab.isTurnFaceUp = true)
    (hprio : g.hasPriority p = true)
    (hbf : o.isOnBattlefield = true)
    (hctrl : g.controlledBy o p = true)
    (hcanTurn : g.cantBeTurnedFaceUp o = false)
    (hman : o.status.manifested = true)
    (htok : o.printed.isToken = false)
    (hcr : o.printed.types.contains .creature = true)
    (hcost : o.printed.manaCost.symbols.isEmpty = false) :
    g.canActivate p o ab idx? = true :=
  (canActivate_turnFaceUp_iff g p o ab idx? hfd hturn).mpr
    ⟨hprio, hbf, hctrl, hcanTurn, Or.inr ⟨hman, htok, hcr, hcost⟩⟩

private theorem activateAbility_turnFaceUp_ok_of_cost (g : Game) (p : PlayerId)
    (id : ObjectId) (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (cost : ManaCost)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hfd : o.status.faceDown = true)
    (hturn : ab.isTurnFaceUp = true)
    (hprio : g.hasPriority p = true)
    (hbf : o.isOnBattlefield = true)
    (hctrl : g.controlledBy o p = true)
    (hcanTurn : g.cantBeTurnedFaceUp o = false)
    (hcost : (let unmasked := g.unmaskedCopiableValues o
        let strippedAll := (g.evalLayer6Fast o).strippedAllAbilities
        let morphOrDisguiseMana? := unmasked.morph.orElse fun _ => unmasked.disguise
        if o.status.manifested && !o.printed.isToken && o.printed.types.contains .creature &&
          !o.printed.manaCost.symbols.isEmpty &&
          ab.cost == CostSpec.ofMana o.printed.manaCost &&
          (abilityIdx > 0 || strippedAll || morphOrDisguiseMana?.isNone) then
          some o.printed.manaCost
        else if !strippedAll then morphOrDisguiseMana?
        else none) = some cost) :
    (g.activateAbility p id abilityIdx).isOk = true := by
  have hne := nonEmpty_of_getElem?_some hab
  delta activateAbility
  rw [hfind]; dsimp only
  apply except_ite_false_isOk hne
  rw [hab]; dsimp only
  apply except_ite_true_isOk (by rw [hfd, hturn]; rfl)
  apply except_ite_false_isOk (by rw [hprio]; rfl)
  apply except_ite_false_isOk (by rw [hbf]; rfl)
  apply except_ite_false_isOk (by rw [hctrl]; rfl)
  apply except_ite_false_isOk hcanTurn
  rw [hcost]; dsimp only
  repeat (first | rfl | split)

/-- CR 702.61b / 116.2b / 702.37e / 702.168d: Executing the Morph/Disguise turn-face-up special
action via `Game.activateAbility` succeeds (`.isOk = true`) even while a spell with split second is
on the stack (`g.splitSecondOnStack = true`), provided its abilities have not been stripped in
Layer 6. -/
theorem activateAbility_turnFaceUp_morph_ok_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (id : ObjectId) (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (cost : ManaCost)
    (_hss : g.splitSecondOnStack = true)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hfd : o.status.faceDown = true)
    (hturn : ab.isTurnFaceUp = true)
    (hprio : g.hasPriority p = true)
    (hbf : o.isOnBattlefield = true)
    (hctrl : g.controlledBy o p = true)
    (hcanTurn : g.cantBeTurnedFaceUp o = false)
    (hnotStripped : (g.evalLayer6Fast o).strippedAllAbilities = false)
    (hmorph : (g.unmaskedCopiableValues o).morph = some cost) :
    (g.activateAbility p id abilityIdx).isOk = true := by
  let unmasked := g.unmaskedCopiableValues o
  let morphOrDisguiseMana? := unmasked.morph.orElse fun _ => unmasked.disguise
  have hmd : morphOrDisguiseMana? = some cost := by
    simp [morphOrDisguiseMana?, unmasked, hmorph]
  cases hman :
      (o.status.manifested && !o.printed.isToken && o.printed.types.contains .creature &&
        !o.printed.manaCost.symbols.isEmpty &&
        ab.cost == CostSpec.ofMana o.printed.manaCost &&
        (abilityIdx > 0 || (g.evalLayer6Fast o).strippedAllAbilities || morphOrDisguiseMana?.isNone)) with
  | true =>
    exact activateAbility_turnFaceUp_ok_of_cost g p id abilityIdx o ab
      o.printed.manaCost hfind hab hfd hturn hprio hbf hctrl hcanTurn
      (by dsimp only; rw [hman]; rfl)
  | false =>
    exact activateAbility_turnFaceUp_ok_of_cost g p id abilityIdx o ab cost
      hfind hab hfd hturn hprio hbf hctrl hcanTurn
      (by dsimp only; rw [hman]; simp [hnotStripped, hmorph])

/-- CR 702.61b / 116.2b / 701.40b / 701.58b: Executing the Manifest/Cloak turn-face-up special
action via `Game.activateAbility` succeeds (`.isOk = true`) even while a spell with split second is
on the stack (`g.splitSecondOnStack = true`). -/
theorem activateAbility_turnFaceUp_manifest_ok_of_splitSecondOnStack (g : Game) (p : PlayerId)
    (id : ObjectId) (abilityIdx : Nat) (o : GameObject) (ab : ActivatedAbility)
    (_hss : g.splitSecondOnStack = true)
    (hfind : g.findObject? id = some o)
    (hab : (g.activatedAbilitiesOf o)[abilityIdx]? = some ab)
    (hfd : o.status.faceDown = true)
    (hturn : ab.isTurnFaceUp = true)
    (hprio : g.hasPriority p = true)
    (hbf : o.isOnBattlefield = true)
    (hctrl : g.controlledBy o p = true)
    (hcanTurn : g.cantBeTurnedFaceUp o = false)
    (hman : o.status.manifested = true)
    (htok : o.printed.isToken = false)
    (hcr : o.printed.types.contains .creature = true)
    (hcost : o.printed.manaCost.symbols.isEmpty = false)
    (habCost : (ab.cost == CostSpec.ofMana o.printed.manaCost) = true) :
    (g.activateAbility p id abilityIdx).isOk = true := by
  cases hst : (g.evalLayer6Fast o).strippedAllAbilities with
  | true =>
    exact activateAbility_turnFaceUp_ok_of_cost g p id abilityIdx o ab
      o.printed.manaCost hfind hab hfd hturn hprio hbf hctrl hcanTurn
      (by simp [hman, htok, hcr, hcost, habCost, hst])
  | false =>
    cases hm : (g.unmaskedCopiableValues o).morph with
    | some mcost =>
      cases hidx : decide (abilityIdx > 0) with
      | true =>
        exact activateAbility_turnFaceUp_ok_of_cost g p id abilityIdx o ab
          o.printed.manaCost hfind hab hfd hturn hprio hbf hctrl hcanTurn
          (by simp [hman, htok, hcr, hcost, habCost, hidx])
      | false =>
        exact activateAbility_turnFaceUp_ok_of_cost g p id abilityIdx o ab
          mcost hfind hab hfd hturn hprio hbf hctrl hcanTurn
          (by simp [hman, htok, hcr, hcost, habCost, hst, hm, hidx])
    | none =>
      cases hd : (g.unmaskedCopiableValues o).disguise with
      | none =>
        exact activateAbility_turnFaceUp_ok_of_cost g p id abilityIdx o ab
          o.printed.manaCost hfind hab hfd hturn hprio hbf hctrl hcanTurn
          (by simp [hman, htok, hcr, hcost, habCost, hm, hd])
      | some dcost =>
        cases hidx : decide (abilityIdx > 0) with
        | true =>
          exact activateAbility_turnFaceUp_ok_of_cost g p id abilityIdx o ab
            o.printed.manaCost hfind hab hfd hturn hprio hbf hctrl hcanTurn
            (by simp [hman, htok, hcr, hcost, habCost, hidx])
        | false =>
          exact activateAbility_turnFaceUp_ok_of_cost g p id abilityIdx o ab
            dcost hfind hab hfd hturn hprio hbf hctrl hcanTurn
            (by simp [hman, htok, hcr, hcost, habCost, hst, hm, hd, hidx])

/-- CR 702.61b / 116.2h / 702.143a: Foretelling a card from hand as a special action via
`Game.foretellCard` succeeds (`.isOk = true`) whenever its normal requirements are met —
including while a spell with split second is on the stack (`g.splitSecondOnStack = true`). -/
theorem foretellCard_ok_of_splitSecondOnStack (g : Game) (p : PlayerId) (id : ObjectId)
    (o : GameObject) (pl : Player) (cs : CostSpec) (pool' : ManaPool)
    (spentUnits : Array ManaUnit)
    (_hss : g.splitSecondOnStack = true)
    (hprio : g.hasPriority p = true)
    (hact : g.isOnActiveTeam p = true)
    (hfind : g.findObject? id = some o)
    (hzone : o.zone = .hand p)
    (hdisc : isDiscardableCard o = true)
    (hft : KeywordAbility.foretell cs ∈ g.currentKeywords o)
    (hpl : g.findPlayer? p = some pl)
    (hpay : pl.manaPool.payUnits? (ManaCost.ofGeneric 2) (g.withSpendAsAnyColor p {}) =
      some (pool', spentUnits)) :
    (g.foretellCard p id).isOk = true := by
  have hzne : (o.zone != .hand p) = false := by
    rw [hzone]
    unfold bne
    rw [zone_beq_self_splitSecond]
    rfl
  have hftAny : ∀ (f : KeywordAbility → Bool),
      f (.foretell cs) = true → (g.currentKeywords o).any f = true := by
    intro f hf
    rw [← Array.any_toList, List.any_eq_true]
    exact ⟨.foretell cs, Array.mem_toList_iff.mpr hft, hf⟩
  delta foretellCard; dsimp only
  apply except_ite_false_isOk (by rw [hprio]; rfl)
  apply except_ite_false_isOk (by rw [hact]; rfl)
  rw [hfind]; dsimp only
  apply except_ite_false_isOk (by rw [hzne, hdisc]; rfl)
  apply except_ite_false_isOk (by rw [hftAny _ rfl]; rfl)
  rw [hpl]; dsimp only
  rw [hpay]; dsimp only
  rfl

/-- CR 702.61b / 603.3b / 101.4: Triggered abilities are still selected for APNAP stacking via
`Game.nextTriggerStackingPlayer?` whenever any waiting trigger in `g.currentTriggerBatch` is
controlled by a player in `g.apnapPlayers` — independent of `Game.splitSecondOnStack`. -/
theorem nextTriggerStackingPlayer?_isSome_of_waiting_and_splitSecondOnStack (g : Game)
    (wt : WaitingTrigger)
    (_hss : g.splitSecondOnStack = true)
    (hwt : wt ∈ g.currentTriggerBatch)
    (hapnap : wt.controller ∈ g.apnapPlayers) :
    g.nextTriggerStackingPlayer?.isSome = true := by
  unfold nextTriggerStackingPlayer?
  rw [Array.find?_isSome]
  refine ⟨wt.controller, hapnap, ?_⟩
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨wt, Array.mem_toList_iff.mpr hwt, ?_⟩
  cases wt.controller with
  | mk idx => exact beq_self_eq_true idx

end Game
end Mtg.Engine
