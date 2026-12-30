import Mtg.Engine.Game.ProposalReversal.Remap
import Mtg.Engine.Proofs.CardAstTransform

/-!
# Proposal-Reversal Remap Identity Contracts (`Mtg.Engine.Proofs.RulesProposalRemap`)

Parallel non-precompiled Tier-B kernel-checked theorem suite importing only
`Mtg.Engine.Game.ProposalReversal.Remap`, covering:
- `resolveProposalRevId_empty`, `resolveProposalEffId_empty`
- Identity-preservation theorems (`remapProposalGameObj_id`, `remapProposalEffSpec_id`,
  `remapProposalStackEntry_id`, `remapProposalContinuationChange_id`, and all
  supporting `remapProposal*_id` lemmas).
-/

namespace Mtg.Engine
namespace Game

theorem resolveProposalRevId_empty (oid : ObjectId) :
    resolveProposalRevId #[] oid = oid := rfl

theorem resolveProposalEffId_empty (eid : EffectId) :
    resolveProposalEffId #[] eid = eid := rfl

theorem remapProposalAttackTarget_id (t : AttackTarget) :
    remapProposalAttackTarget id t = t := by
  cases t <;> rfl

theorem remapProposalTarget_id (t : Target) :
    remapProposalTarget id t = t := by
  cases t <;> rfl

theorem remapProposalStatus_id (s : Status) :
    remapProposalStatus id s = s := by
  have h : remapProposalAttackTarget id = id := funext remapProposalAttackTarget_id
  cases s
  simp [remapProposalStatus, h]

theorem remapProposalPlayPerm_id (p : PlayPermission) :
    remapProposalPlayPerm id p = p := by
  cases p
  simp [remapProposalPlayPerm]

theorem remapTokenCreatorTransform_id :
    remapTokenCreatorTransform id = ({} : AstTransform) := by
  unfold remapTokenCreatorTransform
  congr 1
  congr 1
  funext oe
  cases oe with
  | tokenCreator b =>
    cases b <;> rfl
  | _ => rfl

theorem remapProposalSubFace_id (sf : SubFace) :
    remapProposalSubFace ({} : AstTransform) sf = sf := by
  have hkw : ({} : AstTransform).mapKeywordAbility = id := funext AstTransform.id_mapKeywordAbility
  have hsp : ({} : AstTransform).mapSpellAbility = id := funext AstTransform.id_mapSpellAbility
  have hact : ({} : AstTransform).mapActivatedAbility = id := funext AstTransform.id_mapActivatedAbility
  have htr : ({} : AstTransform).mapTriggeredAbility = id := funext AstTransform.id_mapTriggeredAbility
  have hst : ({} : AstTransform).mapStaticAbility = id := funext AstTransform.id_mapStaticAbility
  cases sf
  simp [remapProposalSubFace, hkw, hsp, hact, htr, hst]

theorem remapProposalCardDefAux_id :
    ∀ (fuel : Nat) (c : CardDef), remapProposalCardDefAux ({} : AstTransform) fuel c = c
  | 0, _ => rfl
  | fuel + 1, c => by
    have hkw : ({} : AstTransform).mapKeywordAbility = id := funext AstTransform.id_mapKeywordAbility
    have hsp : ({} : AstTransform).mapSpellAbility = id := funext AstTransform.id_mapSpellAbility
    have hact : ({} : AstTransform).mapActivatedAbility = id := funext AstTransform.id_mapActivatedAbility
    have htr : ({} : AstTransform).mapTriggeredAbility = id := funext AstTransform.id_mapTriggeredAbility
    have hst : ({} : AstTransform).mapStaticAbility = id := funext AstTransform.id_mapStaticAbility
    have hsf : remapProposalSubFace ({} : AstTransform) = id := funext remapProposalSubFace_id
    have hrec : remapProposalCardDefAux ({} : AstTransform) fuel = id :=
      funext (remapProposalCardDefAux_id fuel)
    cases c
    simp [remapProposalCardDefAux, hkw, hsp, hact, htr, hst, hsf, hrec]

theorem remapProposalCardDef_id (c : CardDef) :
    remapProposalCardDef id c = c := by
  unfold remapProposalCardDef
  split
  · rfl
  · rw [remapTokenCreatorTransform_id]
    exact remapProposalCardDefAux_id 2 c

theorem remapProposalAbilitySet_id (add : AbilitySet) :
    remapProposalAbilitySet id add = add := by
  have hkw : ({} : AstTransform).mapKeywordAbility = id := funext AstTransform.id_mapKeywordAbility
  have hact : ({} : AstTransform).mapActivatedAbility = id := funext AstTransform.id_mapActivatedAbility
  have htr : ({} : AstTransform).mapTriggeredAbility = id := funext AstTransform.id_mapTriggeredAbility
  have hst : ({} : AstTransform).mapStaticAbility = id := funext AstTransform.id_mapStaticAbility
  unfold remapProposalAbilitySet
  cases add
  dsimp only
  split
  · simp
  · simp [remapTokenCreatorTransform_id, hkw, hact, htr, hst]

theorem remapProposalGameObjNoId_id (o : GameObject) :
    remapProposalGameObjNoId id o = o := by
  have hs : remapProposalStatus id = id := funext remapProposalStatus_id
  have hp : remapProposalPlayPerm id = id := funext remapProposalPlayPerm_id
  cases o
  simp [remapProposalGameObjNoId, remapProposalCardDef_id, remapProposalStatus_id, hs, hp]

theorem remapProposalGameObj_id (o : GameObject) :
    remapProposalGameObj id o = o := by
  simp [remapProposalGameObj, remapProposalGameObjNoId_id]

theorem remapProposalEventObjNoId_id (eo : EventObject) :
    remapProposalEventObjNoId id eo = eo := by
  have h : remapProposalAttackTarget id = id := funext remapProposalAttackTarget_id
  have hc : remapProposalCardDef id = id := funext remapProposalCardDef_id
  cases eo
  simp [remapProposalEventObjNoId, h, hc]

theorem remapProposalEventObj_id (eo : EventObject) :
    remapProposalEventObj id eo = eo := by
  cases eo
  simp [remapProposalEventObj, remapProposalEventObjNoId_id]

theorem remapProposalRepEffKind_id (k : ReplacementEffectKind) :
    remapProposalRepEffKind id k = k := by
  have h : remapProposalAttackTarget id = id := funext remapProposalAttackTarget_id
  cases k <;> simp [remapProposalRepEffKind, h]

theorem remapProposalRepId_id (r : ReplacementId) :
    remapProposalRepId id r = r := by
  cases r
  simp [remapProposalRepId, remapProposalRepEffKind_id]

theorem remapProposalRepKind_id (k : ReplacementKind) :
    remapProposalRepKind id k = k := by
  have h : remapProposalAttackTarget id = id := funext remapProposalAttackTarget_id
  cases k <;> simp [remapProposalRepKind, remapProposalCardDef_id, h]

theorem remapProposalPrevKind_id (k : PreventionKind) :
    remapProposalPrevKind id k = k := by
  cases k <;> rfl

theorem remapProposalDuration_id (d : EffectDuration) :
    remapProposalDuration id d = d := by
  cases d <;> rfl

theorem remapProposalScope_id (s : ObjectScope) :
    remapProposalScope id s = s := by
  cases s <;> simp [remapProposalScope]

theorem remapProposalGameRule_id (r : GameRule) :
    remapProposalGameRule id r = r := by
  cases r <;> simp [remapProposalGameRule]

theorem remapProposalPlayPermSpec_id (p : PlayPermissionSpec) :
    remapProposalPlayPermSpec id p = p := by
  cases p <;> simp [remapProposalPlayPermSpec, remapProposalPlayPerm_id]

theorem remapProposalEffSpec_id (e : ContinuousEffectSpec) :
    remapProposalEffSpec id e = e := by
  cases e with
  | layered sc le dur =>
    cases le <;> simp [remapProposalEffSpec, remapProposalScope_id, remapProposalDuration_id,
      remapProposalCardDef_id, remapProposalAbilitySet_id]
  | playerRule p r dur =>
    cases r <;> simp [remapProposalEffSpec, remapProposalDuration_id]
  | gameRule r dur =>
    simp [remapProposalEffSpec, remapProposalGameRule_id, remapProposalDuration_id]
  | replacement r dur =>
    cases r
    simp [remapProposalEffSpec, remapProposalRepId_id, remapProposalRepKind_id, remapProposalDuration_id]
  | prevention r dur =>
    cases r
    simp [remapProposalEffSpec, remapProposalRepId_id, remapProposalPrevKind_id, remapProposalDuration_id]
  | permission p r dur =>
    simp [remapProposalEffSpec, remapProposalPlayPermSpec_id, remapProposalDuration_id]

theorem remapProposalCause_id (c : EventCause) :
    remapProposalCause id id c = c := by
  induction c with
  | replaced rep orig ih =>
    simp [remapProposalCause, remapProposalRepId_id, ih]
  | _ => simp [remapProposalCause]

theorem remapProposalStepOutcome_id (o : StepOutcome) :
    remapProposalStepOutcome id o = o := by
  cases o; simp [remapProposalStepOutcome]

theorem remapProposalResolutionCastSpec_id (spec : ResolutionCastSpec) :
    remapProposalResolutionCastSpec id spec = spec := by
  cases spec with
  | mk eligible allowedFaces withoutPaying exileInst bottomLib maxMv grantHaste grantCrHaste
      onlyExp acceptS defTry agTry isLooked lands payLife anyM extraG extraCostSpec altCost cease filter cleanup
      castXform madOwner castSpells prompt =>
    unfold remapProposalResolutionCastSpec
    dsimp only
    have haf : allowedFaces.map (·.map fun (x : ObjectId × CastFaceKind) => (id x.1, x.2)) = allowedFaces := by
      cases allowedFaces with
      | none => rfl
      | some fs =>
        simp only [Option.map_some, Option.some.injEq]
        have hpair : (fun (x : ObjectId × CastFaceKind) => (id x.1, x.2)) = id :=
          funext fun ⟨_, _⟩ => rfl
        rw [hpair, Array.map_id]
    rw [haf]
    cases cleanup <;> simp

/-- Non-identity object-ID remapping preserves `ResolutionCastSpec.allowedFaces`
and `ResolutionCastSpec.allowsFace` on remapped IDs when `ro` is injective. -/
theorem remapProposalResolutionCastSpec_allowsFace_iff {ro : ObjectId → ObjectId}
    (hinj : Function.Injective ro) (spec : ResolutionCastSpec) (oid : ObjectId) (fk : CastFaceKind) :
    (remapProposalResolutionCastSpec ro spec).allowsFace (ro oid) fk = spec.allowsFace oid fk := by
  cases h : spec.allowedFaces with
  | none =>
    simp [remapProposalResolutionCastSpec, ResolutionCastSpec.allowsFace, h]
  | some fs =>
    simp only [remapProposalResolutionCastSpec, ResolutionCastSpec.allowsFace, h, Option.map_some]
    have hoid : ∀ x y : ObjectId, (ro x == ro y) = (x == y) := by
      intro x y
      cases hx : ro x with
      | mk rx =>
        cases hy : ro y with
        | mk ry =>
          cases x with
          | mk nx =>
            cases y with
            | mk ny =>
              change (rx == ry) = (nx == ny)
              by_cases hxy : nx = ny
              · subst hxy
                have : ObjectId.mk rx = ObjectId.mk ry := hx.symm.trans hy
                cases this
                simp
              · have hne : rx ≠ ry := by
                  intro hrx
                  subst hrx
                  exact hxy (ObjectId.mk.inj (hinj (hx.trans hy.symm)))
                rw [Bool.eq_iff_iff]
                simp [hxy, hne]
    have hmap : ∀ (l : List (ObjectId × CastFaceKind)),
        (l.map fun (x : ObjectId × CastFaceKind) => (ro x.1, x.2)).contains (ro oid, fk) =
          l.contains (oid, fk) := by
      intro l
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨a, f⟩
        simp only [List.map_cons, List.contains_cons, ih]
        congr 1
        change ((ro oid == ro a) && (fk == f)) = ((oid == a) && (fk == f))
        rw [hoid]
    rw [← Array.contains_toList, ← Array.contains_toList, Array.toList_map]
    exact hmap fs.toList

theorem remapProposalDelayedKind_id (k : DelayedTriggerKind) :
    remapProposalDelayedKind id k = k := by
  cases k with
  | endStepReturn oid t u p ecs ifUnder? =>
    cases ifUnder? with
    | none => rfl
    | some x => rcases x with ⟨sid, ck, n⟩; rfl
  | copyNextInstantSorceryThisTurn opt =>
    cases opt with
    | none => rfl
    | some p => rcases p with ⟨sid?, fp⟩; simp [remapProposalDelayedKind]
  | generic pat grp intIf? eff oneShot expiry capTgts capSlots =>
    have h1 : remapProposalTarget id = id := funext remapProposalTarget_id
    simp [remapProposalDelayedKind, h1]
  | endStepExileUnless oid cond srcId? =>
    simp [remapProposalDelayedKind]
  | _ => rfl

theorem remapProposalStackEntry_id (se : StackEntry) :
    remapProposalStackEntry id id se = se := by
  cases se
  have h1 : remapProposalTarget id = id := funext remapProposalTarget_id
  have h2 : (fun (p : DelayedTriggerKind × EventCause) =>
      (remapProposalDelayedKind id p.1, remapProposalCause id id p.2)) = id :=
    funext fun ⟨k, c⟩ => by simp [remapProposalDelayedKind_id, remapProposalCause_id]
  have h3 : (fun (p : VarId × StepOutcome) => (p.1, remapProposalStepOutcome id p.2)) = id :=
    funext fun ⟨v, o⟩ => by simp [remapProposalStepOutcome_id]
  simp [remapProposalStackEntry, h1, h2, h3]

theorem remapProposalObjectChange_id (oc : ObjectChange) :
    remapProposalObjectChange id oc = oc := by
  cases oc <;> simp [remapProposalObjectChange]

theorem remapProposalContinuationChange_id (cc : ContinuationChange) :
    remapProposalContinuationChange id id cc = cc := by
  cases cc with
  | pendingFreeCopies v spec? =>
    have h2 : remapProposalResolutionCastSpec id = id :=
      funext remapProposalResolutionCastSpec_id
    simp [remapProposalContinuationChange, h2]
  | pendingMayCastFromExile v spec? =>
    have h2 : remapProposalResolutionCastSpec id = id :=
      funext remapProposalResolutionCastSpec_id
    simp [remapProposalContinuationChange, h2]
  | postCastCleanup v =>
    cases v with
    | none => rfl
    | some c => cases c <;> simp [remapProposalContinuationChange]
  | stagedAttackTokenBatches v =>
    have h1 : remapProposalAttackTarget id = id := funext remapProposalAttackTarget_id
    have h2 : remapProposalCause id id = id := funext remapProposalCause_id
    simp [remapProposalContinuationChange, h1, h2]
  | stashedCause v =>
    simp [remapProposalContinuationChange, funext remapProposalCause_id]
  | afterRandom v =>
    cases v <;> simp [remapProposalContinuationChange]
  | resolutionFinish v =>
    cases v with
    | none => rfl
    | some rf =>
      cases rf <;>
        simp [remapProposalContinuationChange, remapProposalEventObj_id, remapProposalStackEntry_id]
  | pendingResolvedEvent v =>
    cases v with
    | none => rfl
    | some x =>
      rcases x with ⟨eo, p, c⟩
      simp [remapProposalContinuationChange, remapProposalEventObj_id, remapProposalCause_id]
  | stepEnv v =>
    simp [remapProposalContinuationChange, remapProposalStepOutcome_id]
  | bindStepOutcome vid o =>
    simp [remapProposalContinuationChange, remapProposalStepOutcome_id]
  | _ => simp [remapProposalContinuationChange]

end Game
end Mtg.Engine
