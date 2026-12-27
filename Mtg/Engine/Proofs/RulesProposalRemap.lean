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
  cases spec
  unfold remapProposalResolutionCastSpec
  dsimp only
  split <;> simp_all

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
