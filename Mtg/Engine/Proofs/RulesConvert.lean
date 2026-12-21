import Mtg.Engine.Card.AstFold
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.ResolutionHelpers
import Mtg.Engine.Game.ProposalReversal.Remap
import Mtg.Engine.Game.EtbReplacements
import Mtg.Engine.Game.TriggerMatch.Patterns

/-!
# CR 701.28 Convert Contracts (`Mtg.Engine.Proofs.RulesConvert`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 701.28 (Convert)**
(subrules **CR 701.28a–h** on the 6 November 2026 Comprehensive Rules) and its
cross-referenced rules (**CR 701.27a–g,j**, **CR 707.8**, **CR 712.7**, **CR 712.10**,
**CR 712.11a–b**, **CR 712.12a**, **CR 712.15**, **CR 713.1c**, **CR 612.2**,
**CR 613.1c**, and **CR 616.1d**):

- **Card AST, `AstFold`, `AstTransform`, & Layer-3 `HasTextChange` (CR 612.2 / 613.1c)**:
  - `mapPermanentOp_transform`, `foldPermanentOp_transform`, `transform_applyTextChanges_empty`
  - `mapTriggerPattern_transformsInto`, `foldTriggerPattern_transformsInto`,
    `transformsInto_applyTextChanges_empty`
  - `mapStaticReplacementSpec_entersBackFaceUp`, `foldStaticReplacementSpec_entersBackFaceUp`,
    `entersBackFaceUp_applyTextChanges_empty`
  - `mapStaticGameRule_cantTransform`
- **CR 701.28a / 701.28c / 712.15 — In-Place Face Conversion (`Game.applyPermanentFaceEvent`)**:
  - `applyPermanentFaceEvent_transformed_none`
  - `applyPermanentFaceEvent_transformed_flip` (flips `printed` to `otherFace`, links the
    previous face back as `otherFace`, preserves `isToken` & `isModalDfc`, sets
    `status.transformed := nowBackFace`, increments `transformCount`, preserves `id`, `zone`,
    `owner`, `controller`, `defaultController`, `attachedTo`, `attachedToPlayer`, `isCopy`,
    `timestamp`, `entryEventIdx`, and all non-`transformed` `Status` fields)
  - `applyPermanentFaceEvent_transformed_same_face`
  - `applyPermanentFaceEvent_transformed_other_slot`
  - `applyPermanentFaceEvent_transformed_preserves_activeEffects`
  - `applyPermanentFaceEvent_transformed_preserves_delayedTriggers`
- **CR 701.28b — Separation from Turning Face Up / Face Down (`BatchEventMask`,
  `patternCouldMatchMask`, `matchPermanentStatePattern`)**:
  - `BatchEventMask.ofBatch_singleton_transformed`
  - `BatchEventMask.ofBatch_singleton_turnedFaceUp`
  - `BatchEventMask.ofBatch_singleton_turnedFaceDown`
  - `patternCouldMatchMask_transformsInto_iff`
  - `patternCouldMatchMask_turnedFaceUp_on_transformed_false`
  - `patternCouldMatchMask_transformsInto_on_turnedFaceUp_false`
  - `patternCouldMatchMask_transformsInto_on_turnedFaceDown_false`
  - `matchPermanentStatePattern_turnedFaceUp_on_transformed_empty`
  - `matchPermanentStatePattern_transformsInto_on_turnedFaceUp_empty`
  - `matchPermanentStatePattern_transformsInto_on_turnedFaceDown_empty`
- **CR 701.27f / 701.28a — `TriggerPattern.transformsInto` Name & Characteristic Matching**:
  - `matchPermanentStatePattern_transformsInto_phasedOut_empty`
  - `matchPermanentStatePattern_transformsInto_hit`
  - `matchPermanentStatePattern_transformsInto_name_mismatch_empty`
  - `matchPermanentStatePattern_transformsInto_pred_mismatch_empty`
- **CR 701.28a–b,d–g / 712.7 / 712.12a / 713.1c — `Game.transformPermanent` Guards,
  `Game.cantTransform`, & `Game.registerDelayedTrigger`**:
  - `transformPermanent_none_source`, `transformPermanent_not_on_battlefield_noop`
  - `transformPermanent_melded_noop` (CR 713.1c)
  - `transformPermanent_cantTransform_noop` (CR 701.28g)
  - `transformPermanent_faceDown_noop` (CR 701.28b / 712.12a)
  - `transformPermanent_alreadyTransformed_noop` (CR 701.28f)
  - `transformPermanent_nonDfc_noop` (CR 701.28d / 712.7)
  - `transformPermanent_instantOrSorceryBack_noop` (CR 701.28e)
  - `cantTransform_of_activeEffect`, `cantTransformFull_of_cantTransform` (CR 701.28g)
  - `registerDelayedTrigger_captures_live_transformCount` (CR 701.28f)
- **CR 701.28h / 701.27j / 712.11a–b / 616.1d — Entering the Battlefield Converted**:
  - `ReplacementKind.tier_entersBackFaceUp`
  - `Game.classifyReplKind_entersBackFaceUp`
  - `Game.replacementPairCommutes_entersBackFaceUp`
  - `remapProposalRepKind_entersBackFaceUp`
  - `remapProposalDelayedKind_endStepReturn_preserves_enterTransformed`
  - `flipCandidateToBackFace_fields`
  - `flipCandidateToBackFace_instantOrSorcery_back`
-/

namespace Mtg.Engine

/-! ### 1. Card AST, `AstFold`, `AstTransform`, & Layer-3 `HasTextChange` (CR 612.2 / 613.1c) -/

theorem mapPermanentOp_transform (tr : AstTransform) (objs : ObjectExpr) :
    tr.mapPermanentOp (.transform objs) = .transform (tr.expr.mapObjectExpr objs) := rfl

theorem foldPermanentOp_transform {α : Type} (f : AstFold α) (acc : α) (objs : ObjectExpr) :
    f.foldPermanentOp acc (.transform objs) = f.expr.foldObjectExpr acc objs := rfl

theorem transform_applyTextChanges_empty (objs : ObjectExpr) :
    HasTextChange.applyTextChanges #[] (PermanentOp.transform objs) = .transform objs := rfl

theorem mapTriggerPattern_transformsInto (tr : AstTransform) (subj : ObjectPred)
    (fn? : Option String) (intoPred? : Option ObjectPred) :
    tr.mapTriggerPattern (.transformsInto subj fn? intoPred?) =
      .transformsInto (tr.expr.mapObjectPred subj) fn? (intoPred?.map tr.expr.mapObjectPred) := rfl

theorem foldTriggerPattern_transformsInto {α : Type} (f : AstFold α) (acc : α)
    (subj : ObjectPred) (fn? : Option String) (intoPred? : Option ObjectPred) :
    f.foldTriggerPattern acc (.transformsInto subj fn? intoPred?) =
      f.foldOption f.expr.foldObjectPred (f.expr.foldObjectPred acc subj) intoPred? := rfl

theorem transformsInto_applyTextChanges_empty (subj : ObjectPred)
    (fn? : Option String) (intoPred? : Option ObjectPred) :
    HasTextChange.applyTextChanges #[] (TriggerPattern.transformsInto subj fn? intoPred?) =
      .transformsInto subj fn? intoPred? := rfl

theorem mapStaticReplacementSpec_entersBackFaceUp (tr : AstTransform) (subj : StaticSubject) :
    tr.mapStaticReplacementSpec (.entersBackFaceUp subj) =
      .entersBackFaceUp (tr.mapStaticSubject subj) := by
  simp [AstTransform.mapStaticReplacementSpec, AstTransform.mapStaticReplacementSpecLeaf]

theorem foldStaticReplacementSpec_entersBackFaceUp {α : Type} (f : AstFold α) (acc : α)
    (subj : StaticSubject) :
    f.foldStaticReplacementSpec acc (.entersBackFaceUp subj) =
      f.foldStaticSubject acc subj := by
  simp [AstFold.foldStaticReplacementSpec, AstFold.foldStaticReplacementSpecLeaf]

theorem entersBackFaceUp_applyTextChanges_empty (subj : StaticSubject) :
    HasTextChange.applyTextChanges #[] (StaticReplacementSpec.entersBackFaceUp subj) =
      .entersBackFaceUp subj := rfl

theorem mapStaticGameRule_cantTransform (tr : AstTransform) (subj : StaticSubject) :
    tr.mapStaticGameRule (.cantTransform subj) = .cantTransform (tr.mapStaticSubject subj) := rfl

/-! ### 2. CR 701.28a / 701.28c / 712.15 — In-Place Face Conversion (`Game.applyPermanentFaceEvent`) -/

namespace Game

/-- When the target object of a `.transformed` event is not present in `g`,
`applyPermanentFaceEvent` leaves `g` unchanged. -/
theorem applyPermanentFaceEvent_transformed_none (g : Game) (eo : EventObject) (nowBack : Bool)
    (hnone : findEventObjectIdx? g eo.id = none) :
    g.applyPermanentFaceEvent (.transformed eo nowBack) = g := by
  unfold applyPermanentFaceEvent
  dsimp only
  split
  · rename_i i h
    rw [hnone] at h
    cases h
  · rfl

/-- CR 701.28a / 701.28c / 701.28f / 712.7 / 712.15: Converting a double-faced permanent
flips its `printed` face in place (preserving `isToken` / `isModalDfc` and linking the
previous face back as `otherFace`), updates `status.transformed := nowBack`, increments
`transformCount`, and preserves object identity (`id`, `zone`, `owner`, `controller`,
`defaultController`, `attachedTo`, `attachedToPlayer`, `isCopy`, `timestamp`, `entryEventIdx`,
and all other `Status` fields). -/
theorem applyPermanentFaceEvent_transformed_flip (g : Game) (eo : EventObject) (nowBack : Bool)
    (i : Nat) (face : CardDef)
    (hidx : findEventObjectIdx? g eo.id = some i)
    (hflip : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).status.transformed ≠ nowBack)
    (hother : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).printed.otherFace = some face) :
    let hi := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let o := g.objects[i]'hi
    let g' := g.applyPermanentFaceEvent (.transformed eo nowBack)
    g'.objects.size = g.objects.size ∧
      ∃ hi' : i < g'.objects.size,
        let o' := g'.objects[i]'hi'
        o'.id = o.id ∧
        o'.zone = o.zone ∧
        o'.owner = o.owner ∧
        o'.controller = o.controller ∧
        o'.defaultController = o.defaultController ∧
        o'.attachedTo = o.attachedTo ∧
        o'.attachedToPlayer = o.attachedToPlayer ∧
        o'.isCopy = o.isCopy ∧
        o'.timestamp = o.timestamp ∧
        o'.entryEventIdx = o.entryEventIdx ∧
        o'.printed = { face with
          isToken := o.printed.isToken
          isModalDfc := o.printed.isModalDfc
          otherFace := some { o.printed with
            isToken := o.printed.isToken
            isModalDfc := o.printed.isModalDfc
            otherFace := none } } ∧
        o'.transformCount = o.transformCount + 1 ∧
        o'.status = { o.status with transformed := nowBack } := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
  have hne : ((g.objects[i]'hi).status.transformed != nowBack) = true := by
    cases h1 : (g.objects[i]'hi).status.transformed <;> cases h2 : nowBack <;> simp_all
  have hg' : g.applyPermanentFaceEvent (.transformed eo nowBack) =
      g.setObjectAt i
        { g.objects[i]'hi with
          printed := { face with
            isToken := (g.objects[i]'hi).printed.isToken
            isModalDfc := (g.objects[i]'hi).printed.isModalDfc
            otherFace := some { (g.objects[i]'hi).printed with
              isToken := (g.objects[i]'hi).printed.isToken
              isModalDfc := (g.objects[i]'hi).printed.isModalDfc
              otherFace := none } }
          transformCount := (g.objects[i]'hi).transformCount + 1
          status := { (g.objects[i]'hi).status with transformed := nowBack } }
        hi rfl rfl := by
    unfold applyPermanentFaceEvent
    dsimp only
    split
    · rename_i j h
      rw [hidx] at h
      cases h
      simp [hne, hother]
    · rename_i h
      rw [hidx] at h
      cases h
  have hsz : (g.applyPermanentFaceEvent (.transformed eo nowBack)).objects.size = g.objects.size := by
    rw [hg']; simp [setObjectAt]
  refine ⟨hsz, hsz.symm ▸ hi, ?_⟩
  simp [hg', setObjectAt]

/-- When `nowBack` already equals `o.status.transformed`, `applyPermanentFaceEvent` leaves
`printed` and `transformCount` unchanged. -/
theorem applyPermanentFaceEvent_transformed_same_face (g : Game) (eo : EventObject) (nowBack : Bool)
    (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i)
    (hsame : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).status.transformed = nowBack) :
    let hi := g.option_bind_findObjectIdx?_lt eo.id i hidx
    let o := g.objects[i]'hi
    let g' := g.applyPermanentFaceEvent (.transformed eo nowBack)
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').printed = o.printed ∧
      (g'.objects[i]'hi').transformCount = o.transformCount := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
  have hne : ((g.objects[i]'hi).status.transformed != nowBack) = false := by
    simp [hsame]
  have hg' : g.applyPermanentFaceEvent (.transformed eo nowBack) =
      g.setObjectAt i
        { g.objects[i]'hi with
          status := { (g.objects[i]'hi).status with transformed := nowBack } }
        hi rfl rfl := by
    unfold applyPermanentFaceEvent
    dsimp only
    split
    · rename_i j h
      rw [hidx] at h
      cases h
      simp [hne]
    · rename_i h
      rw [hidx] at h
      cases h
  have hsz : (g.applyPermanentFaceEvent (.transformed eo nowBack)).objects.size = g.objects.size := by
    rw [hg']; simp [setObjectAt]
  refine ⟨hsz.symm ▸ hi, ?_⟩
  simp [hg', setObjectAt]

/-- Every object slot other than the converting permanent is untouched by
`applyPermanentFaceEvent (.transformed ..)`. -/
theorem applyPermanentFaceEvent_transformed_other_slot (g : Game) (eo : EventObject) (nowBack : Bool)
    (i j : Nat) (hidx : findEventObjectIdx? g eo.id = some i)
    (hj : j < g.objects.size) (hne : j ≠ i) :
    let g' := g.applyPermanentFaceEvent (.transformed eo nowBack)
    ∃ hj' : j < g'.objects.size, g'.objects[j]'hj' = g.objects[j]'hj := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
  have hex : ∃ (o' : GameObject) (hid : (g.objects[i]'hi).id = o'.id)
      (hzone : (g.objects[i]'hi).zone = o'.zone),
      g.applyPermanentFaceEvent (.transformed eo nowBack) = g.setObjectAt i o' hi hid hzone := by
    unfold applyPermanentFaceEvent
    dsimp only
    split
    · rename_i k h
      rw [hidx] at h
      cases h
      refine ⟨_, ?_, ?_, rfl⟩ <;> rfl
    · rename_i h
      rw [hidx] at h
      cases h
  rcases hex with ⟨o', hid, hzone, hg'⟩
  have hsz : (g.applyPermanentFaceEvent (.transformed eo nowBack)).objects.size = g.objects.size := by
    rw [hg']; simp [setObjectAt]
  refine ⟨hsz.symm ▸ hj, ?_⟩
  simp [hg', setObjectAt, Array.getElem_set, Ne.symm hne]

/-- CR 701.28c / 712.15: Converting a permanent preserves all active continuous effects. -/
theorem applyPermanentFaceEvent_transformed_preserves_activeEffects (g : Game)
    (eo : EventObject) (nowBack : Bool) :
    (g.applyPermanentFaceEvent (.transformed eo nowBack)).activeEffects = g.activeEffects := by
  unfold applyPermanentFaceEvent
  dsimp only
  split
  · simp [setObjectAt]
  · rfl

/-- CR 701.28c / 712.15: Converting a permanent preserves all registered delayed triggers. -/
theorem applyPermanentFaceEvent_transformed_preserves_delayedTriggers (g : Game)
    (eo : EventObject) (nowBack : Bool) :
    (g.applyPermanentFaceEvent (.transformed eo nowBack)).delayedTriggers = g.delayedTriggers := by
  unfold applyPermanentFaceEvent
  dsimp only
  split
  · simp [setObjectAt]
  · rfl

/-! ### 3. CR 701.28b — Separation from Turning Face Up / Face Down -/

/-- CR 701.28b: A singleton `.transformed` batch sets `hasTransform = true` and leaves
`hasTurnedFaceUp = false`. -/
theorem BatchEventMask.ofBatch_singleton_transformed (turn : Nat) (eo : EventObject)
    (nowBack : Bool) (cause : EventCause) (b? : Option BatchId) (hasControlLost : Bool) :
    let m := BatchEventMask.ofBatch #[.rules turn (.permanent (.transformed eo nowBack)) cause b?] hasControlLost
    m.hasTransform = true ∧ m.hasTurnedFaceUp = false := by
  cases hasControlLost <;> exact ⟨rfl, rfl⟩

/-- CR 701.28b: A singleton `.turnedFaceUp` batch sets `hasTurnedFaceUp = true` and leaves
`hasTransform = false`. -/
theorem BatchEventMask.ofBatch_singleton_turnedFaceUp (turn : Nat) (eo : EventObject)
    (cause : EventCause) (b? : Option BatchId) (hasControlLost : Bool) :
    let m := BatchEventMask.ofBatch #[.rules turn (.permanent (.turnedFaceUp eo)) cause b?] hasControlLost
    m.hasTurnedFaceUp = true ∧ m.hasTransform = false := by
  cases hasControlLost <;> exact ⟨rfl, rfl⟩

/-- CR 701.28b: A singleton `.turnedFaceDown` batch sets neither `hasTransform` nor
`hasTurnedFaceUp`. -/
theorem BatchEventMask.ofBatch_singleton_turnedFaceDown (turn : Nat) (eo : EventObject)
    (cause : EventCause) (b? : Option BatchId) (hasControlLost : Bool) :
    let m := BatchEventMask.ofBatch #[.rules turn (.permanent (.turnedFaceDown eo)) cause b?] hasControlLost
    m.hasTransform = false ∧ m.hasTurnedFaceUp = false := by
  cases hasControlLost <;> exact ⟨rfl, rfl⟩

theorem patternCouldMatchMask_transformsInto_iff (m : BatchEventMask)
    (subj : ObjectPred) (fn? : Option String) (ip? : Option ObjectPred) :
    patternCouldMatchMask m (.transformsInto subj fn? ip?) = m.hasTransform := rfl

/-- CR 701.28b: A `"turned face up"` trigger pattern can never match a `.transformed` batch mask. -/
theorem patternCouldMatchMask_turnedFaceUp_on_transformed_false (turn : Nat) (eo : EventObject)
    (nowBack : Bool) (cause : EventCause) (b? : Option BatchId) (hasControlLost : Bool)
    (subj : ObjectPred) (actor? : Option PlayerFilter) :
    patternCouldMatchMask
      (BatchEventMask.ofBatch #[.rules turn (.permanent (.transformed eo nowBack)) cause b?] hasControlLost)
      (.turnedFaceUp subj actor?) = false := by
  cases hasControlLost <;> rfl

/-- CR 701.28b: A `"transforms/converts"` trigger pattern can never match a `.turnedFaceUp` batch mask. -/
theorem patternCouldMatchMask_transformsInto_on_turnedFaceUp_false (turn : Nat) (eo : EventObject)
    (cause : EventCause) (b? : Option BatchId) (hasControlLost : Bool)
    (subj : ObjectPred) (fn? : Option String) (ip? : Option ObjectPred) :
    patternCouldMatchMask
      (BatchEventMask.ofBatch #[.rules turn (.permanent (.turnedFaceUp eo)) cause b?] hasControlLost)
      (.transformsInto subj fn? ip?) = false := by
  cases hasControlLost <;> rfl

/-- CR 701.28b: A `"transforms/converts"` trigger pattern can never match a `.turnedFaceDown` batch mask. -/
theorem patternCouldMatchMask_transformsInto_on_turnedFaceDown_false (turn : Nat) (eo : EventObject)
    (cause : EventCause) (b? : Option BatchId) (hasControlLost : Bool)
    (subj : ObjectPred) (fn? : Option String) (ip? : Option ObjectPred) :
    patternCouldMatchMask
      (BatchEventMask.ofBatch #[.rules turn (.permanent (.turnedFaceDown eo)) cause b?] hasControlLost)
      (.transformsInto subj fn? ip?) = false := by
  cases hasControlLost <;> rfl

/-- CR 701.28b: `matchPermanentStatePattern` for `TriggerPattern.turnedFaceUp` produces zero
triggers when a permanent converts (`.transformed`). -/
theorem matchPermanentStatePattern_turnedFaceUp_on_transformed_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (actor? : Option PlayerFilter)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (nowBack : Bool) (cause : EventCause) (b? : Option BatchId) :
    matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.transformed eo nowBack)) cause b?]
      board src srcCtrl ab (.turnedFaceUp subj actor?) controlLostList = #[] := by
  simp [matchPermanentStatePattern]

/-- CR 701.28b: `matchPermanentStatePattern` for `TriggerPattern.transformsInto` produces zero
triggers when a permanent is turned face up (`.turnedFaceUp`). -/
theorem matchPermanentStatePattern_transformsInto_on_turnedFaceUp_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (fn? : Option String) (ip? : Option ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (cause : EventCause) (b? : Option BatchId) :
    matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.turnedFaceUp eo)) cause b?]
      board src srcCtrl ab (.transformsInto subj fn? ip?) controlLostList = #[] := by
  simp [matchPermanentStatePattern, GameEvent.change]

/-- CR 701.28b: `matchPermanentStatePattern` for `TriggerPattern.transformsInto` produces zero
triggers when a permanent is turned face down (`.turnedFaceDown`). -/
theorem matchPermanentStatePattern_transformsInto_on_turnedFaceDown_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (fn? : Option String) (ip? : Option ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (cause : EventCause) (b? : Option BatchId) :
    matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.turnedFaceDown eo)) cause b?]
      board src srcCtrl ab (.transformsInto subj fn? ip?) controlLostList = #[] := by
  simp [matchPermanentStatePattern, GameEvent.change]

/-! ### 4. CR 701.27f / 701.28a — `TriggerPattern.transformsInto` Name & Characteristic Matching -/

/-- Phased-out permanents never match `TriggerPattern.transformsInto`. -/
theorem matchPermanentStatePattern_transformsInto_phasedOut_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (fn? : Option String) (ip? : Option ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (nowBack : Bool) (cause : EventCause) (b? : Option BatchId)
    (hph : eo.phasedOut = true) :
    matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.transformed eo nowBack)) cause b?]
      board src srcCtrl ab (.transformsInto subj fn? ip?) controlLostList = #[] := by
  simp [matchPermanentStatePattern, GameEvent.change, hph]

/-- CR 701.27f / 701.28a: When a phased-in permanent converts (`.transformed`),
`TriggerPattern.transformsInto subj fn? ip?` fires exactly once if the post-conversion object
satisfies `fn?` (face name), `ip?` (specified characteristic), and `subj`. -/
theorem matchPermanentStatePattern_transformsInto_hit
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (fn? : Option String) (ip? : Option ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (nowBack : Bool) (cause : EventCause) (b? : Option BatchId)
    (hph : eo.phasedOut = false)
    (hname : fn?.all (fun nm => post.name (findTriggerEventObj post eo) == nm) = true)
    (hpred : ip?.all (fun p => post.evalTriggerPred src srcCtrl (findTriggerEventObj post eo) p) = true)
    (hsubj : post.evalTriggerPred src srcCtrl (findTriggerEventObj post eo) subj = true) :
    (matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.transformed eo nowBack)) cause b?]
      board src srcCtrl ab (.transformsInto subj fn? ip?) controlLostList).size = 1 := by
  simp [matchPermanentStatePattern, GameEvent.change, hph, hname, hpred, hsubj]

/-- CR 701.27f / 701.28a: `TriggerPattern.transformsInto` does not fire when the post-conversion
face name fails `fn?`. -/
theorem matchPermanentStatePattern_transformsInto_name_mismatch_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (nm : String) (ip? : Option ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (nowBack : Bool) (cause : EventCause) (b? : Option BatchId)
    (hmis : (post.name (findTriggerEventObj post eo) == nm) = false) :
    matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.transformed eo nowBack)) cause b?]
      board src srcCtrl ab (.transformsInto subj (some nm) ip?) controlLostList = #[] := by
  cases hph : eo.phasedOut <;>
    simp [matchPermanentStatePattern, GameEvent.change, hph, hmis]

/-- CR 701.27f / 701.28a: `TriggerPattern.transformsInto` does not fire when the post-conversion
object does not have the characteristic required by `intoPred?`. -/
theorem matchPermanentStatePattern_transformsInto_pred_mismatch_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (fn? : Option String) (p : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (turn : Nat) (eo : EventObject) (nowBack : Bool) (cause : EventCause) (b? : Option BatchId)
    (hmis : post.evalTriggerPred src srcCtrl (findTriggerEventObj post eo) p = false) :
    matchPermanentStatePattern pre post
      #[.rules turn (.permanent (.transformed eo nowBack)) cause b?]
      board src srcCtrl ab (.transformsInto subj fn? (some p)) controlLostList = #[] := by
  cases hph : eo.phasedOut <;>
    simp [matchPermanentStatePattern, GameEvent.change, hph, hmis]

/-! ### 5. CR 701.28a–b,d–g / 712.7 / 712.12a / 713.1c — `Game.transformPermanent` Guards -/

private theorem logMsg_objects (g : Game) (msg : String) :
    (g.logMsg msg).objects = g.objects := rfl

/-- Converting a missing source (`none`) does nothing and leaves `objects` unchanged. -/
theorem transformPermanent_none_source (g : Game) (ctrl : PlayerId)
    (cause : Option EventCause := none) :
    (g.transformPermanent ctrl none cause).objects = g.objects := by
  simp [transformPermanent, withSourceOnBattlefield, logMsg_objects]

/-- Converting an object that is no longer on the battlefield does nothing and leaves
`objects` unchanged. -/
theorem transformPermanent_not_on_battlefield_noop (g : Game) (ctrl : PlayerId)
    (oid : ObjectId) (o : GameObject) (cause : Option EventCause := none)
    (hfind : g.findObject? oid = some o) (hoff : o.isOnBattlefield = false) :
    (g.transformPermanent ctrl (some oid) cause).objects = g.objects := by
  simp [transformPermanent, withSourceOnBattlefield, hfind, hoff, logMsg_objects]

/-- CR 713.1c / 701.28a: A melded permanent cannot convert; `transformPermanent` does nothing
and leaves `objects` unchanged. -/
theorem transformPermanent_melded_noop (g : Game) (ctrl : PlayerId)
    (oid : ObjectId) (o : GameObject) (cause : Option EventCause := none)
    (hfind : g.findObject? oid = some o) (hbf : o.isOnBattlefield = true)
    (hmeld : o.meldCards.isSome = true) :
    (g.transformPermanent ctrl (some oid) cause).objects = g.objects := by
  simp [transformPermanent, withSourceOnBattlefield, hfind, hbf, hmeld, logMsg_objects]

/-- CR 701.28g: When a spell or ability states that a permanent can't transform (or can't
convert), `g.cantTransformFull o = true` prevents conversion and leaves `objects` unchanged. -/
theorem transformPermanent_cantTransform_noop (g : Game) (ctrl : PlayerId)
    (oid : ObjectId) (o : GameObject) (cause : Option EventCause := none)
    (hfind : g.findObject? oid = some o) (hbf : o.isOnBattlefield = true)
    (hmeld : o.meldCards.isSome = false)
    (hcant : g.cantTransformFull o = true) :
    (g.transformPermanent ctrl (some oid) cause).objects = g.objects := by
  simp [transformPermanent, withSourceOnBattlefield, hfind, hbf, hmeld, hcant, logMsg_objects]

/-- CR 701.28b / 712.12a: While face down, a double-faced permanent cannot convert;
`transformPermanent` does nothing and leaves `objects` unchanged. -/
theorem transformPermanent_faceDown_noop (g : Game) (ctrl : PlayerId)
    (oid : ObjectId) (o : GameObject) (cause : Option EventCause := none)
    (hfind : g.findObject? oid = some o) (hbf : o.isOnBattlefield = true)
    (hmeld : o.meldCards.isSome = false) (hcant : g.cantTransformFull o = false)
    (hfd : o.status.faceDown = true) :
    (g.transformPermanent ctrl (some oid) cause).objects = g.objects := by
  simp [transformPermanent, withSourceOnBattlefield, hfind, hbf, hmeld, hcant, hfd, logMsg_objects]

/-- CR 701.28f: If an activated, triggered, or delayed triggered ability of a permanent tries
to convert that permanent after it has already converted or transformed since the ability
was put onto the stack (or since the delayed trigger was created), `transformPermanent`
ignores the instruction and leaves `objects` unchanged. -/
theorem transformPermanent_alreadyTransformed_noop (g : Game) (ctrl : PlayerId)
    (oid : ObjectId) (o abObj : GameObject) (origCount : Nat)
    (cause : Option EventCause := none)
    (hfind : g.findObject? oid = some o) (hbf : o.isOnBattlefield = true)
    (hmeld : o.meldCards.isSome = false) (hcant : g.cantTransformFull o = false)
    (hfd : o.status.faceDown = false)
    (hres : g.resolvingAbility.bind g.findObject? = some abObj)
    (hsrc : abObj.sourceId = some o.id)
    (hcnt : abObj.sourceTransformCount? = some origCount)
    (hdiff : o.transformCount ≠ origCount) :
    (g.transformPermanent ctrl (some oid) cause).objects = g.objects := by
  have hoid : (o.id == o.id) = true := by cases o.id; exact Nat.beq_refl _
  have hsrcEq : (abObj.sourceId == some o.id) = true := by rw [hsrc]; exact hoid
  have hne : (o.transformCount != origCount) = true := by
    simp [bne_iff_ne, hdiff]
  simp [transformPermanent, withSourceOnBattlefield, hfind, hbf, hmeld, hcant, hfd,
    hres, hsrcEq, hcnt, hne, logMsg_objects]

/-- CR 701.28d / 712.7: If a spell or ability instructs a player to convert a permanent that
is not represented by a double-faced card or double-faced token (`o.printed.otherFace = none`),
nothing happens and `objects` is unchanged. -/
theorem transformPermanent_nonDfc_noop (g : Game) (ctrl : PlayerId)
    (oid : ObjectId) (o : GameObject) (cause : Option EventCause := none)
    (hfind : g.findObject? oid = some o) (hbf : o.isOnBattlefield = true)
    (hmeld : o.meldCards.isSome = false) (hcant : g.cantTransformFull o = false)
    (hfd : o.status.faceDown = false)
    (hres : g.resolvingAbility = none)
    (hnoface : o.printed.otherFace = none) :
    (g.transformPermanent ctrl (some oid) cause).objects = g.objects := by
  simp [transformPermanent, withSourceOnBattlefield, hfind, hbf, hmeld, hcant, hfd,
    hres, hnoface, logMsg_objects]

/-- CR 701.28e: If a spell or ability instructs a player to convert a permanent and the face
it would convert into is an instant or sorcery face, nothing happens and `objects` is unchanged. -/
theorem transformPermanent_instantOrSorceryBack_noop (g : Game) (ctrl : PlayerId)
    (oid : ObjectId) (o : GameObject) (face : CardDef) (cause : Option EventCause := none)
    (hfind : g.findObject? oid = some o) (hbf : o.isOnBattlefield = true)
    (hmeld : o.meldCards.isSome = false) (hcant : g.cantTransformFull o = false)
    (hfd : o.status.faceDown = false)
    (hres : g.resolvingAbility = none)
    (hother : o.printed.otherFace = some face)
    (his : face.types.any CardType.isInstantOrSorcery = true) :
    (g.transformPermanent ctrl (some oid) cause).objects = g.objects := by
  simp [transformPermanent, withSourceOnBattlefield, cardFaceIsInstantOrSorcery,
    CardDef.isInstantOrSorcery, hfind, hbf, hmeld, hcant, hfd,
    hres, hother, his, logMsg_objects]

/-- CR 701.28g: Any active `.gameRule (.cantTransform o.id)` continuous effect makes
`g.cantTransform o = true`. -/
theorem cantTransform_of_activeEffect (g : Game) (o : GameObject)
    (eid : EffectId) (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.gameRule (.cantTransform o.id) d) ∈ g.activeEffects)
    (hact : g.durationActive d = true) :
    g.cantTransform o = true := by
  unfold cantTransform
  rw [Bool.or_eq_true]
  right
  rw [Array.any_eq_true]
  obtain ⟨i, hi, hget⟩ := Array.mem_iff_getElem.mp hmem
  have hoid : (o.id == o.id) = true := by cases o.id; exact Nat.beq_refl _
  exact ⟨i, hi, by simp [hget, hoid, hact]⟩

/-- CR 701.28g: `g.cantTransform o = true` implies `g.cantTransformFull o = true`,
blocking both transform and convert. -/
theorem cantTransformFull_of_cantTransform (g : Game) (o : GameObject)
    (h : g.cantTransform o = true) :
    g.cantTransformFull o = true := by
  simp [cantTransformFull, h]

/-- CR 701.28f: When `registerDelayedTrigger` registers a delayed trigger whose `source` is
currently on the board as `cur`, it snapshots `cur.transformCount` onto the recorded
`DelayedTrigger.source` at creation time. -/
theorem registerDelayedTrigger_captures_live_transformCount (g : Game) (dt : DelayedTrigger)
    (s cur : GameObject)
    (halive : g.stillInGame dt.controller = true)
    (hsrc : dt.source = some s)
    (hfind : g.findObject? s.id = some cur) :
    ∃ dt',
      g.registerDelayedTrigger dt = g.record (GameEvent.delayedTriggerCreated g.turnNumber dt') ∧
      dt'.source.map (·.transformCount) = some cur.transformCount := by
  cases dt with
  | mk ctrl src kind cause stepEnv instr? minT maxT =>
    dsimp only at halive hsrc
    subst hsrc
    by_cases hne : (cur.transformCount != s.transformCount) = true
    · let s' : GameObject := { s with transformCount := cur.transformCount }
      refine ⟨DelayedTrigger.mk ctrl (some s') kind cause stepEnv instr? minT maxT, ?_, ?_⟩
      · unfold registerDelayedTrigger
        rw [halive]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hfind]
        dsimp only
        rw [ite_eq_left_iff.mpr (fun h => absurd hne h)]
      · simp [s']
    · have heq : cur.transformCount = s.transformCount := by
        have hfalse : (cur.transformCount != s.transformCount) = false := Bool.eq_false_iff.mpr hne
        simpa [bne_iff_ne] using hfalse
      refine ⟨DelayedTrigger.mk ctrl (some s) kind cause stepEnv instr? minT maxT, ?_, ?_⟩
      · unfold registerDelayedTrigger
        rw [halive]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hfind]
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      · simp [heq]

/-! ### 6. CR 701.28h / 701.27j / 712.11a–b / 616.1d — Entering the Battlefield Converted -/

end Game

/-- CR 616.1d: `.entersBackFaceUp` belongs to the `backFaceUp` replacement tier (applied after
control/copy and before auraHost/other). -/
theorem ReplacementKind.tier_entersBackFaceUp (tid : Option ObjectId) :
    (ReplacementKind.entersBackFaceUp tid).tier = .backFaceUp := rfl

namespace Game

theorem classifyReplKind_entersBackFaceUp (tid : Option ObjectId) :
    classifyReplKind (.entersBackFaceUp tid) = .entersBackFaceUp := rfl

/-- CR 616.1d: Two `.entersBackFaceUp` replacements on the same entering DFC commute without
spurious interactive ordering prompts. -/
theorem replacementPairCommutes_entersBackFaceUp (sa sb : ReplacementSpec)
    (tid1 tid2 : Option ObjectId)
    (ha : sa.kind = .entersBackFaceUp tid1) (hb : sb.kind = .entersBackFaceUp tid2) :
    replacementPairCommutes (.replacement sa) (.replacement sb) = true := by
  simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb]

theorem remapProposalRepKind_entersBackFaceUp (ro : ObjectId → ObjectId) (oid : Option ObjectId) :
    remapProposalRepKind ro (.entersBackFaceUp oid) = .entersBackFaceUp (oid.map ro) := rfl

theorem remapProposalDelayedKind_endStepReturn_preserves_enterTransformed
    (ro : ObjectId → ObjectId) (oid : ObjectId) (tapped : Bool)
    (under : Option PlayerId) (tappedIf? : Option ObjectPred)
    (ctrs : Array (CounterKind × Nat)) (ifUnder? : Option (ObjectId × CounterKind × Nat))
    (enterXform : Bool) :
    remapProposalDelayedKind ro
        (.endStepReturn oid tapped under tappedIf? ctrs ifUnder? enterXform) =
      .endStepReturn (ro oid) tapped under tappedIf? ctrs
        (ifUnder?.map fun (sid, k, n) => (ro sid, k, n)) enterXform := rfl

/-- CR 701.28h / 712.11a: `flipCandidateToBackFace` flips `printed` to `back`, preserves
`id`, `zone`, `owner`, `controller`, `isCopy`, `isToken`, and `isModalDfc`, links the front
face back as `otherFace`, and sets `status.transformed = true`. -/
theorem flipCandidateToBackFace_fields (cur : GameObject) (back : CardDef) :
    let res := flipCandidateToBackFace cur back
    res.id = cur.id ∧
    res.zone = cur.zone ∧
    res.owner = cur.owner ∧
    res.controller = cur.controller ∧
    res.isCopy = cur.isCopy ∧
    res.printed.name = back.name ∧
    res.printed.types = back.types ∧
    res.printed.isToken = cur.printed.isToken ∧
    res.printed.isModalDfc = (cur.printed.isModalDfc || back.isModalDfc) ∧
    res.printed.otherFace.isSome = true ∧
    res.status.transformed = true := by
  cases hfd : cur.status.faceDown <;>
    simp [flipCandidateToBackFace, hfd]

/-- CR 701.28h / 701.27j / 712.11b: When a double-faced card (or copy of a double-faced card)
with an instant or sorcery back face is flipped by `flipCandidateToBackFace`, the resulting
candidate has `printed.otherFace.isSome = true` and
`printed.types.any CardType.isInstantOrSorcery = true`, so the CR 701.28h / 712.11b guard
(`stayInOriginInstantOrSorcery`) triggers unconditionally (sending stack spells and stack
spell copies to their owner's graveyard as an exception to CR 712.10, and keeping non-stack
cards in their current zone). -/
theorem flipCandidateToBackFace_instantOrSorcery_back (cur : GameObject) (back : CardDef)
    (his : back.types.any CardType.isInstantOrSorcery = true) :
    let res := flipCandidateToBackFace cur back
    res.printed.otherFace.isSome = true ∧
    res.printed.types.any CardType.isInstantOrSorcery = true ∧
    res.isCopy = cur.isCopy := by
  simp [flipCandidateToBackFace, his]

end Game
end Mtg.Engine
