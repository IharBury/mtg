import Mtg.Engine.Card.AstTraverse
import Mtg.Engine.Card.CardDef
import Mtg.Engine.Proofs.Primitives

/-!
# Card AST, Layer-3 Text-Change, Targeting & `CardDef` Proofs (`Mtg.Engine.Proofs.CardAst`)

Non-precompiled Tier-B kernel-checked post-condition theorem suite for:
- `ExprFold` / `AstFold` preorder preservation (extensiveness) & default-fold identity
- `ExprTransform` / `AstTransform` default identity laws across Layer-1, Layer-2 & Layer-3 ASTs
- `HasTextChange` empty-change identity across all Card AST layers + non-empty Layer-3
  composition & preservation (`TextChange.applyColor`, `TextChange.applySubtype`,
  `ColorSet`, `TypeSetMod`, `ColorSetMod`, `StaticManaSpentInterest`)
- `Targeting` bounds & invariants (`CountRange.ofBounds_min_le_max`,
  `TargetSpec.resolveChosenXBounds_slots_size`, `TargetSpec.resolveEventAmountBounds_slots_size`,
  `TargetSpec.distinctPosGroups_lt_totalPositions`, `TargetSpec.slotAtPos?_some_lt`)
- `KeywordAbility.expand` CR 702.61b / 702.37e special-action separation
- `CardDef.beqCardDef` reflexivity and `CardDef.withKeyword` printed-characteristic preservation
-/

namespace Mtg.Engine

private theorem array_attach_map_id {α : Type} {xs : Array α} {f : { x : α // x ∈ xs } → α}
    (hf : ∀ x (hx : x ∈ xs), f ⟨x, hx⟩ = x) :
    xs.attach.map f = xs := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_map, Array.getElem_attach]
    exact hf xs[i] (Array.getElem_mem hi2)

private theorem array_map_id_of {α : Type} {xs : Array α} {f : α → α}
    (hf : ∀ x, f x = x) :
    xs.map f = xs := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_map]
    exact hf xs[i]

private theorem option_map_id_of {α : Type} {o : Option α} {f : α → α}
    (hf : ∀ x, f x = x) :
    o.map f = o := by
  cases o with
  | none => rfl
  | some x => simp [hf x]

/-! ### `ExprFold` Preorder Preservation (Extensiveness) & Default Identity -/

namespace ExprFold

/-- `f` respects a preorder `R` when every leaf/node callback is `R`-extensive. -/
structure Preserves {α : Type} (f : ExprFold α) (R : α → α → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ a b c, R a b → R b c → R a c
  onVar : ∀ v a, R a (f.onVar v a)
  onObjectRef : ∀ r a, R a (f.onObjectRef r a)
  onPlayerExpr : ∀ pe a, R a (f.onPlayerExpr pe a)
  onObjectPred : ∀ op a, R a (f.onObjectPred op a)
  onObjectExpr : ∀ oe a, R a (f.onObjectExpr oe a)
  onValueExpr : ∀ ve a, R a (f.onValueExpr ve a)
  onManaSpentPred : ∀ mp a, R a (f.onManaSpentPred mp a)
  onEventHistoryPred : ∀ hp a, R a (f.onEventHistoryPred hp a)
  onCondition : ∀ c a, R a (f.onCondition c a)

theorem default_preserves_eq {α : Type} : ({} : ExprFold α).Preserves Eq :=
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

theorem default_preserves_preorder {α : Type} (R : α → α → Prop)
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c) :
    ({} : ExprFold α).Preserves R :=
  { refl := hrefl
    trans := htrans
    onVar := fun _ a => hrefl a
    onObjectRef := fun _ a => hrefl a
    onPlayerExpr := fun _ a => hrefl a
    onObjectPred := fun _ a => hrefl a
    onObjectExpr := fun _ a => hrefl a
    onValueExpr := fun _ a => hrefl a
    onManaSpentPred := fun _ a => hrefl a
    onEventHistoryPred := fun _ a => hrefl a
    onCondition := fun _ a => hrefl a }

private theorem step_if {α : Type} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {a b c : α} {cond : Bool} (h1 : R a b) (h2 : R b c) :
    R a (if cond then b else c) := by
  cases cond
  · exact htrans a b c h1 h2
  · exact h1

theorem foldSubtypeRef_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (sr : SubtypeRef) :
    R acc (f.foldSubtypeRef acc sr) := by
  cases sr with
  | literal _ | chosenOnSource => exact h.refl acc
  | fromStep v => exact h.onVar v acc

theorem foldColorRef_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cr : ColorRef) :
    R acc (f.foldColorRef acc cr) := by
  cases cr with
  | literal _ | chosenOnSource | commanderIdentity => exact h.refl acc
  | fromStep v => exact h.onVar v acc

theorem foldParityRef_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pr : ParityRef) :
    R acc (f.foldParityRef acc pr) := by
  cases pr with
  | odd | even | chosenOnSource => exact h.refl acc
  | fromStep v => exact h.onVar v acc

theorem foldObjectRef_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : ObjectRef) :
    R acc (f.foldObjectRef acc r) := by
  unfold foldObjectRef
  apply step_if h.trans (h.onObjectRef r acc)
  cases r with
  | stepVar v => exact h.onVar v _
  | this | target _ | attachedHost | triggerSubject => exact h.refl _

theorem foldCastContextPred_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cp : CastContextPred) :
    R acc (f.foldCastContextPred acc cp) := by
  unfold foldCastContextPred
  apply step_if h.trans (foldObjectRef_rel h acc cp.objRef)
  cases cp with
  | manaSpentMatches mp _ => exact h.onManaSpentPred mp _
  | wasKicked _ | giftPromised _ | impendingPaid _ | teamworkPaid _
  | sneakPaid _ | beamMeUpPaid _ | evokePaid _ | castFrom _ _ _ | castDuringYourMainPhase _
  | hasXInManaCost _ => exact h.refl _

mutual

theorem foldPlayerFilter_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pf : PlayerFilter) :
    R acc (f.foldPlayerFilter acc pf) := by
  match pf with
  | ⟨_, pred⟩ =>
    unfold foldPlayerFilter
    exact foldPlayerPred_rel h acc pred
termination_by sizeOf pf

theorem foldPlayerPred_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (p : PlayerPred) :
    R acc (f.foldPlayerPred acc p) := by
  match p with
  | .any | .hasDesignation _ | .isMonarch | .isActivePlayer
  | .isDefendingPlayer | .isSeat _ | .thatPlayer =>
    unfold foldPlayerPred; exact h.refl acc
  | .all ps =>
    unfold foldPlayerPred
    exact f.foldArrayAttach_rel R h.refl h.trans ps acc _ (fun a p' hp' =>
      have : sizeOf p' < sizeOf (PlayerPred.all ps) := by
        have := Array.sizeOf_lt_of_mem hp'; simp only [PlayerPred.all.sizeOf_spec]; omega
      foldPlayerPred_rel h a p')
  | .anyOf ps =>
    unfold foldPlayerPred
    exact f.foldArrayAttach_rel R h.refl h.trans ps acc _ (fun a p' hp' =>
      have : sizeOf p' < sizeOf (PlayerPred.anyOf ps) := by
        have := Array.sizeOf_lt_of_mem hp'; simp only [PlayerPred.anyOf.sizeOf_spec]; omega
      foldPlayerPred_rel h a p')
  | .not inner =>
    unfold foldPlayerPred; exact foldPlayerPred_rel h acc inner
  | .metric _ _ rhs =>
    unfold foldPlayerPred; exact foldValueExpr_rel h acc rhs
  | .controls flt minC =>
    unfold foldPlayerPred
    exact step_if h.trans (foldObjectFilter_rel h acc flt) (foldValueExpr_rel h _ minC)
  | .matchesExpr who =>
    unfold foldPlayerPred; exact foldPlayerExpr_rel h acc who
  | .controlsMoreThan who pred =>
    unfold foldPlayerPred
    exact step_if h.trans (foldPlayerExpr_rel h acc who) (foldObjectPred_rel h _ pred)
termination_by sizeOf p

theorem foldPlayerExpr_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pe : PlayerExpr) :
    R acc (f.foldPlayerExpr acc pe) := by
  unfold foldPlayerExpr
  apply step_if h.trans (h.onPlayerExpr pe acc)
  match pe with
  | .you | .activePlayer | .defendingPlayer | .monarch | .target _ | .triggerPlayer _
  | .enchantedPlayer => exact h.refl _
  | .stepPlayers v | .stepSecondaryPlayers v => exact h.onVar v _
  | .controllerOf obj | .ownerOf obj => exact foldObjectExpr_rel h _ obj
  | .matching _ pred => exact foldPlayerPred_rel h _ pred
  | .chosenBy ch _ flt =>
    exact step_if h.trans (foldPlayerExpr_rel h _ ch) (foldPlayerFilter_rel h _ flt)
  | .randomPlayer flt => exact foldPlayerFilter_rel h _ flt
termination_by sizeOf pe

theorem foldCombatRolePred_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : CombatRolePred) :
    R acc (f.foldCombatRolePred acc r) := by
  match r with
  | .attacking | .attackingAlone | .blocking | .blocked | .unblocked =>
    unfold foldCombatRolePred; exact h.refl acc
  | .attackingPlayer who =>
    unfold foldCombatRolePred; exact foldPlayerExpr_rel h acc who
  | .blockingObject atk =>
    unfold foldCombatRolePred; exact foldObjectExpr_rel h acc atk
termination_by sizeOf r

theorem foldObjectOrPlayerExpr_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (e : ObjectOrPlayerExpr) :
    R acc (f.foldObjectOrPlayerExpr acc e) := by
  match e with
  | .object o => unfold foldObjectOrPlayerExpr; exact foldObjectExpr_rel h acc o
  | .player p => unfold foldObjectOrPlayerExpr; exact foldPlayerExpr_rel h acc p
  | .either o p =>
    unfold foldObjectOrPlayerExpr
    exact step_if h.trans (foldObjectExpr_rel h acc o) (foldPlayerExpr_rel h _ p)
termination_by sizeOf e

theorem foldRecipientFilter_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (rf : RecipientFilter) :
    R acc (f.foldRecipientFilter acc rf) := by
  match rf with
  | .any => unfold foldRecipientFilter; exact h.refl acc
  | .player pf => unfold foldRecipientFilter; exact foldPlayerFilter_rel h acc pf
  | .object of => unfold foldRecipientFilter; exact foldObjectFilter_rel h acc of
  | .playerOrObject pf of =>
    unfold foldRecipientFilter
    exact step_if h.trans (foldPlayerFilter_rel h acc pf) (foldObjectFilter_rel h _ of)
termination_by sizeOf rf

theorem foldZoneOwnerSpec_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (zo : ZoneOwnerSpec) :
    R acc (f.foldZoneOwnerSpec acc zo) := by
  unfold foldZoneOwnerSpec
  split
  · exact h.refl acc
  · match zo with
    | .any => exact h.refl acc
    | .matching pf => exact foldPlayerFilter_rel h acc pf
    | .ofPlayer pe => exact foldPlayerExpr_rel h acc pe
termination_by sizeOf zo

theorem foldZoneSetSpec_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (zs : ZoneSetSpec) :
    R acc (f.foldZoneSetSpec acc zs) := by
  match zs with
  | ⟨_, owner⟩ =>
    unfold foldZoneSetSpec
    exact foldZoneOwnerSpec_rel h acc owner
termination_by sizeOf zs

theorem foldObjectHistoryPred_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (hp : ObjectHistoryPred) :
    R acc (f.foldObjectHistoryPred acc hp) := by
  match hp with
  | .enteredThisTurn | .enteredFrom _ _ | .attackedThisTurn | .wasDealtDamageThisTurn
  | .wasDealtDamageByThisThisTurn
  | .putIntoGraveyardFromBattlefieldThisTurn | .putIntoGraveyardFromAnywhereThisTurn
  | .putIntoGraveyardFromLibraryThisTurn | .drawnThisTurn =>
    unfold foldObjectHistoryPred; exact h.refl acc
  | .dealtDamageThisTurn _ rec? _ =>
    unfold foldObjectHistoryPred
    match rec? with
    | none => exact h.refl acc
    | some r => exact step_if h.trans (h.refl acc) (foldRecipientFilter_rel h acc r)
  | .receivedCounterThisTurn _ byPlayer? =>
    unfold foldObjectHistoryPred
    match byPlayer? with
    | none => exact h.refl acc
    | some p => exact step_if h.trans (h.refl acc) (foldPlayerFilter_rel h acc p)
termination_by sizeOf hp

theorem foldObjectPred_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : ObjectPred) :
    R acc (f.foldObjectPred acc op) := by
  unfold foldObjectPred
  split
  · exact h.refl acc
  · apply step_if h.trans (h.onObjectPred op acc)
    match op with
    | .all ps =>
      exact f.foldArrayAttach_rel R h.refl h.trans ps _ _ (fun a p hp =>
        have : sizeOf p < sizeOf (ObjectPred.all ps) := by
          have := Array.sizeOf_lt_of_mem hp; simp only [ObjectPred.all.sizeOf_spec]; omega
        foldObjectPred_rel h a p)
    | .any ps =>
      exact f.foldArrayAttach_rel R h.refl h.trans ps _ _ (fun a p hp =>
        have : sizeOf p < sizeOf (ObjectPred.any ps) := by
          have := Array.sizeOf_lt_of_mem hp; simp only [ObjectPred.any.sizeOf_spec]; omega
        foldObjectPred_rel h a p)
    | .not p => exact foldObjectPred_rel h _ p
    | .hasType _ | .hasSupertype _ | .colorCount _ _ | .named _ | .hasKeyword _
    | .isToken _ | .isFaceDown _ | .isCopy _ | .isCommander | .isKind _
    | .tapped _ | .phasedOut _ | .hasDesignation _ | .wasCast | .castFrom _
    | .chosenAnchorIs _ => exact h.refl _
    | .hasSubtype sr => exact foldSubtypeRef_rel h _ sr
    | .hasColor cr => exact foldColorRef_rel h _ cr
    | .stat _ _ rhs | .counterCount _ _ rhs => exact foldValueExpr_rel h _ rhs
    | .statParity _ pr => exact foldParityRef_rel h _ pr
    | .combatRole r => exact foldCombatRolePred_rel h _ r
    | .sameAs r | .otherThan r => exact foldObjectRef_rel h _ r
    | .controlledBy pf | .ownedBy pf | .attachedToPlayer pf => exact foldPlayerFilter_rel h _ pf
    | .attachedTo host | .shares _ host => exact foldObjectExpr_rel h _ host
    | .hasAttachment flt => exact foldObjectFilter_rel h _ flt
    | .targets tgt => exact foldObjectOrPlayerExpr_rel h _ tgt
    | .history hp => exact foldObjectHistoryPred_rel h _ hp
termination_by sizeOf op

theorem foldObjectFilter_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (flt : ObjectFilter) :
    R acc (f.foldObjectFilter acc flt) := by
  match flt with
  | ⟨zones, pred⟩ =>
    unfold foldObjectFilter
    exact step_if h.trans (foldZoneSetSpec_rel h acc zones) (foldObjectPred_rel h _ pred)
termination_by sizeOf flt

theorem foldObjectExpr_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (oe : ObjectExpr) :
    R acc (f.foldObjectExpr acc oe) := by
  unfold foldObjectExpr
  apply step_if h.trans (h.onObjectExpr oe acc)
  match oe with
  | .this | .target _ | .allTargets | .attachedHost | .triggerSubject | .costPaidObjects =>
    exact h.refl _
  | .stepObjects v => exact h.onVar v _
  | .targetsOf o | .linkedExile o | .linkedObjects o | .extremum _ _ o =>
    exact foldObjectExpr_rel h _ o
  | .inZones zs pred =>
    exact step_if h.trans (foldZoneSetSpec_rel h _ zs) (foldObjectPred_rel h _ pred)
  | .topOfLibrary owner cnt =>
    exact step_if h.trans (foldPlayerExpr_rel h _ owner) (foldValueExpr_rel h _ cnt)
  | .filter objs pred =>
    exact step_if h.trans (foldObjectExpr_rel h _ objs) (foldObjectPred_rel h _ pred)
  | .union es =>
    exact f.foldArrayAttach_rel R h.refl h.trans es _ _ (fun a e he =>
      have : sizeOf e < sizeOf (ObjectExpr.union es) := by
        have := Array.sizeOf_lt_of_mem he; simp only [ObjectExpr.union.sizeOf_spec]; omega
      foldObjectExpr_rel h a e)
  | .diff a b =>
    exact step_if h.trans (foldObjectExpr_rel h _ a) (foldObjectExpr_rel h _ b)
termination_by sizeOf oe

theorem foldValueExpr_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ve : ValueExpr) :
    R acc (f.foldValueExpr acc ve) := by
  unfold foldValueExpr
  apply step_if h.trans (h.onValueExpr ve acc)
  match ve with
  | .const _ | .chosenX | .eventAmount | .targetCount | .chosenNumberOnSource => exact h.refl _
  | .stepMetric _ v => exact h.onVar v _
  | .objectStat _ o | .counterCount _ o | .aggregate _ _ o | .basicLandTypeCount o
  | .cardTypeCount o | .subtypeCount _ o | .colorCountAmong o | .manaSymbols _ o
  | .manaSpent o _ | .castCount _ o => exact foldObjectExpr_rel h _ o
  | .playerMetric _ who => exact foldPlayerExpr_rel h _ who
  | .maxControlled pf pred =>
    exact step_if h.trans (foldPlayerFilter_rel h _ pf) (foldObjectPred_rel h _ pred)
  | .countSacrificedThisTurn who pred _ =>
    exact step_if h.trans (foldPlayerExpr_rel h _ who) (foldObjectPred_rel h _ pred)
  | .binary _ a b =>
    exact step_if h.trans (foldValueExpr_rel h _ a) (foldValueExpr_rel h _ b)
termination_by sizeOf ve

end

theorem foldLibraryPosSpec_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pos : LibraryPosSpec) :
    R acc (f.foldLibraryPosSpec acc pos) := by
  cases pos with
  | top | bottom | bottomRandom | shuffledIn => exact h.refl acc
  | fromTop v => exact foldValueExpr_rel h acc v

theorem foldEventPattern_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pat : EventPattern) :
    R acc (f.foldEventPattern acc pat) := by
  cases pat with
  | permanentEntered p _ | permanentDied p _ | permanentLeftBattlefield p
  | permanentReturnedToHand p | attackedWith p _ | castSpell p
  | discardedCard p | exerted p => exact foldObjectPred_rel h acc p
  | drewCard _ | milledCard _ | gainedLife _ | lostLife _ | dealtDamage _ _
  | activatedLoyalty | beheld _ | proliferated | facedDilemma _ => exact h.refl acc

theorem foldEventHistoryPred_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (hp : EventHistoryPred) :
    R acc (f.foldEventHistoryPred acc hp) := by
  unfold foldEventHistoryPred
  apply step_if h.trans (h.onEventHistoryPred hp acc)
  cases hp with
  | scriedThisTurn who | surveilledThisTurn who => exact foldPlayerFilter_rel h _ who
  | eventOccurredThisTurn who pat | eventOccurredLastTurn who pat =>
    exact step_if h.trans (foldPlayerFilter_rel h _ who) (foldEventPattern_rel h _ pat)
  | nthResolutionThisTurn _ | optionalOnceUnusedThisTurn => exact h.refl _

theorem foldCondition_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : Condition) :
    R acc (f.foldCondition acc c) := by
  unfold foldCondition
  apply step_if h.trans (h.onCondition c acc)
  match c with
  | .cmp _ a b => exact step_if h.trans (foldValueExpr_rel h _ a) (foldValueExpr_rel h _ b)
  | .exists o | .allShare o _ => exact foldObjectExpr_rel h _ o
  | .forAll o p => exact step_if h.trans (foldObjectExpr_rel h _ o) (foldObjectPred_rel h _ p)
  | .playerPred w p => exact step_if h.trans (foldPlayerExpr_rel h _ w) (foldPlayerPred_rel h _ p)
  | .castPred cp => exact foldCastContextPred_rel h _ cp
  | .turnHistory hp => exact foldEventHistoryPred_rel h _ hp
  | .stepSucceeded v => exact h.onVar v _
  | .duringStep _ | .duringPhase _ | .isYourTurn | .isNight => exact h.refl _
  | .all cs =>
    exact f.foldArrayAttach_rel R h.refl h.trans cs _ _ (fun a c' hc' =>
      have : sizeOf c' < sizeOf (Condition.all cs) := by
        have := Array.sizeOf_lt_of_mem hc'; simp only [Condition.all.sizeOf_spec]; omega
      foldCondition_rel h a c')
  | .any cs =>
    exact f.foldArrayAttach_rel R h.refl h.trans cs _ _ (fun a c' hc' =>
      have : sizeOf c' < sizeOf (Condition.any cs) := by
        have := Array.sizeOf_lt_of_mem hc'; simp only [Condition.any.sizeOf_spec]; omega
      foldCondition_rel h a c')
  | .not inner => exact foldCondition_rel h _ inner
termination_by sizeOf c

theorem foldDurationExpr_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DurationExpr) :
    R acc (f.foldDurationExpr acc d) := by
  cases d with
  | untilEndOfTurn | untilEndOfCombat | untilEndOfStepOrPhase _
  | untilStepOrPhase _ | indefinite | perpetual => exact h.refl acc
  | untilNextTurnOf w | untilEndOfNextTurnOf w | whilePlayerHasCounter w _ =>
    exact foldPlayerExpr_rel h acc w
  | whileControlledBy o w =>
    exact step_if h.trans (foldObjectExpr_rel h acc o) (foldPlayerExpr_rel h _ w)
  | untilLeavesBattlefield o | whileHasCounter o _ | whileInZone o _ | whileTapped o =>
    exact foldObjectExpr_rel h acc o

theorem default_foldObjectPred {α : Type} (acc : α) (op : ObjectPred) :
    ({} : ExprFold α).foldObjectPred acc op = acc :=
  (foldObjectPred_rel default_preserves_eq acc op).symm

theorem default_foldObjectExpr {α : Type} (acc : α) (oe : ObjectExpr) :
    ({} : ExprFold α).foldObjectExpr acc oe = acc :=
  (foldObjectExpr_rel default_preserves_eq acc oe).symm

theorem default_foldValueExpr {α : Type} (acc : α) (ve : ValueExpr) :
    ({} : ExprFold α).foldValueExpr acc ve = acc :=
  (foldValueExpr_rel default_preserves_eq acc ve).symm

theorem default_foldCondition {α : Type} (acc : α) (c : Condition) :
    ({} : ExprFold α).foldCondition acc c = acc :=
  (foldCondition_rel default_preserves_eq acc c).symm

end ExprFold

/-! ### `AstFold` Preorder Preservation (Extensiveness) & Default Identity -/

namespace AstFold

/-- `f` respects a preorder `R` when its `ExprFold` and all Layer-2/3 callbacks are `R`-extensive. -/
structure Preserves {α : Type} (f : AstFold α) (R : α → α → Prop) : Prop where
  expr : f.expr.Preserves R
  onKeyword : ∀ kw a, R a (f.onKeyword kw a)
  onRecipientExpr : ∀ re a, R a (f.onRecipientExpr re a)
  onInstruction : ∀ instr a, R a (f.onInstruction instr a)

theorem default_preserves_eq {α : Type} : ({} : AstFold α).Preserves Eq :=
  { expr := ExprFold.default_preserves_eq
    onKeyword := fun _ _ => rfl
    onRecipientExpr := fun _ _ => rfl
    onInstruction := fun _ _ => rfl }

private theorem step_if {α : Type} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {a b c : α} {cond : Bool} (h1 : R a b) (h2 : R b c) :
    R a (if cond then b else c) := by
  cases cond
  · exact htrans a b c h1 h2
  · exact h1

private theorem step_sc {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) {a b c : α} (h1 : R a b) (h2 : R b c) :
    R a (if f.expr.shortCircuit b then b else c) := by
  cases f.expr.shortCircuit b
  · exact h.expr.trans a b c h1 h2
  · exact h1

theorem foldManaPoolPalette_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pal : ManaPoolPalette) :
    R acc (f.foldManaPoolPalette acc pal) := by
  cases pal with
  | explicit _ | anyColor | chosenColorOnSource | lastNotedManaType => exact h.expr.refl acc
  | commanderColorIdentity who => exact ExprFold.foldPlayerExpr_rel h.expr acc who
  | colorsAmong objs | typesLandsCouldProduce objs => exact ExprFold.foldObjectExpr_rel h.expr acc objs

theorem foldManaSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ms : ManaSpec) :
    R acc (f.foldManaSpec acc ms) := by
  cases ms with
  | sequence items =>
    exact f.expr.foldArray_rel R h.expr.refl h.expr.trans _
      (fun a (_, v) => ExprFold.foldValueExpr_rel h.expr a v) acc items
  | oneOf pal amt | combination pal amt =>
    exact step_if h.expr.trans (foldManaPoolPalette_rel h acc pal) (ExprFold.foldValueExpr_rel h.expr _ amt)
  | colorAmong pal _ => exact foldManaPoolPalette_rel h acc pal
  | oneOfEachColor objs => exact ExprFold.foldObjectExpr_rel h.expr acc objs

theorem foldManaProductionSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (m : ManaProductionSpec) :
    R acc (f.foldManaProductionSpec acc m) :=
  foldManaSpec_rel h acc m.spec

theorem foldCostCountSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : CostCountSpec) :
    R acc (f.foldCostCountSpec acc c) := by
  cases c with
  | anyNumber => exact h.expr.refl acc
  | count n | totalPowerAtLeast n | totalManaValueAtLeast n
  | totalManaSymbolsAtLeast _ n => exact ExprFold.foldValueExpr_rel h.expr acc n

theorem foldSelfOrFilter_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (s : SelfOrFilter) :
    R acc (f.foldSelfOrFilter acc s) := by
  cases s with
  | self => exact h.expr.refl acc
  | filter pred => exact ExprFold.foldObjectPred_rel h.expr acc pred

theorem foldDiscardCostTarget_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DiscardCostTarget) :
    R acc (f.foldDiscardCostTarget acc d) := by
  cases d with
  | self | hand | random => exact h.expr.refl acc
  | matching pred => exact ExprFold.foldObjectPred_rel h.expr acc pred

theorem foldCounterCostTarget_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : CounterCostTarget) :
    R acc (f.foldCounterCostTarget acc c) := by
  cases c with
  | self | payer => exact h.expr.refl acc
  | filter pred => exact ExprFold.foldObjectPred_rel h.expr acc pred

mutual

theorem foldCostItem_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (item : CostItem) :
    R acc (f.foldCostItem acc item) := by
  match item with
  | .mana _ | .loyalty _ | .tapSelf | .untapSelf | .payAnyLife | .behold _ | .forage =>
    unfold foldCostItem; exact h.expr.refl acc
  | .tapObjects cnt flt | .reveal cnt flt =>
    unfold foldCostItem
    exact step_if h.expr.trans (foldCostCountSpec_rel h acc cnt) (ExprFold.foldObjectPred_rel h.expr _ flt)
  | .payLife amt | .waterbend amt =>
    unfold foldCostItem; exact ExprFold.foldValueExpr_rel h.expr acc amt
  | .sacrifice cnt what | .removeCounters cnt _ what | .returnToHand cnt what =>
    unfold foldCostItem
    exact step_if h.expr.trans (foldCostCountSpec_rel h acc cnt) (foldSelfOrFilter_rel h _ what)
  | .discard cnt what =>
    unfold foldCostItem
    exact step_if h.expr.trans (foldCostCountSpec_rel h acc cnt) (foldDiscardCostTarget_rel h _ what)
  | .exile cnt zs what _ | .putOnLibrary cnt zs what _ =>
    unfold foldCostItem
    have h1 := step_sc h (foldCostCountSpec_rel h acc cnt) (ExprFold.foldZoneSetSpec_rel h.expr _ zs)
    exact step_if h.expr.trans h1 (foldSelfOrFilter_rel h _ what)
  | .putCounters cnt _ tgt =>
    unfold foldCostItem
    exact step_if h.expr.trans (ExprFold.foldValueExpr_rel h.expr acc cnt) (foldCounterCostTarget_rel h _ tgt)
  | .havePlayerDraw who cnt | .havePlayerGainLife who cnt =>
    unfold foldCostItem
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc who) (ExprFold.foldValueExpr_rel h.expr _ cnt)
  | .or choices =>
    unfold foldCostItem
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans choices acc _ (fun a c hc =>
      have : sizeOf c < sizeOf (CostItem.or choices) := by
        have := Array.sizeOf_lt_of_mem hc; simp only [CostItem.or.sizeOf_spec]; omega
      foldCostSpec_rel h a c)
termination_by sizeOf item

theorem foldCostSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cs : CostSpec) :
    R acc (f.foldCostSpec acc cs) := by
  match cs with
  | ⟨items, bv⟩ =>
    unfold foldCostSpec
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans items acc _ (fun a i hi =>
      have : sizeOf i < sizeOf (CostSpec.mk items bv) := by
        have := Array.sizeOf_lt_of_mem hi; simp; omega
      foldCostItem_rel h a i)
termination_by sizeOf cs

end

theorem foldAdditionalCostSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ac : AdditionalCostSpec) :
    R acc (f.foldAdditionalCostSpec acc ac) :=
  foldCostSpec_rel h acc ac.cost

theorem foldAlternativeCostSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ac : AlternativeCostSpec) :
    R acc (f.foldAlternativeCostSpec acc ac) :=
  step_if h.expr.trans (foldCostSpec_rel h acc ac.cost)
    (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ ac.condition?)

theorem foldQualityFilter_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (qf : QualityFilter) :
    R acc (f.foldQualityFilter acc qf) := by
  cases qf with
  | color c => exact ExprFold.foldColorRef_rel h.expr acc c
  | subtype s => exact ExprFold.foldSubtypeRef_rel h.expr acc s
  | objectPred p => exact ExprFold.foldObjectPred_rel h.expr acc p
  | cardType _ | multicolored => exact h.expr.refl acc

theorem foldProtectionQuality_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pq : ProtectionQuality) :
    R acc (f.foldProtectionQuality acc pq) := by
  cases pq with
  | color c => exact ExprFold.foldColorRef_rel h.expr acc c
  | subtype s => exact ExprFold.foldSubtypeRef_rel h.expr acc s
  | quality p => exact ExprFold.foldObjectPred_rel h.expr acc p
  | cardType _ | chosenCardType | everything | allColors | colorless => exact h.expr.refl acc

theorem foldKeywordAbility_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (kw : KeywordAbility) :
    R acc (f.foldKeywordAbility acc kw) := by
  unfold foldKeywordAbility
  apply step_if h.expr.trans (h.onKeyword kw acc)
  cases kw with
  | simple _ | toxic _ | gift _ | crew _ | teamwork _ | hideaway _
  | livingWeapon | assist | demonstrate | saddle _ | startYourEngines
  | vanishing _ | dredge _ => exact h.expr.refl _
  | hexproof q? => exact f.expr.foldOption_rel R h.expr.refl _ (foldQualityFilter_rel h) _ q?
  | ward c | kicker c | flashback c | morph c | impending _ c | sneak c
  | beamMeUp c | squad c | multikicker c | suspend _ c | replicate c
  | evoke c | escape c | overload c =>
    exact foldCostSpec_rel h _ c
  | protection q => exact foldProtectionQuality_rel h _ q
  | landwalk pred | champion pred => exact ExprFold.foldObjectPred_rel h.expr _ pred
  | affinity flt => exact ExprFold.foldObjectFilter_rel h.expr _ flt
  | equip pred c =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr _ pred) (foldCostSpec_rel h _ c)
  | cycling pred? c =>
    apply step_if h.expr.trans _ (foldCostSpec_rel h _ c)
    exact f.expr.foldOption_rel R h.expr.refl f.expr.foldObjectPred (ExprFold.foldObjectPred_rel h.expr) _ pred?

theorem foldGroupTargetConstraint_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (gc : GroupTargetConstraint) :
    R acc (f.foldGroupTargetConstraint acc gc) := by
  cases gc with
  | totalManaValueAtMost cap => exact ExprFold.foldValueExpr_rel h.expr acc cap
  | shareCharacteristic _ | distinctControllers | distinctNames | distinctCardTypes =>
    exact h.expr.refl acc

theorem foldRecipientPred_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (rp : RecipientPred) :
    R acc (f.foldRecipientPred acc rp) := by
  cases rp with
  | any => exact h.expr.refl acc
  | otherThan ref => exact ExprFold.foldObjectRef_rel h.expr acc ref
  | filtered op pf =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc op) (ExprFold.foldPlayerFilter_rel h.expr _ pf)

theorem foldTargetDomain_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (td : TargetDomain) :
    R acc (f.foldTargetDomain acc td) := by
  match td with
  | .object zs pred =>
    unfold foldTargetDomain
    exact step_if h.expr.trans (ExprFold.foldZoneSetSpec_rel h.expr acc zs) (ExprFold.foldObjectPred_rel h.expr _ pred)
  | .player pf => unfold foldTargetDomain; exact ExprFold.foldPlayerFilter_rel h.expr acc pf
  | .anyTarget rp => unfold foldTargetDomain; exact foldRecipientPred_rel h acc rp
  | .stackAbility ctrl src _ =>
    unfold foldTargetDomain
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc ctrl) (ExprFold.foldObjectPred_rel h.expr _ src)
  | .anyOf ds =>
    unfold foldTargetDomain
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans ds acc _ (fun a d hd =>
      have : sizeOf d < sizeOf (TargetDomain.anyOf ds) := by
        have := Array.sizeOf_lt_of_mem hd; simp only [TargetDomain.anyOf.sizeOf_spec]; omega
      foldTargetDomain_rel h a d)
termination_by sizeOf td

theorem foldTargetSlot_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (sl : TargetSlot) :
    R acc (f.foldTargetSlot acc sl) := by
  unfold foldTargetSlot
  have h1 := foldTargetDomain_rel h acc sl.domain
  have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl (fun a (_, v) => f.expr.foldValueExpr a v) (fun a (_, v) => ExprFold.foldValueExpr_rel h.expr a v) _ sl.division?)
  have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (foldGroupTargetConstraint_rel h) _ sl.groupConstraint?)
  have h4 := h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ sl.forEach?)
  have h5 := h.expr.trans _ _ _ h4 (f.expr.foldOption_rel R h.expr.refl (fun a (c, d) =>
    let a := f.expr.foldCondition a c
    if f.expr.shortCircuit a then a else f.foldTargetDomain a d) (fun a (c, d) =>
    step_sc h (ExprFold.foldCondition_rel h.expr a c) (foldTargetDomain_rel h _ d)) _ sl.altDomainIf?)
  have h6 := h.expr.trans _ _ _ h5 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ sl.onlyIf?)
  exact h.expr.trans _ _ _ h6 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ sl.xBound?)

theorem foldCrossSlotRelation_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : CrossSlotRelation) :
    R acc (f.foldCrossSlotRelation acc r) := by
  cases r with
  | distinct => exact h.expr.refl acc
  | group gc => exact foldGroupTargetConstraint_rel h acc gc

theorem foldCrossSlotConstraint_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : CrossSlotConstraint) :
    R acc (f.foldCrossSlotConstraint acc c) :=
  foldCrossSlotRelation_rel h acc c.relation

theorem foldTargetSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ts : TargetSpec) :
    R acc (f.foldTargetSpec acc ts) := by
  unfold foldTargetSpec
  have h1 := f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldTargetSlot_rel h) acc ts.slots
  exact step_if h.expr.trans h1
    (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldCrossSlotConstraint_rel h) _ ts.crossSlotConstraints)

theorem foldTurnOwnerSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (t : TurnOwnerSpec) :
    R acc (f.foldTurnOwnerSpec acc t) := by
  cases t with
  | player pf => exact ExprFold.foldPlayerFilter_rel h.expr acc pf
  | controllerOf oe => exact ExprFold.foldObjectExpr_rel h.expr acc oe
  | enchantedPlayer => exact h.expr.refl acc

theorem foldZoneEndpointSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (z : ZoneEndpointSpec) :
    R acc (f.foldZoneEndpointSpec acc z) := by
  cases z with
  | any | notIn _ => exact h.expr.refl acc
  | inZones zs => exact ExprFold.foldZoneSetSpec_rel h.expr acc zs

theorem foldAttackTargetFilter_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (a : AttackTargetFilter) :
    R acc (f.foldAttackTargetFilter acc a) := by
  cases a with
  | any => exact h.expr.refl acc
  | player pf | playerOrPlaneswalker pf => exact ExprFold.foldPlayerFilter_rel h.expr acc pf

theorem foldTargetSubjectFilter_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (t : TargetSubjectFilter) :
    R acc (f.foldTargetSubjectFilter acc t) := by
  cases t with
  | playerOrPermanent => exact h.expr.refl acc
  | object pred => exact ExprFold.foldObjectPred_rel h.expr acc pred

theorem foldTriggerPattern_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (tp : TriggerPattern) :
    R acc (f.foldTriggerPattern acc tp) := by
  match tp with
  | .zoneChange subj fromZ toZ _ actor? causedBy? =>
    unfold foldTriggerPattern
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc subj) (foldZoneEndpointSpec_rel h _ fromZ)
    have h2 := step_sc h h1 (foldZoneEndpointSpec_rel h _ toZ)
    have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ actor?)
    exact h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ causedBy?)
  | .createTokens who p | .sacrifice who p | .discard who p _
  | .activateAbility who p _ _ | .copySpell who p | .playLand who p =>
    unfold foldTriggerPattern
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc who) (ExprFold.foldObjectPred_rel h.expr _ p)
  | .drawCard who _ _ | .gainLife who | .playerAction who _ =>
    unfold foldTriggerPattern; exact ExprFold.foldPlayerFilter_rel h.expr acc who
  | .loseLife who _ fromCtrl? =>
    unfold foldTriggerPattern
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc who)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ fromCtrl?)
  | .becomesTapped subj _ _ _ | .becomesUntapped subj | .phasesOut subj
  | .blocks subj | .becomesBlocked subj | .exerts subj
  | .spellCountered subj | .stackObjectResolves subj | .abilityTriggers subj
  | .lastCounterRemoved _ subj =>
    unfold foldTriggerPattern; exact ExprFold.foldObjectPred_rel h.expr acc subj
  | .becomesUnattached att host | .championed att host =>
    unfold foldTriggerPattern
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc att) (ExprFold.foldObjectPred_rel h.expr _ host)
  | .controlLost subj fc =>
    unfold foldTriggerPattern
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc subj) (ExprFold.foldPlayerFilter_rel h.expr _ fc)
  | .putCounters putter? _ subj =>
    unfold foldTriggerPattern
    have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) acc putter?
    exact step_if h.expr.trans h1 (ExprFold.foldObjectPred_rel h.expr _ subj)
  | .attacks att tgt _ _ _ =>
    unfold foldTriggerPattern
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc att) (foldAttackTargetFilter_rel h _ tgt)
  | .damageDealt src rec _ _ _ _ =>
    unfold foldTriggerPattern
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc src) (ExprFold.foldRecipientFilter_rel h.expr _ rec)
  | .castSpell caster sp _ manaSpent? _ _ tgt? _ duringTurnOf? _ =>
    unfold foldTriggerPattern
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc caster) (ExprFold.foldObjectPred_rel h.expr _ sp)
    have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl (fun a mp => f.expr.onManaSpentPred mp a) (fun a mp => h.expr.onManaSpentPred mp a) _ manaSpent?)
    have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldRecipientFilter_rel h.expr) _ tgt?)
    exact h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ duringTurnOf?)
  | .becomesTarget subj byCtrl _ =>
    unfold foldTriggerPattern
    exact step_if h.expr.trans (foldTargetSubjectFilter_rel h acc subj) (ExprFold.foldPlayerFilter_rel h.expr _ byCtrl)
  | .stepBegins _ whoseTurn _ =>
    unfold foldTriggerPattern; exact foldTurnOwnerSpec_rel h acc whoseTurn
  | .whenCond inner cond =>
    unfold foldTriggerPattern
    exact step_if h.expr.trans (foldTriggerPattern_rel h acc inner) (ExprFold.foldCondition_rel h.expr _ cond)
  | .or a b =>
    unfold foldTriggerPattern
    exact step_if h.expr.trans (foldTriggerPattern_rel h acc a) (foldTriggerPattern_rel h _ b)
termination_by sizeOf tp

theorem foldActivationMechanicTag_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (t : ActivationMechanicTag) :
    R acc (f.foldActivationMechanicTag acc t) := by
  cases t with
  | equip pred? => exact f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) acc pred?
  | cycling _ | boast | powerUp | exhaust | crew _ | saddle _ | station | loyalty =>
    exact h.expr.refl acc

theorem foldActivationCostReduction_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : ActivationCostReduction) :
    R acc (f.foldActivationCostReduction acc r) :=
  h.expr.trans _ _ _ (ExprFold.foldValueExpr_rel h.expr acc r.amount)
    (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ r.condition?)

theorem foldCdaSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : CdaSpec) :
    R acc (f.foldCdaSpec acc c) := by
  cases c with
  | setPT p? t? =>
    exact h.expr.trans _ _ _ (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) acc p?)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ t?)
  | setTypes _ | allCreatureTypes | setColors _ => exact h.expr.refl acc

theorem foldStaticSubject_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (s : StaticSubject) :
    R acc (f.foldStaticSubject acc s) := by
  cases s with
  | self => exact h.expr.refl acc
  | matching flt => exact ExprFold.foldObjectFilter_rel h.expr acc flt

theorem foldStaticPlayerRule_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : StaticPlayerRule) :
    R acc (f.foldStaticPlayerRule acc r) := by
  cases r with
  | maxHandSize w _ | additionalLands w _ | cantGainLife w | cantLoseGame w
  | dontLoseForZeroLife w | cantWinGame w | cantAttack w | lifeTotalCantChange w
  | gainDesignation w _ | controlPlayer w | cantActivateAbilities w
  | playWithHandRevealed w | skipStep w _ | cantPlayLands w
  | spendManaAsAnyColor w _ _ => exact ExprFold.foldPlayerFilter_rel h.expr acc w
  | hexproof w q? =>
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (foldQualityFilter_rel h) _ q?)
  | protectionFrom w q =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (foldProtectionQuality_rel h _ q)
  | cantCastSpells w p | cantSacrifice w p | maxSpellsPerTurn w _ p =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
  | activateAsThoughHaste w sc =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectFilter_rel h.expr _ sc)
  | extraAbilityActivation tag sc _ =>
    exact step_if h.expr.trans (foldActivationMechanicTag_rel h acc tag) (ExprFold.foldObjectFilter_rel h.expr _ sc)
  | forbidAbilityActivation w tag =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (foldActivationMechanicTag_rel h _ tag)

theorem foldRulebreakerSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : RulebreakerSpec) :
    R acc (f.foldRulebreakerSpec acc r) := by
  cases r with
  | anyColorIdentity pred _ | extraColorFor pred _ => exact ExprFold.foldObjectPred_rel h.expr acc pred
  | noMaxDeckSize => exact h.expr.refl acc

theorem foldStaticPlayRule_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : StaticPlayRule) :
    R acc (f.foldStaticPlayRule acc r) := by
  cases r with
  | lookAtTopOfLibrary w _ => exact ExprFold.foldPlayerFilter_rel h.expr acc w
  | mayPlayFrom w _ p _ _ _ _ _ _ _ _ _ zo? =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ zo?)
  | castAsThoughFlash w p _ _ | nextSpellCantBeCountered w p | activateLoyaltyAsInstant w p =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
  | spellCantBeCountered p? =>
    exact f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) acc p?
  | grantKeywordToSpells w p kw _ _ _ =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
    exact step_if h.expr.trans h1 (foldKeywordAbility_rel h _ kw)
  | grantEscape w p cs =>
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
    exact step_if h.expr.trans h1 (foldCostSpec_rel h _ cs)
  | castRestriction c => exact ExprFold.foldCondition_rel h.expr acc c
  | rulebreaker spec => exact foldRulebreakerSpec_rel h acc spec
  | mayBeginOnBattlefield | canBeCommander => exact h.expr.refl acc

theorem foldStaticCombatRule_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : StaticCombatRule) :
    R acc (f.foldStaticCombatRule acc r) := by
  cases r with
  | cantAttack s | cantAttackAlone s | attacksEachCombatIfAble s | goaded s
  | mayExertAsItAttacks s _ | attackDespiteDefender s | maxAttackersPerPermanent s _
  | cantAttackPlayerAlreadyAttackedThisTurn s
  | cantBeBlocked s | minBlockers s _ | maxBlockers s _
  | assignNegativePowerAsPositive s => exact foldStaticSubject_rel h acc s
  | maxAttackersEachCombat _ | maxBlockersEachCombat _ => exact h.expr.refl acc
  | maxAttackersAtPlayer df _ | maxBlockersPerPlayer df _ =>
    exact ExprFold.foldPlayerFilter_rel h.expr acc df
  | cantAttackUnless s c =>
    exact step_if h.expr.trans (foldStaticSubject_rel h acc s) (ExprFold.foldCondition_rel h.expr _ c)
  | attackTax ap df cs =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc ap) (ExprFold.foldPlayerFilter_rel h.expr _ df)
    exact step_if h.expr.trans h1 (foldCostSpec_rel h _ cs)
  | attackPlaneswalkerTax ap pp cs =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc ap) (ExprFold.foldObjectPred_rel h.expr _ pp)
    exact step_if h.expr.trans h1 (foldCostSpec_rel h _ cs)
  | cantAttackPlayer ap df pw? _ =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc ap) (ExprFold.foldPlayerFilter_rel h.expr _ df)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ pw?)
  | cantBlock s c? =>
    exact h.expr.trans _ _ _ (foldStaticSubject_rel h acc s)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ c?)
  | cantBlockMatching bp ap =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc bp) (ExprFold.foldObjectPred_rel h.expr _ ap)
  | cantBeBlockedBy s bp =>
    exact step_if h.expr.trans (foldStaticSubject_rel h acc s) (ExprFold.foldObjectPred_rel h.expr _ bp)
  | assignCombatDamageByToughness sc _ | mayAssignDamageAsUnblocked sc =>
    exact ExprFold.foldObjectFilter_rel h.expr acc sc

theorem foldStaticTriggerRule_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : StaticTriggerRule) :
    R acc (f.foldStaticTriggerRule acc r) := by
  cases r with
  | extraTrigger sc _ ev? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectFilter_rel h.expr acc sc)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldEventPattern_rel h.expr) _ ev?)
  | suppressEnteringTriggers sc => exact ExprFold.foldObjectFilter_rel h.expr acc sc

theorem foldStaticGameRule_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : StaticGameRule) :
    R acc (f.foldStaticGameRule acc r) := by
  cases r with
  | doesntUntapDuringUntapStep s c? =>
    exact h.expr.trans _ _ _ (foldStaticSubject_rel h acc s)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ c?)
  | untapDuringOthersUntapStep sc | cantPhaseIn sc
  | planeswalkersSurviveZeroLoyalty sc | cantHaveCountersPutOn sc _ =>
    exact ExprFold.foldObjectFilter_rel h.expr acc sc
  | mayChooseNotToUntap s | cantBecomeUntapped s
  | crewStationPowerMultiplier s _ | cantBeBeamedUp s | cantBeRegenerated s =>
    exact foldStaticSubject_rel h acc s
  | cantBeTargetedBy s sp ctrl _ =>
    have h1 := step_sc h (foldStaticSubject_rel h acc s) (ExprFold.foldObjectPred_rel h.expr _ sp)
    exact step_if h.expr.trans h1 (ExprFold.foldPlayerFilter_rel h.expr _ ctrl)
  | lockNonManaDuringPhase _ w | legendRuleDisabled w => exact ExprFold.foldPlayerFilter_rel h.expr acc w

theorem foldCostTargetSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : CostTargetSpec) :
    R acc (f.foldCostTargetSpec acc c) := by
  cases c with
  | thisSpell => exact h.expr.refl acc
  | spells caster pred _ _ _ _ _ _ =>
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc caster) (ExprFold.foldObjectPred_rel h.expr _ pred)
  | abilities act tag? sc tgt? _ =>
    have h1 := h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc act)
      (f.expr.foldOption_rel R h.expr.refl _ (foldActivationMechanicTag_rel h) _ tag?)
    have h2 := step_sc h h1 (ExprFold.foldObjectFilter_rel h.expr _ sc)
    exact h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ tgt?)

theorem foldCostModification_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (m : CostModification) :
    R acc (f.foldCostModification acc m) := by
  cases m with
  | reduceGeneric v | increaseGeneric v => exact ExprFold.foldValueExpr_rel h.expr acc v
  | alternativeFree => exact h.expr.refl acc
  | alternativeCost cs => exact foldCostSpec_rel h acc cs

theorem foldRuleModification_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (rm : RuleModification) :
    R acc (f.foldRuleModification acc rm) := by
  match rm with
  | .player r => unfold foldRuleModification; exact foldStaticPlayerRule_rel h acc r
  | .play r => unfold foldRuleModification; exact foldStaticPlayRule_rel h acc r
  | .combat r => unfold foldRuleModification; exact foldStaticCombatRule_rel h acc r
  | .trigger r => unfold foldRuleModification; exact foldStaticTriggerRule_rel h acc r
  | .game r => unfold foldRuleModification; exact foldStaticGameRule_rel h acc r
  | .costMod tgt mod _ =>
    unfold foldRuleModification
    exact step_if h.expr.trans (foldCostTargetSpec_rel h acc tgt) (foldCostModification_rel h _ mod)
  | .all rs =>
    unfold foldRuleModification
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans rs acc _ (fun a r hr =>
      have : sizeOf r < sizeOf (RuleModification.all rs) := by
        have := Array.sizeOf_lt_of_mem hr; simp only [RuleModification.all.sizeOf_spec]; omega
      foldRuleModification_rel h a r)
termination_by sizeOf rm

theorem foldDestOwnerSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DestOwnerSpec) :
    R acc (f.foldDestOwnerSpec acc d) := by
  cases d with
  | controller | owner => exact h.expr.refl acc
  | player who => exact ExprFold.foldPlayerExpr_rel h.expr acc who

theorem foldDestZoneSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DestZoneSpec) :
    R acc (f.foldDestZoneSpec acc d) := by
  cases d with
  | graveyard | exile => exact h.expr.refl acc
  | battlefield u | hand u => exact foldDestOwnerSpec_rel h acc u
  | library u pos _ =>
    exact step_if h.expr.trans (foldDestOwnerSpec_rel h acc u) (ExprFold.foldLibraryPosSpec_rel h.expr _ pos)

theorem foldGrantPlayPermSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (g : GrantPlayPermSpec) :
    R acc (f.foldGrantPlayPermSpec acc g) := by
  unfold foldGrantPlayPermSpec
  have h1 := ExprFold.foldDurationExpr_rel h.expr acc g.duration
  have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ g.maxTotalManaValue?)
  have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ g.condition?)
  have h4 := h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ g.filter?)
  exact h.expr.trans _ _ _ h4 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ g.beneficiary?)

theorem foldDelayedReturnSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DelayedReturnSpec) :
    R acc (f.foldDelayedReturnSpec acc d) := by
  cases d with
  | immediately _ u | atNextEndStep _ u | returnThenExileAtEndStep _ u =>
    exact foldDestOwnerSpec_rel h acc u
  | returnIfThenExileAtEndStep p _ u =>
    exact step_if h.expr.trans (ExprFold.foldObjectPred_rel h.expr acc p) (foldDestOwnerSpec_rel h _ u)

theorem foldExprCountRange_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : ExprCountRange) :
    R acc (f.foldExprCountRange acc c) := by
  cases c with
  | exact n | upTo n => exact ExprFold.foldValueExpr_rel h.expr acc n
  | between lo hi =>
    exact step_if h.expr.trans (ExprFold.foldValueExpr_rel h.expr acc lo) (ExprFold.foldValueExpr_rel h.expr _ hi)
  | anyNumber => exact h.expr.refl acc

theorem foldMoveChoiceSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : MoveChoiceSpec) :
    R acc (f.foldMoveChoiceSpec acc c) := by
  unfold foldMoveChoiceSpec
  have h1 := step_sc h (foldDestOwnerSpec_rel h acc c.chooser) (foldExprCountRange_rel h _ c.count)
  have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ c.filter?)
  have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (foldGroupTargetConstraint_rel h) _ c.groupConstraint?)
  exact h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ c.unlessMatching?)

theorem foldMoveMods_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (m : MoveMods) :
    R acc (f.foldMoveMods acc m) := by
  unfold foldMoveMods
  have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) acc m.attachTo?
  have h2 := h.expr.trans _ _ _ h1 (f.expr.foldArray_rel R h.expr.refl h.expr.trans (fun a (_, v) => f.expr.foldValueExpr a v)
    (fun a (_, v) => ExprFold.foldValueExpr_rel h.expr a v) _ m.enterCounters)
  have h3 := h.expr.trans _ _ _ h2 (f.expr.foldArray_rel R h.expr.refl h.expr.trans
    (fun a (p, _, v) =>
      let a := f.expr.foldObjectPred a p
      if f.expr.shortCircuit a then a else f.expr.foldValueExpr a v)
    (fun a (p, _, v) => step_sc h (ExprFold.foldObjectPred_rel h.expr a p) (ExprFold.foldValueExpr_rel h.expr _ v)) _ m.enterCountersIf)
  have h4 := h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (foldDelayedReturnSpec_rel h) _ m.delayedReturn?)
  have h5 := h.expr.trans _ _ _ h4 (f.expr.foldOption_rel R h.expr.refl _ (foldGrantPlayPermSpec_rel h) _ m.grantPlayPerm?)
  have h6 := h.expr.trans _ _ _ h5 (f.expr.foldOption_rel R h.expr.refl _ (foldMoveChoiceSpec_rel h) _ m.choice?)
  exact h.expr.trans _ _ _ h6 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) _ m.enterKeywords)

theorem foldDelayedTokenAction_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DelayedTokenAction) :
    R acc (f.foldDelayedTokenAction acc d) := by
  cases d with
  | sacrificeAtEndStep | exileAtEndStep | exileAtEndOfCombat => exact h.expr.refl acc
  | sacrificeAtEndStepUnless c => exact ExprFold.foldCondition_rel h.expr acc c

theorem foldEnterMods_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (m : EnterMods) :
    R acc (f.foldEnterMods acc m) := by
  unfold foldEnterMods
  have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) acc m.attackingPlayer?
  have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ m.attachTo?)
  have h3 := h.expr.trans _ _ _ h2 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ m.attachToPlayer?)
  have h4 := h.expr.trans _ _ _ h3 (f.expr.foldArray_rel R h.expr.refl h.expr.trans (fun a (_, v) => f.expr.foldValueExpr a v)
    (fun a (_, v) => ExprFold.foldValueExpr_rel h.expr a v) _ m.counters)
  have h5 := h.expr.trans _ _ _ h4 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) _ m.grantKeywordsUntilEot)
  exact h.expr.trans _ _ _ h5 (f.expr.foldOption_rel R h.expr.refl _ (foldDelayedTokenAction_rel h) _ m.delayedAction?)

theorem foldRecipientExpr_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : RecipientExpr) :
    R acc (f.foldRecipientExpr acc r) := by
  unfold foldRecipientExpr
  apply step_if h.expr.trans (h.onRecipientExpr r acc)
  cases r with
  | objects o => exact ExprFold.foldObjectExpr_rel h.expr _ o
  | players p => exact ExprFold.foldPlayerExpr_rel h.expr _ p
  | both o p => exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr _ o) (ExprFold.foldPlayerExpr_rel h.expr _ p)
  | targetSlot _ | allTargets => exact h.expr.refl _

theorem foldDamageOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : DamageOp) :
    R acc (f.foldDamageOp acc op) := by
  cases op with
  | deal src to amt _ =>
    have h1 := step_sc h (ExprFold.foldObjectExpr_rel h.expr acc src) (foldRecipientExpr_rel h _ to)
    exact step_if h.expr.trans h1 (ExprFold.foldValueExpr_rel h.expr _ amt)
  | fight a b _ =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc a) (ExprFold.foldObjectExpr_rel h.expr _ b)

theorem foldLifeOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : LifeOp) :
    R acc (f.foldLifeOp acc op) := by
  cases op with
  | gain w a | lose w a | set w a =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldValueExpr_rel h.expr _ a)

theorem foldCounterModifyMode_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (m : CounterModifyMode) :
    R acc (f.foldCounterModifyMode acc m) := by
  cases m with
  | put _ c | distribute _ c => exact ExprFold.foldValueExpr_rel h.expr acc c
  | remove _ c => exact foldExprCountRange_rel h acc c
  | moveAll src _ | moveOne src _ | copyFromLki src | copyMissingKeywords src =>
    exact ExprFold.foldObjectExpr_rel h.expr acc src
  | double _ | putAnotherOfChosen => exact h.expr.refl acc

theorem foldPermanentOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : PermanentOp) :
    R acc (f.foldPermanentOp acc op) := by
  cases op with
  | setTapped o _ ch? | assimilate o ch? _ =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectExpr_rel h.expr acc o)
      (f.expr.foldOption_rel R h.expr.refl _ (foldMoveChoiceSpec_rel h) _ ch?)
  | modifyCounters m o ch? =>
    have h1 := step_sc h (foldCounterModifyMode_rel h acc m) (ExprFold.foldObjectExpr_rel h.expr _ o)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (foldMoveChoiceSpec_rel h) _ ch?)
  | attach a b _ =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc a) (ExprFold.foldObjectExpr_rel h.expr _ b)
  | attachToPlayer a w =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc a) (ExprFold.foldPlayerExpr_rel h.expr _ w)
  | transform o | turnFaceUp o | setDesignation o _ _ | reselectAttackTarget o _
  | removeFromCombat o | noteActivationManaType o => exact ExprFold.foldObjectExpr_rel h.expr acc o
  | phaseOut o p? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectExpr_rel h.expr acc o)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ p?)
  | shareKeywords fromSc toObjs _ dur =>
    have h1 := step_sc h (ExprFold.foldObjectFilter_rel h.expr acc fromSc) (ExprFold.foldObjectExpr_rel h.expr _ toObjs)
    exact step_if h.expr.trans h1 (ExprFold.foldDurationExpr_rel h.expr _ dur)

theorem foldInspectSource_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (s : InspectSource) :
    R acc (f.foldInspectSource acc s) := by
  cases s with
  | topCards w c _ | millCards w c =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldValueExpr_rel h.expr _ c)
  | revealUntil w p c _ =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ p)
    exact step_if h.expr.trans h1 (ExprFold.foldValueExpr_rel h.expr _ c)
  | allButBottom w | outsideTheGame w _ => exact ExprFold.foldPlayerExpr_rel h.expr acc w

theorem foldInspectAction_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (a : InspectAction) :
    R acc (f.foldInspectAction acc a) := by
  cases a with
  | takeMatching flt cnt dest mods _ _ =>
    have h1 := step_sc h (ExprFold.foldObjectPred_rel h.expr acc flt) (foldExprCountRange_rel h _ cnt)
    have h2 := step_sc h h1 (foldDestZoneSpec_rel h _ dest)
    exact step_if h.expr.trans h2 (foldMoveMods_rel h _ mods)
  | sequentialPicks picks =>
    exact f.expr.foldArray_rel R h.expr.refl h.expr.trans _
      (fun a (d, m) => step_sc h (foldDestZoneSpec_rel h a d) (foldMoveMods_rel h _ m)) acc picks
  | splitIntoPiles sp ch _ d1 d2 =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc sp) (ExprFold.foldPlayerExpr_rel h.expr _ ch)
    have h2 := step_sc h h1 (foldDestZoneSpec_rel h _ d1)
    exact step_if h.expr.trans h2 (foldDestZoneSpec_rel h _ d2)
  | distributeEachOpponent dest mods =>
    exact step_if h.expr.trans (foldDestZoneSpec_rel h acc dest) (foldMoveMods_rel h _ mods)
  | moveAll dest mods flt =>
    have h1 := step_sc h (foldDestZoneSpec_rel h acc dest) (foldMoveMods_rel h _ mods)
    exact step_if h.expr.trans h1 (ExprFold.foldObjectPred_rel h.expr _ flt)
  | none => exact h.expr.refl acc

theorem foldInspectLibrarySpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (s : InspectLibrarySpec) :
    R acc (f.foldInspectLibrarySpec acc s) := by
  unfold foldInspectLibrarySpec
  have h1 := step_sc h (foldInspectSource_rel h acc s.source) (foldInspectAction_rel h _ s.action)
  exact step_if h.expr.trans h1 (ExprFold.foldPlayerExpr_rel h.expr _ s.chooser)

theorem foldSearchLibrarySpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (s : SearchLibrarySpec) :
    R acc (f.foldSearchLibrarySpec acc s) := by
  unfold foldSearchLibrarySpec
  have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc s.searcher) (ExprFold.foldZoneSetSpec_rel h.expr _ s.zones)
  have h2 := step_sc h h1 (ExprFold.foldObjectPred_rel h.expr _ s.filter)
  have h3 := step_sc h h2 (foldExprCountRange_rel h _ s.count)
  have h4 := h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (foldGroupTargetConstraint_rel h) _ s.groupConstraint?)
  have h5 := step_sc h h4 (foldDestZoneSpec_rel h _ s.dest)
  have h6 := step_sc h h5 (foldMoveMods_rel h _ s.mods)
  have h7 := h.expr.trans _ _ _ h6 (f.expr.foldOption_rel R h.expr.refl
    (fun a (d, m) =>
      let a := f.foldDestZoneSpec a d
      if f.expr.shortCircuit a then a else f.foldMoveMods a m)
    (fun a (d, m) => step_sc h (foldDestZoneSpec_rel h a d) (foldMoveMods_rel h _ m)) _ s.secondDest?)
  exact h.expr.trans _ _ _ h7 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ s.untapIf?)

theorem foldResolutionChoiceKind_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (k : ResolutionChoiceKind) :
    R acc (f.foldResolutionChoiceKind acc k) := by
  cases k with
  | keyword ks => exact f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) acc ks
  | creatureType | color | oddOrEven | playerWithMostLife => exact h.expr.refl acc

theorem foldPlayerOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : PlayerOp) :
    R acc (f.foldPlayerOp acc op) := by
  cases op with
  | drawCards w a | scry w a | surveil w a | amass w _ a | discover w a
  | giveCounters w _ a | rollDie w _ a =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldValueExpr_rel h.expr _ a)
  | secretNumberBid pf => exact ExprFold.foldPlayerFilter_rel h.expr acc pf
  | flipCoin w | emptyManaPool w => exact ExprFold.foldPlayerExpr_rel h.expr acc w
  | inspectLibrary s => exact foldInspectLibrarySpec_rel h acc s
  | searchLibrary s => exact foldSearchLibrarySpec_rel h acc s
  | reveal w o cnt? =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldObjectExpr_rel h.expr _ o)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (foldExprCountRange_rel h) _ cnt?)
  | shuffle w | temptWithRing w => exact ExprFold.foldPlayerExpr_rel h.expr acc w
  | addMana w spec =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (foldManaProductionSpec_rel h _ spec)
  | proliferate w t tgt? =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc w) (ExprFold.foldValueExpr_rel h.expr _ t)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectExpr_rel h.expr) _ tgt?)
  | explore o => exact ExprFold.foldObjectExpr_rel h.expr acc o
  | connive o a =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc o) (ExprFold.foldValueExpr_rel h.expr _ a)
  | empowerPlaneswalker _ a => exact ExprFold.foldValueExpr_rel h.expr acc a
  | setStatus w _ c? =>
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerExpr_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ c?)
  | choose w k =>
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc w) (foldResolutionChoiceKind_rel h _ k)

theorem foldTurnOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : TurnOp) :
    R acc (f.foldTurnOp acc op) := by
  cases op with
  | extraTurn w r? =>
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerExpr_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (foldRuleModification_rel h) _ r?)
  | extraPhase _ _ _ _ _ | extraStep _ _ | endPhase _ | endTurn => exact h.expr.refl acc

theorem foldStackOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : StackOp) :
    R acc (f.foldStackOp acc op) := by
  cases op with
  | counterStack o _ _ matchPred? =>
    exact h.expr.trans _ _ _ (ExprFold.foldObjectExpr_rel h.expr acc o)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ matchPred?)
  | chooseNewTargets o _ | demonstrateCopy o =>
    exact ExprFold.foldObjectExpr_rel h.expr acc o
  | copyStackObject o c _ copier? _ =>
    have h1 := step_sc h (ExprFold.foldObjectExpr_rel h.expr acc o) (ExprFold.foldValueExpr_rel h.expr _ c)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerExpr_rel h.expr) _ copier?)
  | setChosenX o c =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc o) (ExprFold.foldValueExpr_rel h.expr _ c)
  | mayCastOrPlay o p =>
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc o) (foldGrantPlayPermSpec_rel h _ p)
  | createNamedCopyAndMayCast _ => exact h.expr.refl acc

theorem foldForEachSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (fe : ForEachSpec) :
    R acc (f.foldForEachSpec acc fe) := by
  cases fe with
  | eachPlayer pf _ => exact ExprFold.foldPlayerFilter_rel h.expr acc pf
  | eachObject o => exact ExprFold.foldObjectExpr_rel h.expr acc o
  | chosenObjects ch o cnt =>
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc ch) (ExprFold.foldObjectExpr_rel h.expr _ o)
    exact step_if h.expr.trans h1 (foldExprCountRange_rel h _ cnt)
  | eachTargetSlot => exact h.expr.refl acc
  | repeatTimes c => exact ExprFold.foldValueExpr_rel h.expr acc c

mutual

theorem foldGrantedAbility_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ga : GrantedAbility) :
    R acc (f.foldGrantedAbility acc ga) := by
  match ga with
  | .keyword kw => unfold foldGrantedAbility; exact foldKeywordAbility_rel h acc kw
  | .activated ab => unfold foldGrantedAbility; exact foldActivatedAbility_rel h acc ab
  | .triggered ab => unfold foldGrantedAbility; exact foldTriggeredAbility_rel h acc ab
  | .static sa => unfold foldGrantedAbility; exact foldStaticAbility_rel h acc sa
termination_by sizeOf ga

theorem foldCustomTokenSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cs : CustomTokenSpec) :
    R acc (f.foldCustomTokenSpec acc cs) := by
  match cs with
  | ⟨nm, sup, ty, sub, col, power?, toughness?, loy, keywords, abilities⟩ =>
    unfold foldCustomTokenSpec
    have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) acc power?
    have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ toughness?)
    have h3 := h.expr.trans _ _ _ h2 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) _ keywords)
    exact h.expr.trans _ _ _ h3 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans abilities _ _ (fun a ga hga =>
      have : sizeOf ga < sizeOf (CustomTokenSpec.mk nm sup ty sub col power? toughness? loy keywords abilities) := by
        have := Array.sizeOf_lt_of_mem hga; simp; omega
      foldGrantedAbility_rel h a ga))
termination_by sizeOf cs

theorem foldCopyModification_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cm : CopyModification) :
    R acc (f.foldCopyModification acc cm) := by
  match cm with
  | .setName _ | .setBasePT _ _ | .addSupertypes _ | .addTypes _
  | .addSubtypes _ | .replaceCreatureSubtypes _ | .addColors _ | .removeSupertype _ =>
    unfold foldCopyModification; exact h.expr.refl acc
  | .addKeywords ks =>
    unfold foldCopyModification
    exact f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) acc ks
  | .addKeywordIfMissing _ kw =>
    unfold foldCopyModification
    exact foldKeywordAbility_rel h acc kw
  | .addAbilities abs =>
    unfold foldCopyModification
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans abs acc _ (fun a ga hga =>
      have : sizeOf ga < sizeOf (CopyModification.addAbilities abs) := by
        have := Array.sizeOf_lt_of_mem hga; simp only [CopyModification.addAbilities.sizeOf_spec]; omega
      foldGrantedAbility_rel h a ga)
termination_by sizeOf cm

theorem foldTokenSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ts : TokenSpec) :
    R acc (f.foldTokenSpec acc ts) := by
  match ts with
  | .predefined _ | .namedCard _ => unfold foldTokenSpec; exact h.expr.refl acc
  | .custom cs => unfold foldTokenSpec; exact foldCustomTokenSpec_rel h acc cs
  | .copyOf ref mods =>
    unfold foldTokenSpec
    apply step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc ref)
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans mods _ _ (fun a m hm =>
      have : sizeOf m < sizeOf (TokenSpec.copyOf ref mods) := by
        have := Array.sizeOf_lt_of_mem hm; simp only [TokenSpec.copyOf.sizeOf_spec]; omega
      foldCopyModification_rel h a m)
termination_by sizeOf ts

theorem foldStaticReplacementSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (sr : StaticReplacementSpec) :
    R acc (f.foldStaticReplacementSpec acc sr) := by
  match sr with
  | .entersTapped subj c? =>
    unfold foldStaticReplacementSpec
    exact h.expr.trans _ _ _ (foldStaticSubject_rel h acc subj)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ c?)
  | .entersTappedUnlessPay cs => unfold foldStaticReplacementSpec; exact foldCostSpec_rel h acc cs
  | .entersUntapped sc | .entersTappedAndAttacking sc | .saveFromDestroyRemoveCounters sc _ =>
    unfold foldStaticReplacementSpec; exact ExprFold.foldObjectFilter_rel h.expr acc sc
  | .entersWithCounters subj _ cnt _ =>
    unfold foldStaticReplacementSpec
    exact step_if h.expr.trans (foldStaticSubject_rel h acc subj) (ExprFold.foldValueExpr_rel h.expr _ cnt)
  | .entersWithDesignation _ | .asEntersChoose _ | .exileOnLeaveStack
  | .entersTappedAndAttackingSameDefender =>
    unfold foldStaticReplacementSpec; exact h.expr.refl acc
  | .asEntersMayCopy flt dur mods cc =>
    unfold foldStaticReplacementSpec
    have h1 := step_sc h (ExprFold.foldObjectFilter_rel h.expr acc flt) (ExprFold.foldDurationExpr_rel h.expr _ dur)
    apply step_if h.expr.trans h1
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans mods _ _ (fun a m hm =>
      have : sizeOf m < sizeOf (StaticReplacementSpec.asEntersMayCopy flt dur mods cc) := by
        have := Array.sizeOf_lt_of_mem hm; simp only [StaticReplacementSpec.asEntersMayCopy.sizeOf_spec]; omega
      foldCopyModification_rel h a m)
  | .exileInsteadOfDying sc tok? =>
    unfold foldStaticReplacementSpec
    have h1 := ExprFold.foldObjectFilter_rel h.expr acc sc
    match tok? with
    | none => exact h1
    | some tok => exact step_if h.expr.trans h1 (foldTokenSpec_rel h _ tok)
  | .multiplyTokens w _ | .extraDraw w _ _ | .unspentManaBecomesColorless w
  | .modifyLifeGain w _ _ | .modifyLifeLoss w _ _ | .replaceDrawWithRevealUntil w _
  | .modifyMill w _ _ | .exileInsteadOfGraveyard w _ | .discardToLibraryTop w _ _
  | .winOnEmptyLibraryDraw w =>
    unfold foldStaticReplacementSpec; exact ExprFold.foldPlayerFilter_rel h.expr acc w
  | .redirectDraw fromW toW _ =>
    unfold foldStaticReplacementSpec
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc fromW) (ExprFold.foldPlayerFilter_rel h.expr _ toW)
  | .shuffleIntoLibraryInsteadOfGraveyard subj _ =>
    unfold foldStaticReplacementSpec; exact foldStaticSubject_rel h acc subj
  | .extraTokenWith w tp tok _ | .replaceTokens w tp tok _ =>
    unfold foldStaticReplacementSpec
    have h1 := step_sc h (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectPred_rel h.expr _ tp)
    exact step_if h.expr.trans h1 (foldTokenSpec_rel h _ tok)
  | .extraDrawOnConnive w sc _ =>
    unfold foldStaticReplacementSpec
    exact step_if h.expr.trans (ExprFold.foldPlayerFilter_rel h.expr acc w) (ExprFold.foldObjectFilter_rel h.expr _ sc)
  | .modifyCountersPut sc _ byP? _ _ =>
    unfold foldStaticReplacementSpec
    exact h.expr.trans _ _ _ (ExprFold.foldObjectFilter_rel h.expr acc sc)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldPlayerFilter_rel h.expr) _ byP?)
  | .preventDamage subj amt? srcPred? _ =>
    unfold foldStaticReplacementSpec
    have h1 := h.expr.trans _ _ _ (foldStaticSubject_rel h acc subj)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ amt?)
    exact h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldObjectPred_rel h.expr) _ srcPred?)
  | .preventDamageToPlayer w amt? _ =>
    unfold foldStaticReplacementSpec
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerFilter_rel h.expr acc w)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ amt?)
  | .modifyDamage sc _ rec _ addAmt =>
    unfold foldStaticReplacementSpec
    have h1 := step_sc h (ExprFold.foldObjectFilter_rel h.expr acc sc) (ExprFold.foldRecipientFilter_rel h.expr _ rec)
    exact step_if h.expr.trans h1 (ExprFold.foldValueExpr_rel h.expr _ addAmt)
  | .healOtherDamageWhenDealt subj =>
    unfold foldStaticReplacementSpec; exact foldStaticSubject_rel h acc subj
  | .all specs =>
    unfold foldStaticReplacementSpec
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans specs acc _ (fun a s hs =>
      have : sizeOf s < sizeOf (StaticReplacementSpec.all specs) := by
        have := Array.sizeOf_lt_of_mem hs; simp only [StaticReplacementSpec.all.sizeOf_spec]; omega
      foldStaticReplacementSpec_rel h a s)
termination_by sizeOf sr

theorem foldEmblemSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (e : EmblemSpec) :
    R acc (f.foldEmblemSpec acc e) := by
  match e with
  | ⟨sas, tas, aas⟩ =>
    unfold foldEmblemSpec
    have h1 := f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans sas acc _ (fun a sa hsa =>
      have : sizeOf sa < sizeOf (EmblemSpec.mk sas tas aas) := by
        have := Array.sizeOf_lt_of_mem hsa; simp; omega
      foldStaticAbility_rel h a sa)
    have h2 := h.expr.trans _ _ _ h1 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans tas _ _ (fun a ta hta =>
      have : sizeOf ta < sizeOf (EmblemSpec.mk sas tas aas) := by
        have := Array.sizeOf_lt_of_mem hta; simp; omega
      foldTriggeredAbility_rel h a ta))
    exact h.expr.trans _ _ _ h2 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans aas _ _ (fun a aa haa =>
      have : sizeOf aa < sizeOf (EmblemSpec.mk sas tas aas) := by
        have := Array.sizeOf_lt_of_mem haa; simp; omega
      foldActivatedAbility_rel h a aa))
termination_by sizeOf e

theorem foldCreateOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : CreateOp) :
    R acc (f.foldCreateOp acc op) := by
  match op with
  | .tokens who cnt spec mods =>
    unfold foldCreateOp
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc who) (ExprFold.foldValueExpr_rel h.expr _ cnt)
    have h2 := step_sc h h1 (foldTokenSpec_rel h _ spec)
    exact step_if h.expr.trans h2 (foldEnterMods_rel h _ mods)
  | .emblem who emb =>
    unfold foldCreateOp
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr acc who) (foldEmblemSpec_rel h _ emb)
  | .conjure who cnt _ dest mods _ =>
    unfold foldCreateOp
    have h1 := step_sc h (ExprFold.foldPlayerExpr_rel h.expr acc who) (ExprFold.foldValueExpr_rel h.expr _ cnt)
    have h2 := step_sc h h1 (foldDestZoneSpec_rel h _ dest)
    exact step_if h.expr.trans h2 (foldEnterMods_rel h _ mods)
termination_by sizeOf op

theorem foldDelayedTriggerSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DelayedTriggerSpec) :
    R acc (f.foldDelayedTriggerSpec acc d) := by
  unfold foldDelayedTriggerSpec
  split
  · exact h.expr.refl acc
  · match d with
    | ⟨pattern, _, duration, _, interveningIf?, effect⟩ =>
      have h1 := step_sc h (foldTriggerPattern_rel h acc pattern) (ExprFold.foldDurationExpr_rel h.expr _ duration)
      have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ interveningIf?)
      exact step_if h.expr.trans h2 (foldEffect_rel h _ effect)
termination_by sizeOf d

theorem foldModalSpec_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (m : ModalSpec) :
    R acc (f.foldModalSpec acc m) := by
  match m with
  | ⟨minModes, maxModes, altCountIf?, ar, cr, ut, ue, modes⟩ =>
    unfold foldModalSpec
    have h1 := step_sc h (ExprFold.foldValueExpr_rel h.expr acc minModes) (ExprFold.foldValueExpr_rel h.expr _ maxModes)
    have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl
      (fun a (c, lo, hi) =>
        let a := f.expr.foldCondition a c
        let a := if f.expr.shortCircuit a then a else f.expr.foldValueExpr a lo
        if f.expr.shortCircuit a then a else f.expr.foldValueExpr a hi)
      (fun a (c, lo, hi) =>
        have ha1 := step_sc h (ExprFold.foldCondition_rel h.expr a c) (ExprFold.foldValueExpr_rel h.expr _ lo)
        step_sc h ha1 (ExprFold.foldValueExpr_rel h.expr _ hi)) _ altCountIf?)
    exact h.expr.trans _ _ _ h2 (f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans modes _ _ (fun a eff heff =>
      have : sizeOf eff < sizeOf (ModalSpec.mk minModes maxModes altCountIf? ar cr ut ue modes) := by
        have := Array.sizeOf_lt_of_mem heff; simp; omega
      foldEffect_rel h a eff))
termination_by sizeOf m

theorem foldInstallEffectOp_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : InstallEffectOp) :
    R acc (f.foldInstallEffectOp acc op) := by
  match op with
  | .applyContinuous dur aff mod =>
    unfold foldInstallEffectOp
    have h1 := step_sc h (ExprFold.foldDurationExpr_rel h.expr acc dur) (ExprFold.foldObjectExpr_rel h.expr _ aff)
    exact step_if h.expr.trans h1 (foldContinuousModification_rel h _ mod)
  | .applyRule dur r =>
    unfold foldInstallEffectOp
    exact step_if h.expr.trans (ExprFold.foldDurationExpr_rel h.expr acc dur) (foldRuleModification_rel h _ r)
  | .applyReplacement dur spec =>
    unfold foldInstallEffectOp
    exact step_if h.expr.trans (ExprFold.foldDurationExpr_rel h.expr acc dur) (foldStaticReplacementSpec_rel h _ spec)
  | .createDelayedTrigger spec =>
    unfold foldInstallEffectOp; exact foldDelayedTriggerSpec_rel h acc spec
termination_by sizeOf op

theorem foldInstruction_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (instr : Instruction) :
    R acc (f.foldInstruction acc instr) := by
  unfold foldInstruction
  apply step_if h.expr.trans (h.onInstruction instr acc)
  match instr with
  | .moveZone objs dest _ mods =>
    apply step_if h.expr.trans _ (foldMoveMods_rel h _ mods)
    exact step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr _ objs) (foldDestZoneSpec_rel h _ dest)
  | .create op => exact foldCreateOp_rel h _ op
  | .permanent op => exact foldPermanentOp_rel h _ op
  | .damage op => exact foldDamageOp_rel h _ op
  | .life op => exact foldLifeOp_rel h _ op
  | .player op => exact foldPlayerOp_rel h _ op
  | .turn op => exact foldTurnOp_rel h _ op
  | .stack op => exact foldStackOp_rel h _ op
  | .installEffect op => exact foldInstallEffectOp_rel h _ op
  | .queueReflexiveTrigger ab => exact foldTriggeredAbility_rel h _ ab
  | .noop => exact h.expr.refl _
  | .seq steps =>
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans steps _ _ (fun a s hs =>
      have : sizeOf s < sizeOf (Instruction.seq steps) := by
        have := Array.sizeOf_lt_of_mem hs; simp only [Instruction.seq.sizeOf_spec]; omega
      foldInstruction_rel h a s)
  | .bind _ step cont =>
    exact step_if h.expr.trans (foldInstruction_rel h _ step) (foldInstruction_rel h _ cont)
  | .ifCond cond t e =>
    apply step_if h.expr.trans _ (foldInstruction_rel h _ e)
    exact step_if h.expr.trans (ExprFold.foldCondition_rel h.expr _ cond) (foldInstruction_rel h _ t)
  | .optional who cost? y n _ =>
    apply step_if h.expr.trans _ (foldInstruction_rel h _ n)
    apply step_if h.expr.trans _ (foldInstruction_rel h _ y)
    exact h.expr.trans _ _ _ (ExprFold.foldPlayerExpr_rel h.expr _ who)
      (f.expr.foldOption_rel R h.expr.refl f.foldCostSpec (foldCostSpec_rel h) _ cost?)
  | .unlessPays payer cost u =>
    apply step_if h.expr.trans _ (foldInstruction_rel h _ u)
    exact step_if h.expr.trans (ExprFold.foldPlayerExpr_rel h.expr _ payer) (foldCostSpec_rel h _ cost)
  | .chooseModes spec => exact foldModalSpec_rel h _ spec
  | .forEach iter _ body =>
    exact step_if h.expr.trans (foldForEachSpec_rel h _ iter) (foldInstruction_rel h _ body)
  | .repeatWhile cond _ step =>
    exact step_if h.expr.trans (foldInstruction_rel h _ step) (ExprFold.foldCondition_rel h.expr _ cond)
  | .councilsDilemma _ _ _ onA onB =>
    dsimp only
    split
    · exact h.expr.refl _
    · exact step_if h.expr.trans (foldInstruction_rel h _ onA) (foldInstruction_rel h _ onB)
termination_by sizeOf instr

theorem foldEffect_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (eff : Effect) :
    R acc (f.foldEffect acc eff) := by
  unfold foldEffect
  split
  · exact h.expr.refl acc
  · match eff with
    | ⟨targets, body⟩ =>
      exact step_if h.expr.trans (foldTargetSpec_rel h acc targets) (foldInstruction_rel h _ body)
termination_by sizeOf eff

theorem foldActivatedAbility_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ab : ActivatedAbility) :
    R acc (f.foldActivatedAbility acc ab) := by
  unfold foldActivatedAbility
  split
  · exact h.expr.refl acc
  · match ab with
    | ⟨cost, effect, _, _, _, _, condition?, costReductions, tag?, _⟩ =>
      have h1 := step_sc h (foldCostSpec_rel h acc cost) (foldEffect_rel h _ effect)
      have h2 := h.expr.trans _ _ _ h1 (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ condition?)
      have h3 := h.expr.trans _ _ _ h2 (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldActivationCostReduction_rel h) _ costReductions)
      exact h.expr.trans _ _ _ h3 (f.expr.foldOption_rel R h.expr.refl _ (foldActivationMechanicTag_rel h) _ tag?)
termination_by sizeOf ab

theorem foldTriggeredAbility_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ab : TriggeredAbility) :
    R acc (f.foldTriggeredAbility acc ab) := by
  unfold foldTriggeredAbility
  split
  · exact h.expr.refl acc
  · match ab with
    | ⟨_, pattern, _, interveningIf?, _, _, effect⟩ =>
      have h1 := h.expr.trans _ _ _ (foldTriggerPattern_rel h acc pattern)
        (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) _ interveningIf?)
      exact step_if h.expr.trans h1 (foldEffect_rel h _ effect)
termination_by sizeOf ab

theorem foldContinuousModification_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cm : ContinuousModification) :
    R acc (f.foldContinuousModification acc cm) := by
  match cm with
  | .modifyTypes _ | .addAllCreatureTypes | .modifyColors _ | .loseAllAbilities =>
    unfold foldContinuousModification; exact h.expr.refl acc
  | .grantKeywords ks | .loseKeywords ks =>
    unfold foldContinuousModification
    exact f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldKeywordAbility_rel h) acc ks
  | .grantActivated abs =>
    unfold foldContinuousModification
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans abs acc _ (fun a ab hab =>
      have : sizeOf ab < sizeOf (ContinuousModification.grantActivated abs) := by
        have := Array.sizeOf_lt_of_mem hab; simp only [ContinuousModification.grantActivated.sizeOf_spec]; omega
      foldActivatedAbility_rel h a ab)
  | .grantTriggered abs =>
    unfold foldContinuousModification
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans abs acc _ (fun a ab hab =>
      have : sizeOf ab < sizeOf (ContinuousModification.grantTriggered abs) := by
        have := Array.sizeOf_lt_of_mem hab; simp only [ContinuousModification.grantTriggered.sizeOf_spec]; omega
      foldTriggeredAbility_rel h a ab)
  | .grantStatic sas =>
    unfold foldContinuousModification
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans sas acc _ (fun a sa hsa =>
      have : sizeOf sa < sizeOf (ContinuousModification.grantStatic sas) := by
        have := Array.sizeOf_lt_of_mem hsa; simp only [ContinuousModification.grantStatic.sizeOf_spec]; omega
      foldStaticAbility_rel h a sa)
  | .copyActivatedFrom src =>
    unfold foldContinuousModification; exact ExprFold.foldObjectFilter_rel h.expr acc src
  | .setEnchantRestriction sl =>
    unfold foldContinuousModification; exact foldTargetSlot_rel h acc sl
  | .setBasePT p? t? =>
    unfold foldContinuousModification
    exact h.expr.trans _ _ _ (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) acc p?)
      (f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldValueExpr_rel h.expr) _ t?)
  | .modifyPT p t =>
    unfold foldContinuousModification
    exact step_if h.expr.trans (ExprFold.foldValueExpr_rel h.expr acc p) (ExprFold.foldValueExpr_rel h.expr _ t)
  | .gainControl who =>
    unfold foldContinuousModification; exact ExprFold.foldPlayerExpr_rel h.expr acc who
  | .exchangeControl o =>
    unfold foldContinuousModification; exact ExprFold.foldObjectExpr_rel h.expr acc o
  | .becomeCopyOf src mods =>
    unfold foldContinuousModification
    apply step_if h.expr.trans (ExprFold.foldObjectExpr_rel h.expr acc src)
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans mods _ _ (fun a m hm =>
      have : sizeOf m < sizeOf (ContinuousModification.becomeCopyOf src mods) := by
        have := Array.sizeOf_lt_of_mem hm; simp only [ContinuousModification.becomeCopyOf.sizeOf_spec]; omega
      foldCopyModification_rel h a m)
  | .applyRule r =>
    unfold foldContinuousModification; exact foldRuleModification_rel h acc r
  | .all ms =>
    unfold foldContinuousModification
    exact f.expr.foldArrayAttach_rel R h.expr.refl h.expr.trans ms acc _ (fun a m hm =>
      have : sizeOf m < sizeOf (ContinuousModification.all ms) := by
        have := Array.sizeOf_lt_of_mem hm; simp only [ContinuousModification.all.sizeOf_spec]; omega
      foldContinuousModification_rel h a m)
termination_by sizeOf cm

theorem foldStaticAbility_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (sa : StaticAbility) :
    R acc (f.foldStaticAbility acc sa) := by
  match sa with
  | .characteristicDefining cda =>
    unfold foldStaticAbility; exact foldCdaSpec_rel h acc cda
  | .continuous cond? sc mod =>
    unfold foldStaticAbility
    have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) acc cond?
    have h2 := step_sc h h1 (ExprFold.foldObjectFilter_rel h.expr _ sc)
    exact step_if h.expr.trans h2 (foldContinuousModification_rel h _ mod)
  | .ruleModifying cond? rule =>
    unfold foldStaticAbility
    have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) acc cond?
    exact step_if h.expr.trans h1 (foldRuleModification_rel h _ rule)
  | .costModifier cond? tgt mod =>
    unfold foldStaticAbility
    have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) acc cond?
    have h2 := step_sc h h1 (foldCostTargetSpec_rel h _ tgt)
    exact step_if h.expr.trans h2 (foldCostModification_rel h _ mod)
  | .replacement cond? spec =>
    unfold foldStaticAbility
    have h1 := f.expr.foldOption_rel R h.expr.refl _ (ExprFold.foldCondition_rel h.expr) acc cond?
    exact step_if h.expr.trans h1 (foldStaticReplacementSpec_rel h _ spec)
  | .enchantRestriction slot =>
    unfold foldStaticAbility; exact foldTargetSlot_rel h acc slot
termination_by sizeOf sa

end

theorem foldSpellAbility_rel {α : Type} {f : AstFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (sa : SpellAbility) :
    R acc (f.foldSpellAbility acc sa) :=
  step_if h.expr.trans (foldEffect_rel h acc sa.effect)
    (f.expr.foldArray_rel R h.expr.refl h.expr.trans _ (foldAdditionalCostSpec_rel h) _ sa.additionalCosts)

theorem default_foldInstruction {α : Type} (acc : α) (instr : Instruction) :
    ({} : AstFold α).foldInstruction acc instr = acc :=
  (foldInstruction_rel default_preserves_eq acc instr).symm

theorem default_foldEffect {α : Type} (acc : α) (eff : Effect) :
    ({} : AstFold α).foldEffect acc eff = acc :=
  (foldEffect_rel default_preserves_eq acc eff).symm

theorem default_foldStaticAbility {α : Type} (acc : α) (sa : StaticAbility) :
    ({} : AstFold α).foldStaticAbility acc sa = acc :=
  (foldStaticAbility_rel default_preserves_eq acc sa).symm

theorem default_foldSpellAbility {α : Type} (acc : α) (sa : SpellAbility) :
    ({} : AstFold α).foldSpellAbility acc sa = acc :=
  (foldSpellAbility_rel default_preserves_eq acc sa).symm

end AstFold

/-! ### `ExprTransform` Default Identity Laws -/

namespace ExprTransform

theorem id_mapSubtypeRef (sr : SubtypeRef) : ({} : ExprTransform).mapSubtypeRef sr = sr := by
  cases sr <;> rfl

theorem id_mapColorRef (cr : ColorRef) : ({} : ExprTransform).mapColorRef cr = cr := by
  cases cr <;> rfl

theorem id_mapParityRef (pr : ParityRef) : ({} : ExprTransform).mapParityRef pr = pr := by
  cases pr <;> rfl

theorem id_mapObjectRef (r : ObjectRef) : ({} : ExprTransform).mapObjectRef r = r := by
  cases r <;> rfl

theorem id_mapCastContextPred (cp : CastContextPred) :
    ({} : ExprTransform).mapCastContextPred cp = cp := by
  cases cp <;> simp [mapCastContextPred, CastContextPred.mapObjRef, id_mapObjectRef]

mutual

theorem id_mapPlayerFilter (pf : PlayerFilter) :
    ({} : ExprTransform).mapPlayerFilter pf = pf := by
  match pf with
  | ⟨rel, pred⟩ =>
    unfold mapPlayerFilter
    simpa using congrArg (PlayerFilter.mk rel) (id_mapPlayerPred pred)
termination_by sizeOf pf

theorem id_mapPlayerPred (p : PlayerPred) :
    ({} : ExprTransform).mapPlayerPred p = p := by
  match p with
  | .any | .hasDesignation _ | .isMonarch | .isActivePlayer
  | .isDefendingPlayer | .isSeat _ | .thatPlayer => unfold mapPlayerPred; rfl
  | .all ps =>
    unfold mapPlayerPred
    dsimp only [id]
    rw [array_attach_map_id]
    intro p' hp'
    have : sizeOf p' < sizeOf (PlayerPred.all ps) := by
      have := Array.sizeOf_lt_of_mem hp'; simp only [PlayerPred.all.sizeOf_spec]; omega
    exact id_mapPlayerPred p'
  | .anyOf ps =>
    unfold mapPlayerPred
    dsimp only [id]
    rw [array_attach_map_id]
    intro p' hp'
    have : sizeOf p' < sizeOf (PlayerPred.anyOf ps) := by
      have := Array.sizeOf_lt_of_mem hp'; simp only [PlayerPred.anyOf.sizeOf_spec]; omega
    exact id_mapPlayerPred p'
  | .not inner =>
    unfold mapPlayerPred; dsimp only [id]; rw [id_mapPlayerPred inner]
  | .metric _ _ rhs =>
    unfold mapPlayerPred; dsimp only [id]; rw [id_mapValueExpr rhs]
  | .controls flt minC =>
    unfold mapPlayerPred; dsimp only [id]; rw [id_mapObjectFilter flt, id_mapValueExpr minC]
  | .matchesExpr who =>
    unfold mapPlayerPred; dsimp only [id]; rw [id_mapPlayerExpr who]
  | .controlsMoreThan who pred =>
    unfold mapPlayerPred; dsimp only [id]; rw [id_mapPlayerExpr who, id_mapObjectPred pred]
termination_by sizeOf p

theorem id_mapPlayerExpr (pe : PlayerExpr) :
    ({} : ExprTransform).mapPlayerExpr pe = pe := by
  match pe with
  | .you | .activePlayer | .defendingPlayer | .monarch | .target _ | .triggerPlayer _
  | .stepPlayers _ | .stepSecondaryPlayers _ | .enchantedPlayer => unfold mapPlayerExpr; rfl
  | .controllerOf obj => unfold mapPlayerExpr; dsimp only [id]; rw [id_mapObjectExpr obj]
  | .ownerOf obj => unfold mapPlayerExpr; dsimp only [id]; rw [id_mapObjectExpr obj]
  | .matching _ pred => unfold mapPlayerExpr; dsimp only [id]; rw [id_mapPlayerPred pred]
  | .chosenBy ch _ flt =>
    unfold mapPlayerExpr; dsimp only [id]; rw [id_mapPlayerExpr ch, id_mapPlayerFilter flt]
  | .randomPlayer flt => unfold mapPlayerExpr; dsimp only [id]; rw [id_mapPlayerFilter flt]
termination_by sizeOf pe

theorem id_mapCombatRolePred (r : CombatRolePred) :
    ({} : ExprTransform).mapCombatRolePred r = r := by
  match r with
  | .attacking | .attackingAlone | .blocking | .blocked | .unblocked => unfold mapCombatRolePred; rfl
  | .attackingPlayer who => unfold mapCombatRolePred; rw [id_mapPlayerExpr who]
  | .blockingObject atk => unfold mapCombatRolePred; rw [id_mapObjectExpr atk]
termination_by sizeOf r

theorem id_mapObjectOrPlayerExpr (e : ObjectOrPlayerExpr) :
    ({} : ExprTransform).mapObjectOrPlayerExpr e = e := by
  match e with
  | .object o => unfold mapObjectOrPlayerExpr; rw [id_mapObjectExpr o]
  | .player p => unfold mapObjectOrPlayerExpr; rw [id_mapPlayerExpr p]
  | .either o p => unfold mapObjectOrPlayerExpr; rw [id_mapObjectExpr o, id_mapPlayerExpr p]
termination_by sizeOf e

theorem id_mapRecipientFilter (rf : RecipientFilter) :
    ({} : ExprTransform).mapRecipientFilter rf = rf := by
  match rf with
  | .any => unfold mapRecipientFilter; rfl
  | .player pf => unfold mapRecipientFilter; rw [id_mapPlayerFilter pf]
  | .object of => unfold mapRecipientFilter; rw [id_mapObjectFilter of]
  | .playerOrObject pf of =>
    unfold mapRecipientFilter; rw [id_mapPlayerFilter pf, id_mapObjectFilter of]
termination_by sizeOf rf

theorem id_mapZoneOwnerSpec (zo : ZoneOwnerSpec) :
    ({} : ExprTransform).mapZoneOwnerSpec zo = zo := by
  match zo with
  | .any => unfold mapZoneOwnerSpec; rfl
  | .matching pf => unfold mapZoneOwnerSpec; rw [id_mapPlayerFilter pf]
  | .ofPlayer pe => unfold mapZoneOwnerSpec; rw [id_mapPlayerExpr pe]
termination_by sizeOf zo

theorem id_mapZoneSetSpec (zs : ZoneSetSpec) :
    ({} : ExprTransform).mapZoneSetSpec zs = zs := by
  match zs with
  | ⟨zones, owner⟩ => unfold mapZoneSetSpec; rw [id_mapZoneOwnerSpec owner]
termination_by sizeOf zs

theorem id_mapObjectHistoryPred (h : ObjectHistoryPred) :
    ({} : ExprTransform).mapObjectHistoryPred h = h := by
  match h with
  | .enteredThisTurn | .enteredFrom _ _ | .attackedThisTurn | .wasDealtDamageThisTurn
  | .wasDealtDamageByThisThisTurn
  | .putIntoGraveyardFromBattlefieldThisTurn | .putIntoGraveyardFromAnywhereThisTurn
  | .putIntoGraveyardFromLibraryThisTurn | .drawnThisTurn => unfold mapObjectHistoryPred; rfl
  | .dealtDamageThisTurn _ rec? _ =>
    unfold mapObjectHistoryPred
    match rec? with
    | none => rfl
    | some r => dsimp only [id]; rw [id_mapRecipientFilter r]
  | .receivedCounterThisTurn _ bp? =>
    unfold mapObjectHistoryPred
    match bp? with
    | none => rfl
    | some p => dsimp only [id]; rw [id_mapPlayerFilter p]
termination_by sizeOf h

theorem id_mapObjectPred (op : ObjectPred) :
    ({} : ExprTransform).mapObjectPred op = op := by
  match op with
  | .all ps =>
    unfold mapObjectPred; dsimp only [id]
    rw [array_attach_map_id]
    intro p hp
    have : sizeOf p < sizeOf (ObjectPred.all ps) := by
      have := Array.sizeOf_lt_of_mem hp; simp only [ObjectPred.all.sizeOf_spec]; omega
    exact id_mapObjectPred p
  | .any ps =>
    unfold mapObjectPred; dsimp only [id]
    rw [array_attach_map_id]
    intro p hp
    have : sizeOf p < sizeOf (ObjectPred.any ps) := by
      have := Array.sizeOf_lt_of_mem hp; simp only [ObjectPred.any.sizeOf_spec]; omega
    exact id_mapObjectPred p
  | .not p => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectPred p]
  | .hasType _ | .hasSupertype _ | .colorCount _ _ | .named _ | .hasKeyword _
  | .isToken _ | .isFaceDown _ | .isCopy _ | .isCommander | .isKind _
  | .tapped _ | .phasedOut _ | .hasDesignation _ | .wasCast | .castFrom _
  | .chosenAnchorIs _ => unfold mapObjectPred; rfl
  | .hasSubtype sr => unfold mapObjectPred; dsimp only [id]; rw [id_mapSubtypeRef sr]
  | .hasColor cr => unfold mapObjectPred; dsimp only [id]; rw [id_mapColorRef cr]
  | .stat _ _ rhs => unfold mapObjectPred; dsimp only [id]; rw [id_mapValueExpr rhs]
  | .statParity _ pr => unfold mapObjectPred; dsimp only [id]; rw [id_mapParityRef pr]
  | .combatRole r => unfold mapObjectPred; dsimp only [id]; rw [id_mapCombatRolePred r]
  | .counterCount _ _ rhs => unfold mapObjectPred; dsimp only [id]; rw [id_mapValueExpr rhs]
  | .sameAs r => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectRef r]
  | .otherThan r => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectRef r]
  | .controlledBy pf => unfold mapObjectPred; dsimp only [id]; rw [id_mapPlayerFilter pf]
  | .ownedBy pf => unfold mapObjectPred; dsimp only [id]; rw [id_mapPlayerFilter pf]
  | .attachedTo host => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectExpr host]
  | .attachedToPlayer pf => unfold mapObjectPred; dsimp only [id]; rw [id_mapPlayerFilter pf]
  | .hasAttachment flt => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectFilter flt]
  | .targets tgt => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectOrPlayerExpr tgt]
  | .shares _ o => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectExpr o]
  | .history h => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectHistoryPred h]
termination_by sizeOf op

theorem id_mapObjectFilter (flt : ObjectFilter) :
    ({} : ExprTransform).mapObjectFilter flt = flt := by
  match flt with
  | ⟨zones, pred⟩ => unfold mapObjectFilter; rw [id_mapZoneSetSpec zones, id_mapObjectPred pred]
termination_by sizeOf flt

theorem id_mapObjectExpr (oe : ObjectExpr) :
    ({} : ExprTransform).mapObjectExpr oe = oe := by
  match oe with
  | .this | .target _ | .allTargets | .attachedHost | .triggerSubject
  | .stepObjects _ | .costPaidObjects => unfold mapObjectExpr; rfl
  | .targetsOf o => unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr o]
  | .linkedExile o => unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr o]
  | .linkedObjects o => unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr o]
  | .inZones zs pred =>
    unfold mapObjectExpr; dsimp only [id]; rw [id_mapZoneSetSpec zs, id_mapObjectPred pred]
  | .topOfLibrary owner cnt =>
    unfold mapObjectExpr; dsimp only [id]; rw [id_mapPlayerExpr owner, id_mapValueExpr cnt]
  | .extremum _ _ o => unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr o]
  | .filter objs pred =>
    unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr objs, id_mapObjectPred pred]
  | .union es =>
    unfold mapObjectExpr; dsimp only [id]
    rw [array_attach_map_id]
    intro e he
    have : sizeOf e < sizeOf (ObjectExpr.union es) := by
      have := Array.sizeOf_lt_of_mem he; simp only [ObjectExpr.union.sizeOf_spec]; omega
    exact id_mapObjectExpr e
  | .diff a b =>
    unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr a, id_mapObjectExpr b]
termination_by sizeOf oe

theorem id_mapValueExpr (ve : ValueExpr) :
    ({} : ExprTransform).mapValueExpr ve = ve := by
  match ve with
  | .const _ | .chosenX | .eventAmount | .targetCount | .stepMetric _ _ | .chosenNumberOnSource => unfold mapValueExpr; rfl
  | .objectStat _ o | .counterCount _ o | .aggregate _ _ o | .basicLandTypeCount o
  | .cardTypeCount o | .subtypeCount _ o | .colorCountAmong o | .manaSymbols _ o
  | .manaSpent o _ | .castCount _ o =>
    unfold mapValueExpr; dsimp only [id]; rw [id_mapObjectExpr o]
  | .playerMetric _ who => unfold mapValueExpr; dsimp only [id]; rw [id_mapPlayerExpr who]
  | .maxControlled pf pred =>
    unfold mapValueExpr; dsimp only [id]; rw [id_mapPlayerFilter pf, id_mapObjectPred pred]
  | .countSacrificedThisTurn who pred _ =>
    unfold mapValueExpr; dsimp only [id]; rw [id_mapPlayerExpr who, id_mapObjectPred pred]
  | .binary _ a b =>
    unfold mapValueExpr; dsimp only [id]; rw [id_mapValueExpr a, id_mapValueExpr b]
termination_by sizeOf ve

end

theorem id_mapLibraryPosSpec (pos : LibraryPosSpec) :
    ({} : ExprTransform).mapLibraryPosSpec pos = pos := by
  cases pos with
  | fromTop v => simp [mapLibraryPosSpec, id_mapValueExpr]
  | _ => rfl

theorem id_mapEventPattern (pat : EventPattern) :
    ({} : ExprTransform).mapEventPattern pat = pat := by
  cases pat <;> simp [mapEventPattern, id_mapObjectPred]

theorem id_mapEventHistoryPred (hp : EventHistoryPred) :
    ({} : ExprTransform).mapEventHistoryPred hp = hp := by
  cases hp <;> simp [mapEventHistoryPred, id_mapPlayerFilter, id_mapEventPattern]

theorem id_mapCondition (c : Condition) :
    ({} : ExprTransform).mapCondition c = c := by
  match c with
  | .cmp _ a b => unfold mapCondition; dsimp only [id]; rw [id_mapValueExpr a, id_mapValueExpr b]
  | .exists o => unfold mapCondition; dsimp only [id]; rw [id_mapObjectExpr o]
  | .forAll o p => unfold mapCondition; dsimp only [id]; rw [id_mapObjectExpr o, id_mapObjectPred p]
  | .allShare o _ => unfold mapCondition; dsimp only [id]; rw [id_mapObjectExpr o]
  | .playerPred w p => unfold mapCondition; dsimp only [id]; rw [id_mapPlayerExpr w, id_mapPlayerPred p]
  | .castPred cp => unfold mapCondition; dsimp only [id]; rw [id_mapCastContextPred cp]
  | .turnHistory hp => unfold mapCondition; dsimp only [id]; rw [id_mapEventHistoryPred hp]
  | .stepSucceeded _ | .duringStep _ | .duringPhase _ | .isYourTurn | .isNight => unfold mapCondition; rfl
  | .all cs =>
    unfold mapCondition; dsimp only [id]
    rw [array_attach_map_id]
    intro c' hc'
    have : sizeOf c' < sizeOf (Condition.all cs) := by
      have := Array.sizeOf_lt_of_mem hc'; simp only [Condition.all.sizeOf_spec]; omega
    exact id_mapCondition c'
  | .any cs =>
    unfold mapCondition; dsimp only [id]
    rw [array_attach_map_id]
    intro c' hc'
    have : sizeOf c' < sizeOf (Condition.any cs) := by
      have := Array.sizeOf_lt_of_mem hc'; simp only [Condition.any.sizeOf_spec]; omega
    exact id_mapCondition c'
  | .not inner => unfold mapCondition; dsimp only [id]; rw [id_mapCondition inner]
termination_by sizeOf c

theorem id_mapDurationExpr (d : DurationExpr) :
    ({} : ExprTransform).mapDurationExpr d = d := by
  cases d <;> simp [mapDurationExpr, id_mapPlayerExpr, id_mapObjectExpr]

end ExprTransform

/-! ### `AstTransform` Default Identity Laws -/

namespace AstTransform

theorem id_mapManaPoolPalette (pal : ManaPoolPalette) :
    ({} : AstTransform).mapManaPoolPalette pal = pal := by
  cases pal <;> simp [mapManaPoolPalette, ExprTransform.id_mapPlayerExpr, ExprTransform.id_mapObjectExpr]

theorem id_mapManaSpec (ms : ManaSpec) : ({} : AstTransform).mapManaSpec ms = ms := by
  cases ms with
  | sequence items =>
    simp only [mapManaSpec]
    congr 1
    exact array_map_id_of (fun (t, v) => by simp [ExprTransform.id_mapValueExpr])
  | oneOf pal amt => simp [mapManaSpec, id_mapManaPoolPalette, ExprTransform.id_mapValueExpr]
  | combination pal amt => simp [mapManaSpec, id_mapManaPoolPalette, ExprTransform.id_mapValueExpr]
  | colorAmong pal _ => simp [mapManaSpec, id_mapManaPoolPalette]
  | oneOfEachColor objs => simp [mapManaSpec, ExprTransform.id_mapObjectExpr]

theorem id_mapManaProductionSpec (m : ManaProductionSpec) :
    ({} : AstTransform).mapManaProductionSpec m = m := by
  cases m; simp [mapManaProductionSpec, id_mapManaSpec]

theorem id_mapCostCountSpec (c : CostCountSpec) :
    ({} : AstTransform).mapCostCountSpec c = c := by
  cases c <;> simp [mapCostCountSpec, ExprTransform.id_mapValueExpr]

theorem id_mapSelfOrFilter (s : SelfOrFilter) :
    ({} : AstTransform).mapSelfOrFilter s = s := by
  cases s <;> simp [mapSelfOrFilter, ExprTransform.id_mapObjectPred]

theorem id_mapDiscardCostTarget (d : DiscardCostTarget) :
    ({} : AstTransform).mapDiscardCostTarget d = d := by
  cases d <;> simp [mapDiscardCostTarget, ExprTransform.id_mapObjectPred]

theorem id_mapCounterCostTarget (c : CounterCostTarget) :
    ({} : AstTransform).mapCounterCostTarget c = c := by
  cases c <;> simp [mapCounterCostTarget, ExprTransform.id_mapObjectPred]

mutual

theorem id_mapCostItem (item : CostItem) : ({} : AstTransform).mapCostItem item = item := by
  match item with
  | .mana _ | .loyalty _ | .tapSelf | .untapSelf | .payAnyLife | .behold _ | .forage => unfold mapCostItem; rfl
  | .tapObjects cnt flt | .reveal cnt flt =>
    unfold mapCostItem; rw [id_mapCostCountSpec cnt, ExprTransform.id_mapObjectPred flt]
  | .payLife amt | .waterbend amt =>
    unfold mapCostItem; rw [ExprTransform.id_mapValueExpr amt]
  | .sacrifice cnt what | .removeCounters cnt _ what | .returnToHand cnt what =>
    unfold mapCostItem; rw [id_mapCostCountSpec cnt, id_mapSelfOrFilter what]
  | .discard cnt what =>
    unfold mapCostItem; rw [id_mapCostCountSpec cnt, id_mapDiscardCostTarget what]
  | .exile cnt zs what _ | .putOnLibrary cnt zs what _ =>
    unfold mapCostItem
    rw [id_mapCostCountSpec cnt, ExprTransform.id_mapZoneSetSpec zs, id_mapSelfOrFilter what]
  | .putCounters cnt _ tgt =>
    unfold mapCostItem; rw [ExprTransform.id_mapValueExpr cnt, id_mapCounterCostTarget tgt]
  | .havePlayerDraw who cnt | .havePlayerGainLife who cnt =>
    unfold mapCostItem; rw [ExprTransform.id_mapPlayerExpr who, ExprTransform.id_mapValueExpr cnt]
  | .or choices =>
    unfold mapCostItem
    rw [array_attach_map_id]
    intro c hc
    have : sizeOf c < sizeOf (CostItem.or choices) := by
      have := Array.sizeOf_lt_of_mem hc; simp only [CostItem.or.sizeOf_spec]; omega
    exact id_mapCostSpec c
termination_by sizeOf item

theorem id_mapCostSpec (cs : CostSpec) : ({} : AstTransform).mapCostSpec cs = cs := by
  match cs with
  | ⟨items, bindVar?⟩ =>
    unfold mapCostSpec
    congr 1
    rw [array_attach_map_id]
    intro i hi
    have : sizeOf i < sizeOf (CostSpec.mk items bindVar?) := by
      have := Array.sizeOf_lt_of_mem hi; simp; omega
    exact id_mapCostItem i
termination_by sizeOf cs

end

theorem id_mapAdditionalCostSpec (ac : AdditionalCostSpec) :
    ({} : AstTransform).mapAdditionalCostSpec ac = ac := by
  cases ac; simp [mapAdditionalCostSpec, id_mapCostSpec]

theorem id_mapAlternativeCostSpec (ac : AlternativeCostSpec) :
    ({} : AstTransform).mapAlternativeCostSpec ac = ac := by
  cases ac
  simp [mapAlternativeCostSpec, id_mapCostSpec, option_map_id_of ExprTransform.id_mapCondition]

theorem id_mapQualityFilter (qf : QualityFilter) :
    ({} : AstTransform).mapQualityFilter qf = qf := by
  cases qf <;> simp [mapQualityFilter, ExprTransform.id_mapColorRef,
    ExprTransform.id_mapSubtypeRef, ExprTransform.id_mapObjectPred]

theorem id_mapProtectionQuality (pq : ProtectionQuality) :
    ({} : AstTransform).mapProtectionQuality pq = pq := by
  cases pq <;> simp [mapProtectionQuality, ExprTransform.id_mapColorRef,
    ExprTransform.id_mapSubtypeRef, ExprTransform.id_mapObjectPred]

theorem id_mapKeywordAbility (kw : KeywordAbility) :
    ({} : AstTransform).mapKeywordAbility kw = kw := by
  cases kw <;> simp [mapKeywordAbility, option_map_id_of id_mapQualityFilter,
    id_mapCostSpec, id_mapProtectionQuality, ExprTransform.id_mapObjectPred,
    ExprTransform.id_mapObjectFilter, option_map_id_of ExprTransform.id_mapObjectPred]

theorem id_mapGroupTargetConstraint (gc : GroupTargetConstraint) :
    ({} : AstTransform).mapGroupTargetConstraint gc = gc := by
  cases gc <;> simp [mapGroupTargetConstraint, ExprTransform.id_mapValueExpr]

theorem id_mapRecipientPred (rp : RecipientPred) :
    ({} : AstTransform).mapRecipientPred rp = rp := by
  cases rp <;> simp [mapRecipientPred, ExprTransform.id_mapObjectRef,
    ExprTransform.id_mapObjectPred, ExprTransform.id_mapPlayerFilter]

theorem id_mapTargetDomain (td : TargetDomain) :
    ({} : AstTransform).mapTargetDomain td = td := by
  match td with
  | .object zs pred =>
    unfold mapTargetDomain; rw [ExprTransform.id_mapZoneSetSpec zs, ExprTransform.id_mapObjectPred pred]
  | .player pf => unfold mapTargetDomain; rw [ExprTransform.id_mapPlayerFilter pf]
  | .anyTarget rp => unfold mapTargetDomain; rw [id_mapRecipientPred rp]
  | .stackAbility ctrl src _ =>
    unfold mapTargetDomain; rw [ExprTransform.id_mapPlayerFilter ctrl, ExprTransform.id_mapObjectPred src]
  | .anyOf ds =>
    unfold mapTargetDomain
    rw [array_attach_map_id]
    intro d hd
    have : sizeOf d < sizeOf (TargetDomain.anyOf ds) := by
      have := Array.sizeOf_lt_of_mem hd; simp only [TargetDomain.anyOf.sizeOf_spec]; omega
    exact id_mapTargetDomain d
termination_by sizeOf td

theorem id_mapTargetSlot (sl : TargetSlot) :
    ({} : AstTransform).mapTargetSlot sl = sl := by
  cases sl
  simp [mapTargetSlot, id_mapTargetDomain,
    option_map_id_of (f := fun (p : DivisionKind × ValueExpr) => (p.1, ({} : ExprTransform).mapValueExpr p.2))
      (fun ⟨_, _⟩ => by simp [ExprTransform.id_mapValueExpr]),
    option_map_id_of id_mapGroupTargetConstraint,
    option_map_id_of ExprTransform.id_mapPlayerFilter,
    option_map_id_of (f := fun (p : Condition × TargetDomain) =>
      (({} : ExprTransform).mapCondition p.1, p.2))
      (fun ⟨_, _⟩ => by simp [ExprTransform.id_mapCondition]),
    option_map_id_of ExprTransform.id_mapCondition,
    option_map_id_of ExprTransform.id_mapValueExpr]

theorem id_mapCrossSlotRelation (r : CrossSlotRelation) :
    ({} : AstTransform).mapCrossSlotRelation r = r := by
  cases r <;> simp [mapCrossSlotRelation, id_mapGroupTargetConstraint]

theorem id_mapCrossSlotConstraint (c : CrossSlotConstraint) :
    ({} : AstTransform).mapCrossSlotConstraint c = c := by
  cases c; simp [mapCrossSlotConstraint, id_mapCrossSlotRelation]

theorem id_mapTargetSpec (ts : TargetSpec) :
    ({} : AstTransform).mapTargetSpec ts = ts := by
  cases ts
  simp [mapTargetSpec, array_map_id_of id_mapTargetSlot, array_map_id_of id_mapCrossSlotConstraint]

theorem id_mapTurnOwnerSpec (t : TurnOwnerSpec) :
    ({} : AstTransform).mapTurnOwnerSpec t = t := by
  cases t <;> simp [mapTurnOwnerSpec, ExprTransform.id_mapPlayerFilter, ExprTransform.id_mapObjectExpr]

theorem id_mapZoneEndpointSpec (z : ZoneEndpointSpec) :
    ({} : AstTransform).mapZoneEndpointSpec z = z := by
  cases z <;> simp [mapZoneEndpointSpec, ExprTransform.id_mapZoneSetSpec]

theorem id_mapAttackTargetFilter (a : AttackTargetFilter) :
    ({} : AstTransform).mapAttackTargetFilter a = a := by
  cases a <;> simp [mapAttackTargetFilter, ExprTransform.id_mapPlayerFilter]

theorem id_mapTargetSubjectFilter (t : TargetSubjectFilter) :
    ({} : AstTransform).mapTargetSubjectFilter t = t := by
  cases t <;> simp [mapTargetSubjectFilter, ExprTransform.id_mapObjectPred]

theorem id_mapTriggerPattern (tp : TriggerPattern) :
    ({} : AstTransform).mapTriggerPattern tp = tp := by
  match tp with
  | .whenCond inner c =>
    unfold mapTriggerPattern; rw [id_mapTriggerPattern inner, ExprTransform.id_mapCondition c]
  | .or a b =>
    unfold mapTriggerPattern; rw [id_mapTriggerPattern a, id_mapTriggerPattern b]
  | .zoneChange .. | .createTokens .. | .sacrifice .. | .drawCard .. | .discard ..
  | .becomesTapped .. | .becomesUntapped .. | .phasesOut .. | .becomesUnattached ..
  | .controlLost .. | .putCounters .. | .lastCounterRemoved .. | .championed ..
  | .attacks .. | .blocks .. | .becomesBlocked ..
  | .exerts .. | .damageDealt .. | .gainLife .. | .loseLife .. | .castSpell ..
  | .copySpell .. | .playLand ..
  | .activateAbility .. | .becomesTarget .. | .spellCountered .. | .playerAction ..
  | .stepBegins .. | .stackObjectResolves .. | .abilityTriggers .. =>
    simp [mapTriggerPattern, ExprTransform.id_mapObjectPred, id_mapZoneEndpointSpec,
      ExprTransform.id_mapPlayerFilter, id_mapAttackTargetFilter, ExprTransform.id_mapRecipientFilter,
      id_mapTargetSubjectFilter, id_mapTurnOwnerSpec,
      option_map_id_of ExprTransform.id_mapPlayerFilter,
      option_map_id_of ExprTransform.id_mapRecipientFilter]
termination_by sizeOf tp

theorem id_mapActivationMechanicTag (t : ActivationMechanicTag) :
    ({} : AstTransform).mapActivationMechanicTag t = t := by
  cases t <;> simp [mapActivationMechanicTag, option_map_id_of ExprTransform.id_mapObjectPred]

theorem id_mapActivationCostReduction (r : ActivationCostReduction) :
    ({} : AstTransform).mapActivationCostReduction r = r := by
  cases r
  simp [mapActivationCostReduction, ExprTransform.id_mapValueExpr,
    option_map_id_of ExprTransform.id_mapCondition]

theorem id_mapCdaSpec (c : CdaSpec) : ({} : AstTransform).mapCdaSpec c = c := by
  cases c <;> simp [mapCdaSpec, option_map_id_of ExprTransform.id_mapValueExpr]

theorem id_mapStaticSubject (s : StaticSubject) : ({} : AstTransform).mapStaticSubject s = s := by
  cases s <;> simp [mapStaticSubject, ExprTransform.id_mapObjectFilter]

theorem id_mapStaticPlayerRule (r : StaticPlayerRule) :
    ({} : AstTransform).mapStaticPlayerRule r = r := by
  cases r <;> simp [mapStaticPlayerRule, ExprTransform.id_mapPlayerFilter,
    option_map_id_of id_mapQualityFilter, id_mapProtectionQuality,
    ExprTransform.id_mapObjectPred, ExprTransform.id_mapObjectFilter,
    id_mapActivationMechanicTag]

theorem id_mapRulebreakerSpec (r : RulebreakerSpec) :
    ({} : AstTransform).mapRulebreakerSpec r = r := by
  cases r <;> simp [mapRulebreakerSpec, ExprTransform.id_mapObjectPred]

theorem id_mapStaticPlayRule (r : StaticPlayRule) :
    ({} : AstTransform).mapStaticPlayRule r = r := by
  cases r <;> simp [mapStaticPlayRule, ExprTransform.id_mapPlayerFilter,
    ExprTransform.id_mapObjectPred, option_map_id_of ExprTransform.id_mapPlayerFilter,
    option_map_id_of ExprTransform.id_mapObjectPred, id_mapKeywordAbility, id_mapCostSpec,
    ExprTransform.id_mapCondition, id_mapRulebreakerSpec]

theorem id_mapStaticCombatRule (r : StaticCombatRule) :
    ({} : AstTransform).mapStaticCombatRule r = r := by
  cases r <;> simp [mapStaticCombatRule, id_mapStaticSubject, ExprTransform.id_mapCondition,
    ExprTransform.id_mapObjectPred, ExprTransform.id_mapPlayerFilter, id_mapCostSpec,
    option_map_id_of ExprTransform.id_mapObjectPred, option_map_id_of ExprTransform.id_mapCondition,
    ExprTransform.id_mapObjectFilter]

theorem id_mapStaticTriggerRule (r : StaticTriggerRule) :
    ({} : AstTransform).mapStaticTriggerRule r = r := by
  cases r <;> simp [mapStaticTriggerRule, ExprTransform.id_mapObjectFilter,
    option_map_id_of ExprTransform.id_mapEventPattern]

theorem id_mapStaticGameRule (r : StaticGameRule) :
    ({} : AstTransform).mapStaticGameRule r = r := by
  cases r <;> simp [mapStaticGameRule, id_mapStaticSubject,
    option_map_id_of ExprTransform.id_mapCondition, ExprTransform.id_mapObjectFilter,
    ExprTransform.id_mapObjectPred, ExprTransform.id_mapPlayerFilter]

theorem id_mapCostTargetSpec (c : CostTargetSpec) :
    ({} : AstTransform).mapCostTargetSpec c = c := by
  cases c <;> simp [mapCostTargetSpec, ExprTransform.id_mapPlayerFilter,
    ExprTransform.id_mapObjectPred, option_map_id_of id_mapActivationMechanicTag,
    ExprTransform.id_mapObjectFilter, option_map_id_of ExprTransform.id_mapObjectPred]

theorem id_mapCostModification (m : CostModification) :
    ({} : AstTransform).mapCostModification m = m := by
  cases m <;> simp [mapCostModification, ExprTransform.id_mapValueExpr, id_mapCostSpec]

theorem id_mapRuleModification (rm : RuleModification) :
    ({} : AstTransform).mapRuleModification rm = rm := by
  match rm with
  | .player r => unfold mapRuleModification; rw [id_mapStaticPlayerRule r]
  | .play r => unfold mapRuleModification; rw [id_mapStaticPlayRule r]
  | .combat r => unfold mapRuleModification; rw [id_mapStaticCombatRule r]
  | .trigger r => unfold mapRuleModification; rw [id_mapStaticTriggerRule r]
  | .game r => unfold mapRuleModification; rw [id_mapStaticGameRule r]
  | .costMod tgt mod _ =>
    unfold mapRuleModification; rw [id_mapCostTargetSpec tgt, id_mapCostModification mod]
  | .all rs =>
    unfold mapRuleModification
    rw [array_attach_map_id]
    intro r hr
    have : sizeOf r < sizeOf (RuleModification.all rs) := by
      have := Array.sizeOf_lt_of_mem hr; simp only [RuleModification.all.sizeOf_spec]; omega
    exact id_mapRuleModification r
termination_by sizeOf rm

theorem id_mapDestOwnerSpec (d : DestOwnerSpec) :
    ({} : AstTransform).mapDestOwnerSpec d = d := by
  cases d <;> simp [mapDestOwnerSpec, ExprTransform.id_mapPlayerExpr]

theorem id_mapDestZoneSpec (d : DestZoneSpec) :
    ({} : AstTransform).mapDestZoneSpec d = d := by
  cases d <;> simp [mapDestZoneSpec, id_mapDestOwnerSpec, ExprTransform.id_mapLibraryPosSpec]

theorem id_mapGrantPlayPermSpec (g : GrantPlayPermSpec) :
    ({} : AstTransform).mapGrantPlayPermSpec g = g := by
  cases g
  simp [mapGrantPlayPermSpec, ExprTransform.id_mapDurationExpr,
    option_map_id_of ExprTransform.id_mapValueExpr,
    option_map_id_of ExprTransform.id_mapCondition,
    option_map_id_of ExprTransform.id_mapObjectPred,
    option_map_id_of ExprTransform.id_mapPlayerExpr]

theorem id_mapDelayedReturnSpec (d : DelayedReturnSpec) :
    ({} : AstTransform).mapDelayedReturnSpec d = d := by
  cases d <;> simp [mapDelayedReturnSpec, id_mapDestOwnerSpec, ExprTransform.id_mapObjectPred]

theorem id_mapExprCountRange (c : ExprCountRange) :
    ({} : AstTransform).mapExprCountRange c = c := by
  cases c <;> simp [mapExprCountRange, ExprTransform.id_mapValueExpr]

theorem id_mapMoveChoiceSpec (c : MoveChoiceSpec) :
    ({} : AstTransform).mapMoveChoiceSpec c = c := by
  cases c
  simp [mapMoveChoiceSpec, id_mapDestOwnerSpec, id_mapExprCountRange,
    option_map_id_of ExprTransform.id_mapObjectPred,
    option_map_id_of id_mapGroupTargetConstraint]

theorem id_mapMoveMods (m : MoveMods) :
    ({} : AstTransform).mapMoveMods m = m := by
  cases m
  simp [mapMoveMods,
    option_map_id_of ExprTransform.id_mapObjectExpr,
    array_map_id_of (f := fun (p : CounterKind × ValueExpr) => (p.1, ({} : ExprTransform).mapValueExpr p.2))
      (fun ⟨_, _⟩ => by simp [ExprTransform.id_mapValueExpr]),
    array_map_id_of (f := fun (p : ObjectPred × CounterKind × ValueExpr) =>
      (({} : ExprTransform).mapObjectPred p.1, p.2.1, ({} : ExprTransform).mapValueExpr p.2.2))
      (fun ⟨_, _, _⟩ => by simp [ExprTransform.id_mapObjectPred, ExprTransform.id_mapValueExpr]),
    option_map_id_of id_mapDelayedReturnSpec,
    option_map_id_of id_mapGrantPlayPermSpec,
    option_map_id_of id_mapMoveChoiceSpec,
    array_map_id_of id_mapKeywordAbility]

theorem id_mapDelayedTokenAction (d : DelayedTokenAction) :
    ({} : AstTransform).mapDelayedTokenAction d = d := by
  cases d <;> simp [mapDelayedTokenAction, ExprTransform.id_mapCondition]

theorem id_mapEnterMods (m : EnterMods) :
    ({} : AstTransform).mapEnterMods m = m := by
  cases m
  simp [mapEnterMods,
    option_map_id_of ExprTransform.id_mapPlayerExpr,
    option_map_id_of ExprTransform.id_mapObjectExpr,
    array_map_id_of (f := fun (p : CounterKind × ValueExpr) => (p.1, ({} : ExprTransform).mapValueExpr p.2))
      (fun ⟨_, _⟩ => by simp [ExprTransform.id_mapValueExpr]),
    array_map_id_of id_mapKeywordAbility,
    option_map_id_of id_mapDelayedTokenAction]

theorem id_mapRecipientExpr (r : RecipientExpr) :
    ({} : AstTransform).mapRecipientExpr r = r := by
  cases r <;> simp [mapRecipientExpr, ExprTransform.id_mapObjectExpr, ExprTransform.id_mapPlayerExpr]

theorem id_mapDamageOp (op : DamageOp) : ({} : AstTransform).mapDamageOp op = op := by
  cases op <;> simp [mapDamageOp, ExprTransform.id_mapObjectExpr, id_mapRecipientExpr,
    ExprTransform.id_mapValueExpr]

theorem id_mapLifeOp (op : LifeOp) : ({} : AstTransform).mapLifeOp op = op := by
  cases op <;> simp [mapLifeOp, ExprTransform.id_mapPlayerExpr, ExprTransform.id_mapValueExpr]

theorem id_mapCounterModifyMode (m : CounterModifyMode) :
    ({} : AstTransform).mapCounterModifyMode m = m := by
  cases m <;> simp [mapCounterModifyMode, ExprTransform.id_mapValueExpr,
    id_mapExprCountRange, ExprTransform.id_mapObjectExpr]

theorem id_mapPermanentOp (op : PermanentOp) : ({} : AstTransform).mapPermanentOp op = op := by
  cases op <;> simp [mapPermanentOp, ExprTransform.id_mapObjectExpr,
    option_map_id_of id_mapMoveChoiceSpec, id_mapCounterModifyMode,
    ExprTransform.id_mapPlayerExpr, option_map_id_of ExprTransform.id_mapPlayerExpr,
    ExprTransform.id_mapObjectFilter, ExprTransform.id_mapDurationExpr]

theorem id_mapInspectSource (s : InspectSource) :
    ({} : AstTransform).mapInspectSource s = s := by
  cases s <;> simp [mapInspectSource, ExprTransform.id_mapPlayerExpr,
    ExprTransform.id_mapValueExpr, ExprTransform.id_mapObjectPred]

theorem id_mapInspectAction (a : InspectAction) :
    ({} : AstTransform).mapInspectAction a = a := by
  cases a <;> simp [mapInspectAction, ExprTransform.id_mapObjectPred, id_mapExprCountRange,
    id_mapDestZoneSpec, id_mapMoveMods, ExprTransform.id_mapPlayerExpr]

theorem id_mapInspectLibrarySpec (s : InspectLibrarySpec) :
    ({} : AstTransform).mapInspectLibrarySpec s = s := by
  cases s
  simp [mapInspectLibrarySpec, id_mapInspectSource, id_mapInspectAction, ExprTransform.id_mapPlayerExpr]

theorem id_mapSearchLibrarySpec (s : SearchLibrarySpec) :
    ({} : AstTransform).mapSearchLibrarySpec s = s := by
  cases s
  simp [mapSearchLibrarySpec, ExprTransform.id_mapPlayerExpr, ExprTransform.id_mapZoneSetSpec,
    ExprTransform.id_mapObjectPred, id_mapExprCountRange,
    option_map_id_of id_mapGroupTargetConstraint, id_mapDestZoneSpec, id_mapMoveMods,
    option_map_id_of ExprTransform.id_mapCondition]

theorem id_mapResolutionChoiceKind (k : ResolutionChoiceKind) :
    ({} : AstTransform).mapResolutionChoiceKind k = k := by
  cases k <;> simp [mapResolutionChoiceKind, array_map_id_of id_mapKeywordAbility]

theorem id_mapPlayerOp (op : PlayerOp) : ({} : AstTransform).mapPlayerOp op = op := by
  cases op <;> simp [mapPlayerOp, ExprTransform.id_mapPlayerExpr, ExprTransform.id_mapValueExpr,
    id_mapInspectLibrarySpec, id_mapSearchLibrarySpec, ExprTransform.id_mapObjectExpr,
    option_map_id_of id_mapExprCountRange, id_mapManaProductionSpec,
    option_map_id_of ExprTransform.id_mapObjectExpr, option_map_id_of ExprTransform.id_mapCondition,
    id_mapResolutionChoiceKind, ExprTransform.id_mapPlayerFilter]

theorem id_mapTurnOp (op : TurnOp) : ({} : AstTransform).mapTurnOp op = op := by
  cases op <;> simp [mapTurnOp, ExprTransform.id_mapPlayerExpr,
    option_map_id_of id_mapRuleModification]

theorem id_mapStackOp (op : StackOp) : ({} : AstTransform).mapStackOp op = op := by
  cases op <;> simp [mapStackOp, ExprTransform.id_mapObjectExpr, ExprTransform.id_mapValueExpr,
    id_mapGrantPlayPermSpec, option_map_id_of ExprTransform.id_mapObjectPred,
    option_map_id_of ExprTransform.id_mapPlayerExpr]

theorem id_mapForEachSpec (fe : ForEachSpec) : ({} : AstTransform).mapForEachSpec fe = fe := by
  cases fe <;> simp [mapForEachSpec, ExprTransform.id_mapPlayerFilter,
    ExprTransform.id_mapPlayerExpr, ExprTransform.id_mapObjectExpr, ExprTransform.id_mapValueExpr,
    id_mapExprCountRange]

mutual

theorem id_mapGrantedAbility (ga : GrantedAbility) :
    ({} : AstTransform).mapGrantedAbility ga = ga := by
  match ga with
  | .keyword kw => unfold mapGrantedAbility; rw [id_mapKeywordAbility kw]
  | .activated ab => unfold mapGrantedAbility; rw [id_mapActivatedAbility ab]
  | .triggered ab => unfold mapGrantedAbility; rw [id_mapTriggeredAbility ab]
  | .static sa => unfold mapGrantedAbility; rw [id_mapStaticAbility sa]
termination_by sizeOf ga

theorem id_mapCustomTokenSpec (cs : CustomTokenSpec) :
    ({} : AstTransform).mapCustomTokenSpec cs = cs := by
  match cs with
  | ⟨name?, supertypes, types, subtypes, colors, power?, toughness?, loyalty?, keywords, abilities⟩ =>
    unfold mapCustomTokenSpec
    rw [option_map_id_of ExprTransform.id_mapValueExpr,
        option_map_id_of ExprTransform.id_mapValueExpr,
        array_map_id_of id_mapKeywordAbility,
        array_attach_map_id]
    intro ga hga
    have : sizeOf ga < sizeOf (CustomTokenSpec.mk name? supertypes types subtypes colors power? toughness? loyalty? keywords abilities) := by
      have := Array.sizeOf_lt_of_mem hga; simp; omega
    exact id_mapGrantedAbility ga
termination_by sizeOf cs

theorem id_mapCopyModification (cm : CopyModification) :
    ({} : AstTransform).mapCopyModification cm = cm := by
  match cm with
  | .setName _ | .setBasePT _ _ | .addSupertypes _ | .addTypes _
  | .addSubtypes _ | .replaceCreatureSubtypes _ | .addColors _ | .removeSupertype _ => unfold mapCopyModification; rfl
  | .addKeywords ks =>
    unfold mapCopyModification; rw [array_map_id_of id_mapKeywordAbility]
  | .addKeywordIfMissing _ kw =>
    unfold mapCopyModification; rw [id_mapKeywordAbility kw]
  | .addAbilities abs =>
    unfold mapCopyModification
    rw [array_attach_map_id]
    intro ga hga
    have : sizeOf ga < sizeOf (CopyModification.addAbilities abs) := by
      have := Array.sizeOf_lt_of_mem hga; simp only [CopyModification.addAbilities.sizeOf_spec]; omega
    exact id_mapGrantedAbility ga
termination_by sizeOf cm

theorem id_mapTokenSpec (ts : TokenSpec) : ({} : AstTransform).mapTokenSpec ts = ts := by
  match ts with
  | .predefined _ | .namedCard _ => unfold mapTokenSpec; rfl
  | .custom cs => unfold mapTokenSpec; rw [id_mapCustomTokenSpec cs]
  | .copyOf ref mods =>
    unfold mapTokenSpec
    rw [ExprTransform.id_mapObjectExpr ref, array_attach_map_id]
    intro m hm
    have : sizeOf m < sizeOf (TokenSpec.copyOf ref mods) := by
      have := Array.sizeOf_lt_of_mem hm; simp only [TokenSpec.copyOf.sizeOf_spec]; omega
    exact id_mapCopyModification m
termination_by sizeOf ts

theorem id_mapStaticReplacementSpec (sr : StaticReplacementSpec) :
    ({} : AstTransform).mapStaticReplacementSpec sr = sr := by
  match sr with
  | .asEntersMayCopy flt dur mods cc =>
    unfold mapStaticReplacementSpec
    rw [ExprTransform.id_mapObjectFilter flt, ExprTransform.id_mapDurationExpr dur, array_attach_map_id]
    intro m hm
    have : sizeOf m < sizeOf (StaticReplacementSpec.asEntersMayCopy flt dur mods cc) := by
      have := Array.sizeOf_lt_of_mem hm; simp only [StaticReplacementSpec.asEntersMayCopy.sizeOf_spec]; omega
    exact id_mapCopyModification m
  | .exileInsteadOfDying sc tok? =>
    unfold mapStaticReplacementSpec
    rw [ExprTransform.id_mapObjectFilter sc]
    match tok? with
    | none => rfl
    | some tok => dsimp only [id]; rw [id_mapTokenSpec tok]
  | .extraTokenWith w tp tok n =>
    unfold mapStaticReplacementSpec
    rw [ExprTransform.id_mapPlayerFilter w, ExprTransform.id_mapObjectPred tp, id_mapTokenSpec tok]
  | .replaceTokens w tp tok opt =>
    unfold mapStaticReplacementSpec
    rw [ExprTransform.id_mapPlayerFilter w, ExprTransform.id_mapObjectPred tp, id_mapTokenSpec tok]
  | .all specs =>
    unfold mapStaticReplacementSpec
    rw [array_attach_map_id]
    intro s hs
    have : sizeOf s < sizeOf (StaticReplacementSpec.all specs) := by
      have := Array.sizeOf_lt_of_mem hs; simp only [StaticReplacementSpec.all.sizeOf_spec]; omega
    exact id_mapStaticReplacementSpec s
  | .entersTapped .. | .entersTappedUnlessPay .. | .entersUntapped ..
  | .entersTappedAndAttacking .. | .entersWithCounters .. | .entersWithDesignation ..
  | .asEntersChoose .. | .saveFromDestroyRemoveCounters .. | .multiplyTokens ..
  | .extraDraw .. | .extraDrawOnConnive .. | .modifyCountersPut .. | .preventDamage ..
  | .preventDamageToPlayer .. | .modifyDamage .. | .healOtherDamageWhenDealt ..
  | .unspentManaBecomesColorless .. | .exileOnLeaveStack
  | .entersTappedAndAttackingSameDefender | .modifyLifeGain .. | .modifyLifeLoss ..
  | .replaceDrawWithRevealUntil .. | .modifyMill ..
  | .redirectDraw .. | .shuffleIntoLibraryInsteadOfGraveyard ..
  | .exileInsteadOfGraveyard .. | .discardToLibraryTop .. | .winOnEmptyLibraryDraw .. =>
    simp [mapStaticReplacementSpec, id_mapStaticSubject,
      option_map_id_of ExprTransform.id_mapCondition, id_mapCostSpec,
      ExprTransform.id_mapObjectFilter, ExprTransform.id_mapValueExpr,
      ExprTransform.id_mapPlayerFilter, option_map_id_of ExprTransform.id_mapPlayerFilter,
      option_map_id_of ExprTransform.id_mapValueExpr, option_map_id_of ExprTransform.id_mapObjectPred,
      ExprTransform.id_mapRecipientFilter]
termination_by sizeOf sr

theorem id_mapEmblemSpec (e : EmblemSpec) : ({} : AstTransform).mapEmblemSpec e = e := by
  match e with
  | ⟨sas, tas, aas⟩ =>
    unfold mapEmblemSpec
    have h1 : sas.attach.map (fun ⟨sa, _⟩ => ({} : AstTransform).mapStaticAbility sa) = sas :=
      array_attach_map_id (fun sa hsa =>
        have : sizeOf sa < sizeOf (EmblemSpec.mk sas tas aas) := by
          have := Array.sizeOf_lt_of_mem hsa; simp; omega
        id_mapStaticAbility sa)
    have h2 : tas.attach.map (fun ⟨ta, _⟩ => ({} : AstTransform).mapTriggeredAbility ta) = tas :=
      array_attach_map_id (fun ta hta =>
        have : sizeOf ta < sizeOf (EmblemSpec.mk sas tas aas) := by
          have := Array.sizeOf_lt_of_mem hta; simp; omega
        id_mapTriggeredAbility ta)
    have h3 : aas.attach.map (fun ⟨aa, _⟩ => ({} : AstTransform).mapActivatedAbility aa) = aas :=
      array_attach_map_id (fun aa haa =>
        have : sizeOf aa < sizeOf (EmblemSpec.mk sas tas aas) := by
          have := Array.sizeOf_lt_of_mem haa; simp; omega
        id_mapActivatedAbility aa)
    rw [h1, h2, h3]
termination_by sizeOf e

theorem id_mapCreateOp (op : CreateOp) : ({} : AstTransform).mapCreateOp op = op := by
  match op with
  | .tokens who cnt spec mods =>
    unfold mapCreateOp
    rw [ExprTransform.id_mapPlayerExpr who, ExprTransform.id_mapValueExpr cnt,
        id_mapTokenSpec spec, id_mapEnterMods mods]
  | .emblem who emb =>
    unfold mapCreateOp; rw [ExprTransform.id_mapPlayerExpr who, id_mapEmblemSpec emb]
  | .conjure who cnt _ dest mods _ =>
    unfold mapCreateOp
    rw [ExprTransform.id_mapPlayerExpr who, ExprTransform.id_mapValueExpr cnt,
        id_mapDestZoneSpec dest, id_mapEnterMods mods]
termination_by sizeOf op

theorem id_mapDelayedTriggerSpec (d : DelayedTriggerSpec) :
    ({} : AstTransform).mapDelayedTriggerSpec d = d := by
  match d with
  | ⟨pattern, grouping, duration, oneShot, interveningIf?, effect⟩ =>
    unfold mapDelayedTriggerSpec
    dsimp only [id]
    rw [id_mapTriggerPattern pattern, ExprTransform.id_mapDurationExpr duration,
        option_map_id_of ExprTransform.id_mapCondition, id_mapEffect effect]
termination_by sizeOf d

theorem id_mapModalSpec (m : ModalSpec) : ({} : AstTransform).mapModalSpec m = m := by
  match m with
  | ⟨minModes, maxModes, altCountIf?, allowRepeat, chooseAtResolution, unusedThisTurn, unusedEver, modes⟩ =>
    unfold mapModalSpec
    rw [ExprTransform.id_mapValueExpr minModes, ExprTransform.id_mapValueExpr maxModes,
        option_map_id_of (fun (c, lo, hi) => by simp [ExprTransform.id_mapCondition, ExprTransform.id_mapValueExpr]),
        array_attach_map_id]
    intro eff heff
    have : sizeOf eff < sizeOf (ModalSpec.mk minModes maxModes altCountIf? allowRepeat chooseAtResolution unusedThisTurn unusedEver modes) := by
      have := Array.sizeOf_lt_of_mem heff; simp; omega
    exact id_mapEffect eff
termination_by sizeOf m

theorem id_mapInstallEffectOp (op : InstallEffectOp) :
    ({} : AstTransform).mapInstallEffectOp op = op := by
  match op with
  | .applyContinuous dur aff mod =>
    unfold mapInstallEffectOp
    rw [ExprTransform.id_mapDurationExpr dur, ExprTransform.id_mapObjectExpr aff,
        id_mapContinuousModification mod]
  | .applyRule dur r =>
    unfold mapInstallEffectOp
    rw [ExprTransform.id_mapDurationExpr dur, id_mapRuleModification r]
  | .applyReplacement dur spec =>
    unfold mapInstallEffectOp
    rw [ExprTransform.id_mapDurationExpr dur, id_mapStaticReplacementSpec spec]
  | .createDelayedTrigger spec =>
    unfold mapInstallEffectOp; rw [id_mapDelayedTriggerSpec spec]
termination_by sizeOf op

theorem id_mapInstruction (instr : Instruction) :
    ({} : AstTransform).mapInstruction instr = instr := by
  match instr with
  | .moveZone objs dest _ mods =>
    unfold mapInstruction; dsimp only [id]
    rw [ExprTransform.id_mapObjectExpr objs, id_mapDestZoneSpec dest, id_mapMoveMods mods]
  | .create op => unfold mapInstruction; dsimp only [id]; rw [id_mapCreateOp op]
  | .permanent op => unfold mapInstruction; dsimp only [id]; rw [id_mapPermanentOp op]
  | .damage op => unfold mapInstruction; dsimp only [id]; rw [id_mapDamageOp op]
  | .life op => unfold mapInstruction; dsimp only [id]; rw [id_mapLifeOp op]
  | .player op => unfold mapInstruction; dsimp only [id]; rw [id_mapPlayerOp op]
  | .turn op => unfold mapInstruction; dsimp only [id]; rw [id_mapTurnOp op]
  | .stack op => unfold mapInstruction; dsimp only [id]; rw [id_mapStackOp op]
  | .installEffect op => unfold mapInstruction; dsimp only [id]; rw [id_mapInstallEffectOp op]
  | .queueReflexiveTrigger ab => unfold mapInstruction; dsimp only [id]; rw [id_mapTriggeredAbility ab]
  | .noop => unfold mapInstruction; rfl
  | .seq steps =>
    unfold mapInstruction; dsimp only [id]
    rw [array_attach_map_id]
    intro s hs
    have : sizeOf s < sizeOf (Instruction.seq steps) := by
      have := Array.sizeOf_lt_of_mem hs; simp only [Instruction.seq.sizeOf_spec]; omega
    exact id_mapInstruction s
  | .bind _ step cont =>
    unfold mapInstruction; dsimp only [id]; rw [id_mapInstruction step, id_mapInstruction cont]
  | .ifCond cond t e =>
    unfold mapInstruction; dsimp only [id]
    rw [ExprTransform.id_mapCondition cond, id_mapInstruction t, id_mapInstruction e]
  | .optional who cost? y n _ =>
    unfold mapInstruction; dsimp only [id]
    rw [ExprTransform.id_mapPlayerExpr who, option_map_id_of id_mapCostSpec,
        id_mapInstruction y, id_mapInstruction n]
  | .unlessPays payer cost u =>
    unfold mapInstruction; dsimp only [id]
    rw [ExprTransform.id_mapPlayerExpr payer, id_mapCostSpec cost, id_mapInstruction u]
  | .chooseModes spec => unfold mapInstruction; dsimp only [id]; rw [id_mapModalSpec spec]
  | .forEach iter _ body =>
    unfold mapInstruction; dsimp only [id]; rw [id_mapForEachSpec iter, id_mapInstruction body]
  | .repeatWhile cond _ step =>
    unfold mapInstruction; dsimp only [id]; rw [ExprTransform.id_mapCondition cond, id_mapInstruction step]
  | .councilsDilemma _ _ _ onA onB =>
    unfold mapInstruction; dsimp only [id]; rw [id_mapInstruction onA, id_mapInstruction onB]
termination_by sizeOf instr

theorem id_mapEffect (eff : Effect) : ({} : AstTransform).mapEffect eff = eff := by
  match eff with
  | ⟨targets, body⟩ =>
    unfold mapEffect; dsimp only [id]; rw [id_mapTargetSpec targets, id_mapInstruction body]
termination_by sizeOf eff

theorem id_mapActivatedAbility (ab : ActivatedAbility) :
    ({} : AstTransform).mapActivatedAbility ab = ab := by
  match ab with
  | ⟨cost, effect, timing, activeZones, turnLimit?, lifetimeLimit?, condition?, costReductions, tag?, anyPlayerCanActivate⟩ =>
    unfold mapActivatedAbility; dsimp only [id]
    rw [id_mapCostSpec cost, id_mapEffect effect,
        option_map_id_of ExprTransform.id_mapCondition,
        array_map_id_of id_mapActivationCostReduction,
        option_map_id_of id_mapActivationMechanicTag]
termination_by sizeOf ab

theorem id_mapTriggeredAbility (ab : TriggeredAbility) :
    ({} : AstTransform).mapTriggeredAbility ab = ab := by
  match ab with
  | ⟨word, pattern, grouping, interveningIf?, activeZones, limit, effect⟩ =>
    unfold mapTriggeredAbility; dsimp only [id]
    rw [id_mapTriggerPattern pattern, option_map_id_of ExprTransform.id_mapCondition, id_mapEffect effect]
termination_by sizeOf ab

theorem id_mapContinuousModification (cm : ContinuousModification) :
    ({} : AstTransform).mapContinuousModification cm = cm := by
  match cm with
  | .modifyTypes _ | .addAllCreatureTypes | .modifyColors _ | .loseAllAbilities => unfold mapContinuousModification; rfl
  | .grantKeywords ks =>
    unfold mapContinuousModification; dsimp only [id]; rw [array_map_id_of id_mapKeywordAbility]
  | .loseKeywords ks =>
    unfold mapContinuousModification; dsimp only [id]; rw [array_map_id_of id_mapKeywordAbility]
  | .grantActivated abs =>
    unfold mapContinuousModification; dsimp only [id]
    rw [array_attach_map_id]
    intro ab hab
    have : sizeOf ab < sizeOf (ContinuousModification.grantActivated abs) := by
      have := Array.sizeOf_lt_of_mem hab; simp only [ContinuousModification.grantActivated.sizeOf_spec]; omega
    exact id_mapActivatedAbility ab
  | .grantTriggered abs =>
    unfold mapContinuousModification; dsimp only [id]
    rw [array_attach_map_id]
    intro ab hab
    have : sizeOf ab < sizeOf (ContinuousModification.grantTriggered abs) := by
      have := Array.sizeOf_lt_of_mem hab; simp only [ContinuousModification.grantTriggered.sizeOf_spec]; omega
    exact id_mapTriggeredAbility ab
  | .grantStatic sas =>
    unfold mapContinuousModification; dsimp only [id]
    rw [array_attach_map_id]
    intro sa hsa
    have : sizeOf sa < sizeOf (ContinuousModification.grantStatic sas) := by
      have := Array.sizeOf_lt_of_mem hsa; simp only [ContinuousModification.grantStatic.sizeOf_spec]; omega
    exact id_mapStaticAbility sa
  | .copyActivatedFrom src =>
    unfold mapContinuousModification; dsimp only [id]; rw [ExprTransform.id_mapObjectFilter src]
  | .setEnchantRestriction sl =>
    unfold mapContinuousModification; dsimp only [id]; rw [id_mapTargetSlot sl]
  | .setBasePT p? t? =>
    unfold mapContinuousModification; dsimp only [id]
    rw [option_map_id_of ExprTransform.id_mapValueExpr, option_map_id_of ExprTransform.id_mapValueExpr]
  | .modifyPT p t =>
    unfold mapContinuousModification; dsimp only [id]
    rw [ExprTransform.id_mapValueExpr p, ExprTransform.id_mapValueExpr t]
  | .gainControl who =>
    unfold mapContinuousModification; dsimp only [id]; rw [ExprTransform.id_mapPlayerExpr who]
  | .exchangeControl o =>
    unfold mapContinuousModification; dsimp only [id]; rw [ExprTransform.id_mapObjectExpr o]
  | .becomeCopyOf src mods =>
    unfold mapContinuousModification; dsimp only [id]
    rw [ExprTransform.id_mapObjectExpr src, array_attach_map_id]
    intro m hm
    have : sizeOf m < sizeOf (ContinuousModification.becomeCopyOf src mods) := by
      have := Array.sizeOf_lt_of_mem hm; simp only [ContinuousModification.becomeCopyOf.sizeOf_spec]; omega
    exact id_mapCopyModification m
  | .applyRule r =>
    unfold mapContinuousModification; dsimp only [id]; rw [id_mapRuleModification r]
  | .all ms =>
    unfold mapContinuousModification; dsimp only [id]
    rw [array_attach_map_id]
    intro m hm
    have : sizeOf m < sizeOf (ContinuousModification.all ms) := by
      have := Array.sizeOf_lt_of_mem hm; simp only [ContinuousModification.all.sizeOf_spec]; omega
    exact id_mapContinuousModification m
termination_by sizeOf cm

theorem id_mapStaticAbility (sa : StaticAbility) :
    ({} : AstTransform).mapStaticAbility sa = sa := by
  match sa with
  | .characteristicDefining cda => unfold mapStaticAbility; rw [id_mapCdaSpec cda]
  | .continuous cond? sc mod =>
    unfold mapStaticAbility
    rw [option_map_id_of ExprTransform.id_mapCondition, ExprTransform.id_mapObjectFilter sc,
        id_mapContinuousModification mod]
  | .ruleModifying cond? rule =>
    unfold mapStaticAbility
    rw [option_map_id_of ExprTransform.id_mapCondition, id_mapRuleModification rule]
  | .costModifier cond? tgt mod =>
    unfold mapStaticAbility
    rw [option_map_id_of ExprTransform.id_mapCondition, id_mapCostTargetSpec tgt,
        id_mapCostModification mod]
  | .replacement cond? spec =>
    unfold mapStaticAbility
    rw [option_map_id_of ExprTransform.id_mapCondition, id_mapStaticReplacementSpec spec]
  | .enchantRestriction slot => unfold mapStaticAbility; rw [id_mapTargetSlot slot]
termination_by sizeOf sa

end

theorem id_mapSpellAbility (sa : SpellAbility) :
    ({} : AstTransform).mapSpellAbility sa = sa := by
  cases sa
  simp [mapSpellAbility, id_mapEffect, array_map_id_of id_mapAdditionalCostSpec]

end AstTransform

/-! ### `HasTextChange` Identity Laws & Layer-3 Composition / Preservation -/

namespace HasTextChange

theorem applyTextChanges_empty_subtype (s : CardSubtype) :
    applyTextChanges #[] s = s := rfl

theorem applyTextChanges_empty_color (c : Color) :
    applyTextChanges #[] c = c := rfl

theorem applyTextChanges_empty_colorSet (cs : ColorSet) :
    applyTextChanges #[] cs = cs := rfl

theorem applyTextChanges_empty_option {α : Type} [HasTextChange α] (x : Option α) :
    applyTextChanges #[] x = x := rfl

theorem applyTextChanges_empty_array {α : Type} [HasTextChange α] (xs : Array α) :
    applyTextChanges #[] xs = xs := rfl

theorem applyTextChanges_empty_list {α : Type} [HasTextChange α] (xs : List α) :
    applyTextChanges #[] xs = xs := rfl

theorem applyTextChanges_empty_prod {α β : Type} [HasTextChange α] [HasTextChange β] (p : α × β) :
    applyTextChanges #[] p = p := rfl

theorem applyTextChanges_empty_typeSetMod (m : TypeSetMod) :
    applyTextChanges #[] m = m := rfl

theorem applyTextChanges_empty_colorSetMod (m : ColorSetMod) :
    applyTextChanges #[] m = m := rfl

theorem applyTextChanges_empty_subtypeRef (sr : SubtypeRef) :
    applyTextChanges #[] sr = sr := rfl

theorem applyTextChanges_empty_colorRef (cr : ColorRef) :
    applyTextChanges #[] cr = cr := rfl

theorem applyTextChanges_empty_objectPred (op : ObjectPred) :
    applyTextChanges #[] op = op := rfl

theorem applyTextChanges_empty_objectFilter (of : ObjectFilter) :
    applyTextChanges #[] of = of := rfl

theorem applyTextChanges_empty_objectExpr (oe : ObjectExpr) :
    applyTextChanges #[] oe = oe := rfl

theorem applyTextChanges_empty_valueExpr (ve : ValueExpr) :
    applyTextChanges #[] ve = ve := rfl

theorem applyTextChanges_empty_playerFilter (pf : PlayerFilter) :
    applyTextChanges #[] pf = pf := rfl

theorem applyTextChanges_empty_condition (c : Condition) :
    applyTextChanges #[] c = c := rfl

theorem applyTextChanges_empty_durationExpr (d : DurationExpr) :
    applyTextChanges #[] d = d := rfl

theorem applyTextChanges_empty_costItem (ci : CostItem) :
    applyTextChanges #[] ci = ci := rfl

theorem applyTextChanges_empty_costSpec (cs : CostSpec) :
    applyTextChanges #[] cs = cs := rfl

theorem applyTextChanges_empty_additionalCostSpec (ac : AdditionalCostSpec) :
    applyTextChanges #[] ac = ac := rfl

theorem applyTextChanges_empty_alternativeCostSpec (ac : AlternativeCostSpec) :
    applyTextChanges #[] ac = ac := rfl

theorem applyTextChanges_empty_keywordAbility (kw : KeywordAbility) :
    applyTextChanges #[] kw = kw := rfl

theorem applyTextChanges_empty_targetDomain (td : TargetDomain) :
    applyTextChanges #[] td = td := rfl

theorem applyTextChanges_empty_targetSlot (sl : TargetSlot) :
    applyTextChanges #[] sl = sl := rfl

theorem applyTextChanges_empty_targetSpec (ts : TargetSpec) :
    applyTextChanges #[] ts = ts := rfl

theorem applyTextChanges_empty_triggerPattern (tp : TriggerPattern) :
    applyTextChanges #[] tp = tp := rfl

theorem applyTextChanges_empty_ruleModification (rm : RuleModification) :
    applyTextChanges #[] rm = rm := rfl

theorem applyTextChanges_empty_instruction (instr : Instruction) :
    applyTextChanges #[] instr = instr := rfl

theorem applyTextChanges_empty_effect (eff : Effect) :
    applyTextChanges #[] eff = eff := rfl

theorem applyTextChanges_empty_activatedAbility (ab : ActivatedAbility) :
    applyTextChanges #[] ab = ab := rfl

theorem applyTextChanges_empty_triggeredAbility (ab : TriggeredAbility) :
    applyTextChanges #[] ab = ab := rfl

theorem applyTextChanges_empty_continuousModification (cm : ContinuousModification) :
    applyTextChanges #[] cm = cm := rfl

theorem applyTextChanges_empty_staticAbility (sa : StaticAbility) :
    applyTextChanges #[] sa = sa := rfl

theorem applyTextChanges_empty_spellAbility (sa : SpellAbility) :
    applyTextChanges #[] sa = sa := rfl

theorem applyTextChanges_empty_staticManaSpentInterest (i : StaticManaSpentInterest) :
    StaticManaSpentInterest.applyTextChanges #[] i = i := rfl

end HasTextChange

namespace TextChange

private def stepColor (cur : Color) : TextChange → Color
  | .replaceColorWord fromC toC => if cur == fromC then toC else cur
  | .replaceCreatureType _ _ => cur

private def stepSubtype (cur : CardSubtype) : TextChange → CardSubtype
  | .replaceCreatureType fromSub toSub => if cur == fromSub then toSub else cur
  | .replaceColorWord _ _ => cur

private theorem applyColor_eq_foldl (tcs : Array TextChange) (c : Color) :
    applyColor tcs c = tcs.foldl stepColor c := by
  unfold applyColor HasTextChange.applyTextChanges instHasTextChangeColor
  dsimp only
  split
  · rename_i hemp
    have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs; rfl
  · rfl

private theorem applySubtype_eq_foldl (tcs : Array TextChange) (s : CardSubtype) :
    applySubtype tcs s = tcs.foldl stepSubtype s := by
  unfold applySubtype HasTextChange.applyTextChanges instHasTextChangeCardSubtype
  dsimp only
  split
  · rename_i hemp
    have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs; rfl
  · rfl

theorem applyColor_empty (c : Color) : applyColor #[] c = c := rfl

theorem applyColor_append (a b : Array TextChange) (c : Color) :
    applyColor (a ++ b) c = applyColor b (applyColor a c) := by
  simp only [applyColor_eq_foldl, ← Array.foldl_toList, Array.toList_append, List.foldl_append]

theorem applyColor_replaceColorWord_hit (fromC toC : Color) :
    applyColor #[.replaceColorWord fromC toC] fromC = toC := by
  cases fromC <;> rfl

theorem applyColor_replaceColorWord_miss (fromC toC c : Color) (hne : c ≠ fromC) :
    applyColor #[.replaceColorWord fromC toC] c = c := by
  cases fromC <;> cases c <;> first | exact False.elim (hne rfl) | rfl

theorem applyColor_replaceCreatureType (fromSub toSub : CardSubtype) (c : Color) :
    applyColor #[.replaceCreatureType fromSub toSub] c = c := rfl

theorem applySubtype_empty (s : CardSubtype) : applySubtype #[] s = s := rfl

theorem applySubtype_append (a b : Array TextChange) (s : CardSubtype) :
    applySubtype (a ++ b) s = applySubtype b (applySubtype a s) := by
  simp only [applySubtype_eq_foldl, ← Array.foldl_toList, Array.toList_append, List.foldl_append]

private theorem cardSubtype_beq_self (s : CardSubtype) : (s == s) = true := by
  cases s with
  | mk id => show (id == id) = true; exact beq_self_eq_true id

private theorem cardSubtype_beq_false_of_ne {a b : CardSubtype} (h : a ≠ b) : (a == b) = false := by
  cases a with
  | mk id1 =>
    cases b with
    | mk id2 =>
      show (id1 == id2) = false
      exact beq_false_of_ne (fun heq => h (congrArg CardSubtype.mk heq))

theorem applySubtype_replaceCreatureType_hit (fromSub toSub : CardSubtype) :
    applySubtype #[.replaceCreatureType fromSub toSub] fromSub = toSub := by
  simp [applySubtype_eq_foldl, stepSubtype, cardSubtype_beq_self]

theorem applySubtype_replaceCreatureType_miss (fromSub toSub s : CardSubtype) (hne : s ≠ fromSub) :
    applySubtype #[.replaceCreatureType fromSub toSub] s = s := by
  have hbeq : (s == fromSub) = false := cardSubtype_beq_false_of_ne hne
  simp [applySubtype_eq_foldl, stepSubtype, hbeq]

theorem applySubtype_replaceColorWord (fromC toC : Color) (s : CardSubtype) :
    applySubtype #[.replaceColorWord fromC toC] s = s := rfl

end TextChange

namespace ColorSet

private theorem insert_contains (s : ColorSet) (x c : Color) :
    (s.insert x).contains c = (s.contains c || (x == c)) := by
  cases x <;> cases c <;> simp [ColorSet.insert, ColorSet.contains]

private theorem foldl_insert_contains (xs : List Color) (init : ColorSet) (c : Color) :
    (xs.foldl ColorSet.insert init).contains c = (init.contains c || xs.any (· == c)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.any_cons, ih, insert_contains, Bool.or_assoc]

theorem ofList_contains (xs : List Color) (c : Color) :
    (ColorSet.ofList xs).contains c = xs.any (· == c) := by
  unfold ColorSet.ofList
  rw [foldl_insert_contains]
  cases c <;> rfl

theorem toList_mem_iff (s : ColorSet) (c : Color) :
    c ∈ s.toList ↔ s.contains c = true := by
  simp only [ColorSet.toList, List.mem_filter, Color.all_complete, true_and]

private theorem ext_contains {a b : ColorSet} (h : ∀ c, a.contains c = b.contains c) : a = b := by
  cases a; cases b
  have hw := h .white
  have hu := h .blue
  have hb := h .black
  have hr := h .red
  have hg := h .green
  simp only [ColorSet.contains] at hw hu hb hr hg
  subst hw; subst hu; subst hb; subst hr; subst hg; rfl

theorem applyTextChanges_contains (tcs : Array TextChange) (cs : ColorSet) (c : Color) :
    (HasTextChange.applyTextChanges tcs cs).contains c = true ↔
      ∃ c0, cs.contains c0 = true ∧ TextChange.applyColor tcs c0 = c := by
  change (if tcs.isEmpty || cs.isColorless then cs
    else ColorSet.ofList (cs.toList.map (TextChange.applyColor tcs))).contains c = true ↔ _
  split
  · rename_i hcond
    rcases Bool.or_eq_true _ _ |>.mp hcond with hemp | hcl
    · have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
      subst htcs
      constructor
      · intro hc; exact ⟨c, hc, rfl⟩
      · rintro ⟨c0, hc0, rfl⟩; exact hc0
    · have hzero : cs.count = 0 := (ColorSet.isColorless_iff_count_zero cs).mp hcl
      have hnone : ∀ x, cs.contains x = false := by
        cases cs with
        | mk w u b r g =>
          cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
            simp [ColorSet.count] at hzero <;> intro x <;> cases x <;> rfl
      simp [hnone]
  · rw [ofList_contains, List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hxc⟩
      rcases List.mem_map.mp hx with ⟨c0, hc0, rfl⟩
      exact ⟨c0, (toList_mem_iff cs c0).mp hc0, beq_iff_eq.mp hxc⟩
    · rintro ⟨c0, hc0, rfl⟩
      exact ⟨TextChange.applyColor tcs c0,
        List.mem_map.mpr ⟨c0, (toList_mem_iff cs c0).mpr hc0, rfl⟩, beq_self_eq_true _⟩

theorem applyTextChanges_append (a b : Array TextChange) (cs : ColorSet) :
    HasTextChange.applyTextChanges (a ++ b) cs =
      HasTextChange.applyTextChanges b (HasTextChange.applyTextChanges a cs) := by
  apply ext_contains
  intro c
  apply Bool.eq_iff_iff.mpr
  rw [applyTextChanges_contains, applyTextChanges_contains]
  constructor
  · rintro ⟨c0, hc0, heq⟩
    refine ⟨TextChange.applyColor a c0, (applyTextChanges_contains a cs _).mpr ⟨c0, hc0, rfl⟩, ?_⟩
    rw [← TextChange.applyColor_append, heq]
  · rintro ⟨c1, hc1, rfl⟩
    rcases (applyTextChanges_contains a cs c1).mp hc1 with ⟨c0, hc0, rfl⟩
    exact ⟨c0, hc0, TextChange.applyColor_append a b c0⟩

end ColorSet

namespace TypeSetMod

theorem apply_empty_add (ts : Array CardType) (subs : Array CardSubtype) (sups : Array Supertype) :
    ({ mode := .add } : TypeSetMod).apply ts subs sups = (ts, subs, sups) := by
  simp [TypeSetMod.apply]
  exact ⟨rfl, rfl⟩

theorem applyTextChanges_append (a b : Array TextChange) (m : TypeSetMod) :
    HasTextChange.applyTextChanges (a ++ b) m =
      HasTextChange.applyTextChanges b (HasTextChange.applyTextChanges a m) := by
  have harr : ∀ (xs : Array CardSubtype),
      HasTextChange.applyTextChanges (a ++ b) xs =
        HasTextChange.applyTextChanges b (HasTextChange.applyTextChanges a xs) := by
    intro xs
    have hmap : ∀ (tcs : Array TextChange) (ys : Array CardSubtype),
        HasTextChange.applyTextChanges tcs ys = ys.map (TextChange.applySubtype tcs) := by
      intro tcs ys
      change (if tcs.isEmpty || ys.isEmpty then ys else ys.map (TextChange.applySubtype tcs)) = _
      split
      · rename_i hcond
        rcases Bool.or_eq_true _ _ |>.mp hcond with hemp | hys
        · have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
          subst htcs
          exact (array_map_id_of (fun _ => rfl)).symm
        · have hys' : ys = #[] := Array.isEmpty_iff.mp hys
          subst hys'; simp
      · rfl
    rw [hmap, hmap, hmap]
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hi : i < xs.size := by simpa using hi1
      simp only [Array.getElem_map]
      exact TextChange.applySubtype_append a b xs[i]
  have hm : ∀ (tcs : Array TextChange) (x : TypeSetMod),
      HasTextChange.applyTextChanges tcs x =
        { x with
          subtypes := HasTextChange.applyTextChanges tcs x.subtypes
          removeSubtypes := HasTextChange.applyTextChanges tcs x.removeSubtypes } := by
    intro tcs x
    change (if tcs.isEmpty then x else _) = _
    split
    · rename_i hemp
      have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
      subst htcs; cases x; rfl
    · rfl
  rw [hm, hm, hm, harr, harr]

end TypeSetMod

namespace ColorSetMod

theorem apply_set (colors removeColors cur : ColorSet) :
    ({ mode := .set, colors, removeColors } : ColorSetMod).apply cur =
      ColorSet.diff colors removeColors := rfl

theorem apply_empty_add (cur : ColorSet) :
    ({ mode := .add } : ColorSetMod).apply cur = cur := by
  cases cur with
  | mk w u b r g =>
    simp [ColorSetMod.apply, ColorSet.union, ColorSet.diff, ColorSet.empty]

theorem apply_contains (m : ColorSetMod) (cur : ColorSet) (c : Color) :
    (m.apply cur).contains c =
      ((match m.mode with
        | .set => m.colors.contains c
        | .add | .addDedup => cur.contains c || m.colors.contains c
        | .setAndKeepNoncreatureSubtypes => cur.contains c) && !m.removeColors.contains c) := by
  unfold ColorSetMod.apply
  rw [ColorSet.diff_contains]
  cases m.mode <;> simp [ColorSet.union_contains]

theorem applyTextChanges_append (a b : Array TextChange) (m : ColorSetMod) :
    HasTextChange.applyTextChanges (a ++ b) m =
      HasTextChange.applyTextChanges b (HasTextChange.applyTextChanges a m) := by
  have hm : ∀ (tcs : Array TextChange) (x : ColorSetMod),
      HasTextChange.applyTextChanges tcs x =
        { x with
          colors := HasTextChange.applyTextChanges tcs x.colors
          removeColors := HasTextChange.applyTextChanges tcs x.removeColors } := by
    intro tcs x
    change (if tcs.isEmpty then x else _) = _
    split
    · rename_i hemp
      have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
      subst htcs; cases x; rfl
    · rfl
  rw [hm, hm, hm, ColorSet.applyTextChanges_append, ColorSet.applyTextChanges_append]

end ColorSetMod

/-! ### `Targeting` Post-Conditions -/

namespace CountRange

theorem ofBounds_min_le_maxCount? (minN maxN m : Nat)
    (hm : (CountRange.ofBounds minN maxN).maxCount? = some m) :
    (CountRange.ofBounds minN maxN).minCount ≤ m := by
  by_cases h0 : minN = 0
  · simp [ofBounds, h0, minCount, maxCount?] at hm ⊢
  · by_cases heq : minN = max minN maxN
    · have hbeq : (minN == max minN maxN) = true := beq_iff_eq.mpr heq
      simp only [ofBounds, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, hbeq,
        minCount, maxCount?, Option.some.injEq] at hm ⊢
      omega
    · have hbeq : (minN == max minN maxN) = false := beq_false_of_ne heq
      simp only [ofBounds, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, hbeq,
        minCount, maxCount?, Option.some.injEq] at hm ⊢
      omega

theorem ofBounds_min_le_max (minN maxN : Nat) (fallback : Nat := 100) :
    (CountRange.ofBounds minN maxN).minCount ≤ (CountRange.ofBounds minN maxN).maxCount fallback := by
  unfold maxCount
  unfold ofBounds
  dsimp only
  split
  · simp [minCount, maxCount?]
  · split
    · simp [minCount, maxCount?]
    · simp [minCount, maxCount?]; omega

end CountRange

namespace TargetSpec

theorem resolveChosenXBounds_slots_size (ts : TargetSpec) (x : Nat) :
    (ts.resolveChosenXBounds x).slots.size = ts.slots.size := by
  simp [resolveChosenXBounds]

theorem resolveEventAmountBounds_slots_size (ts : TargetSpec) (amt : Nat) :
    (ts.resolveEventAmountBounds amt).slots.size = ts.slots.size := by
  simp [resolveEventAmountBounds]

private def slotsWidthSumFrom (slots : Array TargetSlot) (i : Nat) : Nat :=
  if h : i < slots.size then
    slots[i].width + slotsWidthSumFrom slots (i + 1)
  else 0
termination_by slots.size - i

private theorem slotsWidthSumFrom_lt (slots : Array TargetSlot) {i : Nat} (h : i < slots.size) :
    slotsWidthSumFrom slots i = slots[i].width + slotsWidthSumFrom slots (i + 1) := by
  rw [slotsWidthSumFrom.eq_def]
  simp [h]

private theorem slotsWidthSumFrom_ge (slots : Array TargetSlot) {i : Nat} (h : ¬ i < slots.size) :
    slotsWidthSumFrom slots i = 0 := by
  rw [slotsWidthSumFrom.eq_def]
  simp [h]

private theorem foldl_width_eq_add_sumFrom (slots : Array TargetSlot) (i acc : Nat) :
    (slots.toList.drop i).foldl (fun a s => a + s.width) acc = acc + slotsWidthSumFrom slots i := by
  by_cases h : i < slots.size
  · rw [slotsWidthSumFrom_lt slots h]
    have hdrop : slots.toList.drop i = slots[i] :: slots.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons (by simpa using h)
    rw [hdrop, List.foldl_cons, foldl_width_eq_add_sumFrom slots (i + 1)]
    omega
  · rw [slotsWidthSumFrom_ge slots h]
    have hge : slots.toList.length ≤ i := by simpa using Nat.le_of_not_lt h
    rw [List.drop_of_length_le hge]
    simp
termination_by slots.size - i

private theorem totalPositions_eq_sumFrom_zero (ts : TargetSpec) :
    ts.totalPositions = slotsWidthSumFrom ts.slots 0 := by
  unfold totalPositions
  rw [← Array.foldl_toList]
  have h := foldl_width_eq_add_sumFrom ts.slots 0 0
  simpa using h

private theorem posRangeOfSlot_go_bounds (ts : TargetSpec) (slotIdx i cursor : Nat) :
    (posRangeOfSlot.go ts slotIdx i cursor).1 ≤ (posRangeOfSlot.go ts slotIdx i cursor).2 ∧
    (posRangeOfSlot.go ts slotIdx i cursor).2 ≤ cursor + slotsWidthSumFrom ts.slots i := by
  rw [posRangeOfSlot.go.eq_def]
  split
  · rename_i h
    rw [slotsWidthSumFrom_lt ts.slots h]
    split
    · dsimp only; omega
    · have ih := posRangeOfSlot_go_bounds ts slotIdx (i + 1) (cursor + ts.slots[i].width)
      dsimp only
      omega
  · rename_i h
    rw [slotsWidthSumFrom_ge ts.slots h]
    simp
termination_by ts.slots.size - i

theorem posRangeOfSlot_bounds (ts : TargetSpec) (slotIdx : Nat) :
    let (lo, hi) := ts.posRangeOfSlot slotIdx
    lo ≤ hi ∧ hi ≤ ts.totalPositions := by
  rw [totalPositions_eq_sumFrom_zero]
  have h := posRangeOfSlot_go_bounds ts slotIdx 0 0
  simpa [posRangeOfSlot] using h

private theorem pushRange_lt (hi p : Nat) (acc : Array Nat) (ub : Nat)
    (hhi : hi ≤ ub) (hacc : ∀ x ∈ acc, x < ub) :
    ∀ x ∈ collectCrossSlotPositions.pushRange hi p acc, x < ub := by
  unfold collectCrossSlotPositions.pushRange
  split
  · rename_i hp
    apply pushRange_lt hi (p + 1) _ ub hhi
    intro x hx
    split at hx
    · exact hacc x hx
    · rcases Array.mem_push.mp hx with hmem | rfl
      · exact hacc x hmem
      · omega
  · exact hacc
termination_by hi - p

theorem collectCrossSlotPositions_lt_totalPositions (ts : TargetSpec) (slotIndices : Array Nat) :
    ∀ pos ∈ ts.collectCrossSlotPositions slotIndices, pos < ts.totalPositions := by
  unfold collectCrossSlotPositions
  rw [← Array.foldl_toList]
  have hfold : ∀ (xs : List Nat) (acc : Array Nat),
      (∀ x ∈ acc, x < ts.totalPositions) →
      ∀ x ∈ xs.foldl (fun grp si =>
        let (lo, hi) := ts.posRangeOfSlot si
        collectCrossSlotPositions.pushRange hi lo grp) acc, x < ts.totalPositions := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons si rest ih =>
      intro acc hacc
      apply ih
      have hb := posRangeOfSlot_bounds ts si
      exact pushRange_lt (ts.posRangeOfSlot si).2 (ts.posRangeOfSlot si).1 acc ts.totalPositions hb.2 hacc
  exact hfold slotIndices.toList #[] (by simp)

private theorem intraSlotDistinctGroups_go_lt (ts : TargetSpec) (i cursor : Nat)
    (groups : Array (Array Nat))
    (hgroups : ∀ grp ∈ groups, ∀ pos ∈ grp, pos < cursor + slotsWidthSumFrom ts.slots i) :
    ∀ grp ∈ intraSlotDistinctGroups.go ts i cursor groups,
      ∀ pos ∈ grp, pos < cursor + slotsWidthSumFrom ts.slots i := by
  unfold intraSlotDistinctGroups.go
  split
  · rename_i h
    have hsum := slotsWidthSumFrom_lt ts.slots h
    have hnext := intraSlotDistinctGroups_go_lt ts (i + 1) (cursor + ts.slots[i].width)
      (if ts.slots[i].width > 1 then groups.push ((List.range ts.slots[i].width).toArray.map (· + cursor)) else groups)
    have hgroups' : ∀ grp ∈ (if ts.slots[i].width > 1 then groups.push ((List.range ts.slots[i].width).toArray.map (· + cursor)) else groups),
        ∀ pos ∈ grp, pos < cursor + ts.slots[i].width + slotsWidthSumFrom ts.slots (i + 1) := by
      intro grp hgrp pos hpos
      split at hgrp
      · rcases Array.mem_push.mp hgrp with hmem | rfl
        · have := hgroups grp hmem pos hpos; omega
        · simp only [Array.mem_map, List.mem_toArray, List.mem_range] at hpos
          rcases hpos with ⟨k, hk, rfl⟩
          omega
      · have := hgroups grp hgrp pos hpos; omega
    have hres := hnext hgroups'
    intro grp hgrp pos hpos
    have := hres grp hgrp pos hpos
    omega
  · exact hgroups
termination_by ts.slots.size - i

theorem distinctPosGroups_lt_totalPositions (ts : TargetSpec) :
    ∀ grp ∈ ts.distinctPosGroups, ∀ pos ∈ grp, pos < ts.totalPositions := by
  unfold distinctPosGroups
  rw [← Array.foldl_toList]
  have hinit : ∀ grp ∈ ts.intraSlotDistinctGroups, ∀ pos ∈ grp, pos < ts.totalPositions := by
    rw [totalPositions_eq_sumFrom_zero]
    have h := intraSlotDistinctGroups_go_lt ts 0 0 #[] (by simp)
    simpa [intraSlotDistinctGroups] using h
  have hfold : ∀ (cs : List CrossSlotConstraint) (acc : Array (Array Nat)),
      (∀ grp ∈ acc, ∀ pos ∈ grp, pos < ts.totalPositions) →
      ∀ grp ∈ cs.foldl (fun groups c =>
        if c.relation == .distinct then
          let grp := ts.collectCrossSlotPositions c.slots
          if grp.size > 1 then groups.push grp else groups
        else groups) acc, ∀ pos ∈ grp, pos < ts.totalPositions := by
    intro cs
    induction cs with
    | nil => intro acc hacc; exact hacc
    | cons c rest ih =>
      intro acc hacc
      apply ih
      intro grp hgrp pos hpos
      dsimp only at hgrp
      split at hgrp
      · split at hgrp
        · rcases Array.mem_push.mp hgrp with hmem | rfl
          · exact hacc grp hmem pos hpos
          · exact collectCrossSlotPositions_lt_totalPositions ts c.slots pos hpos
        · exact hacc grp hgrp pos hpos
      · exact hacc grp hgrp pos hpos
  exact hfold ts.crossSlotConstraints.toList ts.intraSlotDistinctGroups hinit

private theorem slotAtPos?_go_some (ts : TargetSpec) (pos i cursor idx : Nat) (s : TargetSlot) (off : Nat)
    (hcur : cursor ≤ pos)
    (hres : slotAtPos?.go ts pos i cursor = some (idx, s, off)) :
    idx < ts.slots.size ∧ pos < cursor + slotsWidthSumFrom ts.slots i ∧ off < s.width := by
  unfold slotAtPos?.go at hres
  split at hres
  · rename_i h
    have hsum := slotsWidthSumFrom_lt ts.slots h
    dsimp only at hres
    split at hres
    · rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl, rfl⟩
      exact ⟨h, by omega, by omega⟩
    · rename_i hnotlt
      have ih := slotAtPos?_go_some ts pos (i + 1) (cursor + ts.slots[i].width) idx s off (by omega) hres
      exact ⟨ih.1, by omega, ih.2.2⟩
  · cases hres
termination_by ts.slots.size - i

theorem slotAtPos?_some_lt (ts : TargetSpec) (pos idx : Nat) (s : TargetSlot) (off : Nat)
    (hres : ts.slotAtPos? pos = some (idx, s, off)) :
    idx < ts.slots.size ∧ pos < ts.totalPositions ∧ off < s.width := by
  rw [totalPositions_eq_sumFrom_zero]
  have h := slotAtPos?_go_some ts pos 0 0 idx s off (Nat.zero_le pos) hres
  simpa using h

end TargetSpec

/-! ### `KeywordAbility.expand` CR 702.61b / 702.37e Separation -/

namespace KeywordAbility

/-- CR 702.37e / 702.61b: Morph's turn-face-up ability expands into a `SpecialActionSpec`,
leaving `activatedAbilities` empty so Split second never forbids turning a permanent face up. -/
theorem expand_morph_specialAction_separation (cost : CostSpec) :
    (KeywordAbility.expand (.morph cost)).specialActions = #[.turnFaceUp cost] ∧
    (KeywordAbility.expand (.morph cost)).activatedAbilities = #[] :=
  ⟨rfl, rfl⟩

/-- CR 702.62a / 116.2f: Suspend from hand expands into a `SpecialActionSpec`,
leaving `activatedAbilities` empty. -/
theorem expand_suspend_specialAction_separation (counters : Nat) (cost : CostSpec) :
    (KeywordAbility.expand (.suspend counters cost)).specialActions = #[.suspendFromHand counters cost] ∧
    (KeywordAbility.expand (.suspend counters cost)).activatedAbilities = #[] :=
  ⟨rfl, rfl⟩

end KeywordAbility

/-! ### `CardDef` Equality & Printed-Characteristic Preservation -/

private theorem array_beq_refl {α : Type} [BEq α] (hrefl : ∀ x : α, (x == x) = true)
    (xs : Array α) : (xs == xs) = true := by
  show Array.isEqv xs xs (· == ·) = true
  rw [Array.isEqv_eq_decide]
  simp [hrefl]

private theorem option_beq_refl {α : Type} [BEq α] (hrefl : ∀ x : α, (x == x) = true)
    (o : Option α) : (o == o) = true := by
  cases o with
  | none => rfl
  | some x => exact hrefl x

private theorem manaCost_beq_refl (mc : ManaCost) : (mc == mc) = true := by
  cases mc with
  | mk syms =>
    show (syms == syms) = true
    exact array_beq_refl (fun s => beq_self_eq_true s) syms

private theorem colorSet_beq_refl (cs : ColorSet) : (cs == cs) = true := by
  cases cs with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;> rfl

private theorem supertype_beq_refl (s : Supertype) : (s == s) = true := by
  cases s <;> rfl

private theorem cardType_beq_refl (t : CardType) : (t == t) = true := by
  cases t <;> rfl

private theorem cardSubtype_beq_refl (s : CardSubtype) : (s == s) = true := by
  cases s with
  | mk id => show (id == id) = true; exact beq_self_eq_true id

private theorem printedStat_beq_refl (p : PrintedStat) : (p == p) = true := by
  cases p with
  | fixed n => show (n == n) = true; exact beq_self_eq_true n
  | star k => show (k == k) = true; exact beq_self_eq_true k

private theorem deckLimit_beq_refl (d : DeckLimit) : (d == d) = true := by
  cases d with
  | unlimited => rfl
  | maxCopies n => exact beq_self_eq_true n

/-- Structural reflexivity of `beqCardDef` (and hence `(c == c) = true`) under
component `BEq` reflexivity for the nested ability/sub-face AST types. -/
theorem beqCardDef_refl (c : CardDef)
    (hkw : ∀ k : KeywordAbility, (k == k) = true)
    (hsa : ∀ s : SpellAbility, (s == s) = true)
    (haa : ∀ a : ActivatedAbility, (a == a) = true)
    (hta : ∀ t : TriggeredAbility, (t == t) = true)
    (hst : ∀ s : StaticAbility, (s == s) = true)
    (hsf : ∀ sf : SubFace, (sf == sf) = true) :
    beqCardDef c c = true := by
  unfold beqCardDef
  have h01 : (c.name == c.name) = true := beq_self_eq_true _
  have h02 : (c.manaCost == c.manaCost) = true := manaCost_beq_refl _
  have h03 : (c.colorIndicator == c.colorIndicator) = true := option_beq_refl colorSet_beq_refl _
  have h04 : (c.supertypes == c.supertypes) = true := array_beq_refl supertype_beq_refl _
  have h05 : (c.types == c.types) = true := array_beq_refl cardType_beq_refl _
  have h06 : (c.subtypes == c.subtypes) = true := array_beq_refl cardSubtype_beq_refl _
  have h07 : (c.isToken == c.isToken) = true := beq_self_eq_true _
  have h08 : (c.power == c.power) = true := option_beq_refl printedStat_beq_refl _
  have h09 : (c.toughness == c.toughness) = true := option_beq_refl printedStat_beq_refl _
  have h10 : (c.loyalty == c.loyalty) = true := beq_self_eq_true _
  have h11 : (c.defense == c.defense) = true := beq_self_eq_true _
  have h12 : (c.handModifier == c.handModifier) = true := beq_self_eq_true _
  have h13 : (c.lifeModifier == c.lifeModifier) = true := beq_self_eq_true _
  have h14 : (c.keywords == c.keywords) = true := array_beq_refl hkw _
  have h15 : (c.spellAbility == c.spellAbility) = true := option_beq_refl hsa _
  have h16 : (c.activatedAbilities == c.activatedAbilities) = true := array_beq_refl haa _
  have h17 : (c.triggeredAbilities == c.triggeredAbilities) = true := array_beq_refl hta _
  have h18 : (c.staticAbilities == c.staticAbilities) = true := array_beq_refl hst _
  have h19 : (c.subFaces == c.subFaces) = true := array_beq_refl hsf _
  have h20 : (c.deckLimitOverride == c.deckLimitOverride) = true := option_beq_refl deckLimit_beq_refl _
  simp only [h01, h02, h03, h04, h05, h06, h07, h08, h09, h10,
             h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, Bool.true_and]
  match hf : c.otherFace with
  | none => rfl
  | some back =>
    have hlt : sizeOf back < sizeOf c := by
      cases c; simp_all; omega
    exact beqCardDef_refl back hkw hsa haa hta hst hsf
termination_by sizeOf c

/-- `(c == c) = true` under component `ReflBEq` instances (including any `LawfulBEq`). -/
theorem CardDef.beq_refl (c : CardDef)
    [ReflBEq KeywordAbility] [ReflBEq SpellAbility] [ReflBEq ActivatedAbility]
    [ReflBEq TriggeredAbility] [ReflBEq StaticAbility] [ReflBEq SubFace] :
    (c == c) = true :=
  beqCardDef_refl c beq_self_eq_true beq_self_eq_true beq_self_eq_true
    beq_self_eq_true beq_self_eq_true beq_self_eq_true

namespace CardDef

/-- `CardDef.withKeyword` preserves all 20 printed characteristics other than `keywords`. -/
theorem withKeyword_preserves_printed (c : CardDef) (k : KeywordAbility) :
    (c.withKeyword k).name = c.name ∧
    (c.withKeyword k).manaCost = c.manaCost ∧
    (c.withKeyword k).colorIndicator = c.colorIndicator ∧
    (c.withKeyword k).supertypes = c.supertypes ∧
    (c.withKeyword k).types = c.types ∧
    (c.withKeyword k).subtypes = c.subtypes ∧
    (c.withKeyword k).isToken = c.isToken ∧
    (c.withKeyword k).power = c.power ∧
    (c.withKeyword k).toughness = c.toughness ∧
    (c.withKeyword k).loyalty = c.loyalty ∧
    (c.withKeyword k).defense = c.defense ∧
    (c.withKeyword k).handModifier = c.handModifier ∧
    (c.withKeyword k).lifeModifier = c.lifeModifier ∧
    (c.withKeyword k).spellAbility = c.spellAbility ∧
    (c.withKeyword k).activatedAbilities = c.activatedAbilities ∧
    (c.withKeyword k).triggeredAbilities = c.triggeredAbilities ∧
    (c.withKeyword k).staticAbilities = c.staticAbilities ∧
    (c.withKeyword k).otherFace = c.otherFace ∧
    (c.withKeyword k).subFaces = c.subFaces ∧
    (c.withKeyword k).deckLimitOverride = c.deckLimitOverride :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CardDef

end Mtg.Engine
