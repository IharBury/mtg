import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.MoveZone
import Mtg.Engine.Proofs.StateIndex
import Mtg.Engine.Proofs.RulesHauntLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.55 Haunt Trigger-Matching, Spell Resolution, Exile-Zone Watching & `hauntingId` Proofs (`Mtg.Engine.Proofs.RulesHaunt`)

Re-exports `Mtg.Engine.Proofs.RulesHauntLayer6` (CR 702.55a–c AST / `MechanicKeyword.haunt`
& `SimpleKeyword.mechanic .haunt` metadata & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing both `hauntPermanentTrigger` and `hauntSpellTrigger` /
`TriggerPattern.thisSpellResolvedToGraveyard` & `TriggerPattern.hauntedCreatureDies` flags /
Layer-3 text-change invariance, CR 113.2c cumulative keyword multiplicity &
`expandedKeywordTriggers` bijections for both triggers, CR 122.1b absence of haunt keyword
counters, CR 113.6 / 702.55a / 702.178b battlefield+stack `keywordFunctionsInZone`, and
Layer-6 / LKI / face-down / snapshot consistency) and proves the full CR 702.55a–c runtime
semantics (`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`,
`Game/Interpreter/MoveZoneHelpers.lean`, `Game/State/Changes.lean`,
`Game/State/ZoneReducers.lean`):

- **CR 702.55a / CR 400.3 / CR 603.2c / CR 603.6c / CR 603.10a / CR 700.4 / CR 702.26b / CR 713.8
  (Permanent Haunt dies trigger pattern matching & `BatchEventMask`)**:
  - `hauntPermanentTrigger.pattern.flattenDisjuncts` yields the single unconditional look-back
    atomic pattern `TriggerPattern.thisDies`, tested by `BatchEventMask.hasZoneLeave`.
  - Exact `matchAtomicPattern` / `matchZoneAndResourcePattern` foldl characterization across any
    arbitrary event batch (`hauntPermanentHitAt`): fires once per non-phased-out, non-secondary-meld
    battlefield → graveyard `.moved` event for `src.id` across any `ZoneVerb`, any graveyard owner
    (CR 400.3), and any permanent (creature, noncreature permanent, or token); returns `#[]` on
    phased-out leaves (CR 702.26b), secondary meld splits (CR 713.8), non-graveyard destinations,
    non-battlefield origins, other permanents, `.created`, `.ceasedToExist`, and non-zone events.
- **CR 702.55a / CR 112.1a / CR 113.6 / CR 603.3a / CR 608.2b,n / CR 701.5a / CR 704.5e /
  CR 707.10a (Instant/sorcery spell Haunt trigger pattern matching & `BatchEventMask`)**:
  - `hauntSpellTrigger.pattern.flattenDisjuncts` yields the single unconditional look-back atomic
    pattern `TriggerPattern.thisSpellResolvedToGraveyard`, tested by `BatchEventMask.hasZoneMove`.
  - Exact `zoneEndpointMatches` characterization for `ZoneEndpointSpec.stack` (`z = .stack`) and
    exact `evalTriggerPred` characterization of the spell-haunt predicate
    `(src.id == target.id) && board.isInstantOrSorcery target`.
  - Exact `matchAtomicPattern` / `matchZoneAndResourcePattern` foldl characterization across any
    arbitrary event batch (`hauntSpellHitAt`): fires once per `.moved before after .stack
    (.graveyard gOwner) .resolve ... false` event whenever `src.id = bObj.id` AND
    `pre.isInstantOrSorcery bObj = true` (including resolving spell copies per CR 112.1a / 608.2n /
    707.10, which fire once on the `.resolve` move while the subsequent CR 704.5e `ceasedToExist`
    produces no second hit, leaving the Haunt trigger to resolve doing nothing without haunting),
    recording look-back `cause` and `causeController` from `pre`; returns `#[]` on countered spells
    (`evVerb = .counter`), fizzled spells (`evVerb = .put`, CR 608.2b), exile/hand/library/battlefield
    destinations (Flashback / Paradigm / Cipher / Rebound / *Rest in Peace* / Adventure / Buyback /
    Omen), non-stack origins (discard / mill), non-instant/non-sorcery spells
    (`isInstantOrSorcery = false`), other spells, `.created`, bare `.ceasedToExist`, and non-zone
    events.
- **CR 702.55b–c / CR 603.10a / CR 702.26b / CR 713.8 / CR 800.4a (Exile-zone
  `hauntedCreatureDies` trigger pattern matching)**:
  - `TriggerPattern.hauntedCreatureDies.flattenDisjuncts` yields the single unconditional
    look-back atomic pattern `.hauntedCreatureDies`, tested by `BatchEventMask.hasZoneLeave`.
  - Exact `matchZoneAndResourcePattern` foldl characterization across any arbitrary event batch
    (`hauntedCreatureDiesHitAt`): fires when `src.zone = .exile`, `src.status.hauntingId = some hid`,
    and a non-phased-out, non-secondary-meld battlefield → graveyard `.moved` event has
    `before.id = some hid` — **regardless of whether `before` is still a creature (CR 702.55b)**;
    returns `#[]` across any batch when `src.zone ≠ .exile` or `src.status.hauntingId = none`
    (CR 702.55b), and returns `#[]` on phased-out leaves (CR 702.26b), secondary meld splits
    (CR 713.8), non-battlefield origins, non-graveyard destinations (exile / bounce / library),
    other objects, `.created`, `.ceasedToExist` (CR 800.4a player departure), and non-zone events.
- **CR 702.55a–c / CR 113.6 / CR 400.7 / CR 603.2d / CR 603.4 / CR 614.6 / CR 704.5d–e / CR 800.4d
  (Zone scope, unconditional firing, exile non-doubling, departed-player suppression,
  `finishExileMove` positive/negative `hauntingId` assignment, `ObjectChange.hauntingId` reducer &
  CR 400.7 zone-change reset)**:
  - Exact `activeZones` biconditionals for `hauntPermanentTrigger` (`.battlefield`) and
    `hauntSpellTrigger` (`.stack`), unconditional `triggerConditionHolds = true`, CR 603.2d
    `extraTriggerCopies = 0` for exile-zone haunting cards, CR 800.4d `enqueueWaitingTriggers`
    departed-controller filtering, `finishExileMove` exact positive `hauntingId` assignment for
    nontoken non-copy exiled cards haunting a live battlefield target plus no-op guards for
    replacement redirects (`movedAll = #[]`), tokens/copies (CR 702.55b / 704.5d–e), and missing
    battlefield targets, `materializeMovedObject` resetting `status.hauntingId = none` across
    every zone transition (CR 400.7), and `GameObject.applyChange (.hauntingId v)`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdHt : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdHt : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqZoneHt : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a with
    | library p1 =>
      cases b with
      | library p2 => exact congrArg Zone.library (beq_iff_eq.mp h)
      | _ => exact Bool.noConfusion h
    | hand p1 =>
      cases b with
      | hand p2 => exact congrArg Zone.hand (beq_iff_eq.mp h)
      | _ => exact Bool.noConfusion h
    | battlefield =>
      cases b with
      | battlefield => rfl
      | _ => exact Bool.noConfusion h
    | graveyard p1 =>
      cases b with
      | graveyard p2 => exact congrArg Zone.graveyard (beq_iff_eq.mp h)
      | _ => exact Bool.noConfusion h
    | stack =>
      cases b with
      | stack => rfl
      | _ => exact Bool.noConfusion h
    | exile =>
      cases b with
      | exile => rfl
      | _ => exact Bool.noConfusion h
    | command =>
      cases b with
      | command => rfl
      | _ => exact Bool.noConfusion h
    | ante =>
      cases b with
      | ante => rfl
      | _ => exact Bool.noConfusion h
    | outside p1 =>
      cases b with
      | outside p2 => exact congrArg Zone.outside (beq_iff_eq.mp h)
      | _ => exact Bool.noConfusion h
  rfl {a} := by
    cases a with
    | library p | hand p | graveyard p | outside p =>
      change (p == p) = true
      exact beq_self_eq_true p
    | _ => rfl

private theorem forIn_list_foldl_id_ht {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

namespace Game

/-! ### 5. Disjunct Flattening, `BatchEventMask`, `zoneEndpointMatches` & `evalTriggerPred` -/

/-- CR 702.55a: `hauntPermanentTrigger.pattern.flattenDisjuncts` yields the single unconditional
look-back dies pattern. -/
theorem hauntPermanentTrigger_flattenDisjuncts :
    KeywordAbility.hauntPermanentTrigger.pattern.flattenDisjuncts =
      #[(TriggerPattern.thisDies, #[])] := rfl

/-- CR 702.55a: `hauntSpellTrigger.pattern.flattenDisjuncts` yields the single unconditional
look-back stack-to-graveyard resolution pattern. -/
theorem hauntSpellTrigger_flattenDisjuncts :
    KeywordAbility.hauntSpellTrigger.pattern.flattenDisjuncts =
      #[(TriggerPattern.thisSpellResolvedToGraveyard, #[])] := rfl

/-- CR 702.55b–c: `TriggerPattern.hauntedCreatureDies.flattenDisjuncts` yields the single
unconditional look-back exile-zone pattern. -/
theorem hauntedCreatureDies_flattenDisjuncts :
    TriggerPattern.hauntedCreatureDies.flattenDisjuncts =
      #[(.hauntedCreatureDies, #[])] := rfl

/-- CR 702.55a: `patternCouldMatchMask` tests `m.hasZoneLeave` for `hauntPermanentTrigger`. -/
theorem patternCouldMatchMask_hauntPermanent (m : BatchEventMask) :
    patternCouldMatchMask m KeywordAbility.hauntPermanentTrigger.pattern = m.hasZoneLeave := by
  have hbf : ZoneEndpointSpec.battlefield.isBattlefieldOnly = true := by
    simp [ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
    rfl
  have hgy : ZoneEndpointSpec.graveyard.isBattlefieldOnly = false := by
    simp [ZoneEndpointSpec.graveyard, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
    rfl
  unfold patternCouldMatchMask
  dsimp only [KeywordAbility.hauntPermanentTrigger, TriggerPattern.thisDies,
    TriggerPattern.permanentDies]
  rw [hbf, hgy]
  rfl

/-- CR 702.55a: `patternCouldMatchMask` tests `m.hasZoneMove` for `hauntSpellTrigger`. -/
theorem patternCouldMatchMask_hauntSpell (m : BatchEventMask) :
    patternCouldMatchMask m KeywordAbility.hauntSpellTrigger.pattern = m.hasZoneMove := by
  have hst : ZoneEndpointSpec.stack.isBattlefieldOnly = false := by
    simp [ZoneEndpointSpec.stack, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
    rfl
  have hgy : ZoneEndpointSpec.graveyard.isBattlefieldOnly = false := by
    simp [ZoneEndpointSpec.graveyard, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
    rfl
  unfold patternCouldMatchMask
  dsimp only [KeywordAbility.hauntSpellTrigger, TriggerPattern.thisSpellResolvedToGraveyard]
  rw [hst, hgy]
  rfl

/-- CR 702.55b–c: `patternCouldMatchMask` tests `m.hasZoneLeave` for `hauntedCreatureDies`. -/
theorem patternCouldMatchMask_hauntedCreatureDies (m : BatchEventMask) :
    patternCouldMatchMask m .hauntedCreatureDies = m.hasZoneLeave := rfl

/-- Exact characterization of `zoneEndpointMatches` for `ZoneEndpointSpec.battlefield`. -/
theorem zoneEndpointMatches_battlefield_iff_ht (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl .battlefield z matchCtx? = true ↔ z = .battlefield := by
  unfold zoneEndpointMatches ZoneEndpointSpec.battlefield ZoneEndpointSpec.ofZone Array.contains
  cases z <;> simp <;> decide

/-- Exact characterization of `zoneEndpointMatches` for `ZoneEndpointSpec.stack`. -/
theorem zoneEndpointMatches_stack_iff_ht (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl .stack z matchCtx? = true ↔ z = .stack := by
  unfold zoneEndpointMatches ZoneEndpointSpec.stack ZoneEndpointSpec.ofZone Array.contains
  cases z <;> simp <;> decide

/-- CR 400.3 / CR 702.55a: `zoneEndpointMatches` for `ZoneEndpointSpec.graveyard` matches any
player's graveyard `.graveyard gOwner`. -/
theorem zoneEndpointMatches_graveyard_iff_ht (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl .graveyard z matchCtx? = true ↔
      ∃ gOwner, z = .graveyard gOwner := by
  unfold zoneEndpointMatches ZoneEndpointSpec.graveyard ZoneEndpointSpec.ofZone Array.contains
  cases z with
  | graveyard gOwner =>
    constructor
    · intro _; exact ⟨gOwner, rfl⟩
    · intro _; simp; decide
  | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
    constructor
    · intro h; simp at h; exact absurd h (by decide)
    · rintro ⟨_, h⟩; cases h

private theorem array_singleton_contains_objId_ht (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

/-- CR 702.55a: `evalTriggerPred` evaluates `.sameAs .this` to `src.id == target.id` for both
`matchCtx? = none` and `some mc`. -/
theorem evalTriggerPred_sameAs_this_ht (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    board.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_ht src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_ht src.id target.id

/-- CR 702.55a: `evalTriggerPred` evaluates the instant/sorcery spell haunt subject predicate
`.all #[.sameAs .this, .any #[.hasType .instant, .hasType .sorcery]]` to
`(src.id == target.id) && board.isInstantOrSorcery target` for both `matchCtx? = none` and
`some mc`. -/
theorem evalTriggerPred_hauntSpellSubj_ht (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    board.evalTriggerPred src srcCtrl target
        (.all #[.sameAs .this, .any #[.hasType .instant, .hasType .sorcery]])
        triggerSubject? matchCtx? =
      ((src.id == target.id) && board.isInstantOrSorcery target) := by
  have hcore : ∀ (ops : EvalExpr.CharacteristicOps) (env : EvalEnv),
      EvalExpr.evalObjectPredFuel ops board env (.live target) (.sameAs .this) {} 4095 =
        (src.id == target.id) →
      env.lookBackState? = none →
      EvalExpr.evalObjectPredWith ops board env (.live target)
          (.all #[.sameAs .this, .any #[.hasType .instant, .hasType .sorcery]]) =
        ((src.id == target.id) && board.isInstantOrSorcery target) := by
    intro ops env h1 hlb
    have hst : EvalExpr.boardState board env = board := by
      unfold EvalExpr.boardState; simp [hlb]
    unfold EvalExpr.evalObjectPredWith EvalExpr.defaultEvalFuel
    rw [EvalExpr.evalObjectPredFuel.eq_def]
    dsimp only
    rw [← Array.all_toList]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    have h2 : EvalExpr.evalObjectPredFuel ops board env (.live target)
        (.any #[.hasType .instant, .hasType .sorcery]) {} 4095 =
        board.isInstantOrSorcery target := by
      rw [EvalExpr.evalObjectPredFuel.eq_def]
      dsimp only
      rw [← Array.any_toList]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      have ht : ∀ (t : CardType),
          EvalExpr.evalObjectPredFuel ops board env (.live target) (.hasType t) {} 4094 =
            board.hasType target t := by
        intro t
        rw [EvalExpr.evalObjectPredFuel.eq_def]
        dsimp only [EvalExpr.evalObjectPredLeaf, EvalExpr.viewTypes]
        rw [hst]
        rfl
      rw [ht .instant, ht .sorcery]
      rfl
    rw [h1, h2]
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore
    exact hcore _ _ (array_singleton_contains_objId_ht src.id target.id) rfl
  | some mc =>
    unfold evalTriggerPred
    exact hcore _ _ (array_singleton_contains_objId_ht src.id target.id) rfl

/-- CR 603.2c / CR 702.55a: `applyBatchGrouping .perOccurrence` leaves trigger hits unchanged. -/
theorem applyBatchGrouping_perOccurrence_ht (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-! ### 6. CR 702.55a — Permanent Haunt Trigger Pattern Matching (`hauntPermanentTrigger`) -/

/-- Exact per-event matching specification for `hauntPermanentTrigger` at index `eIdx`. -/
def hauntPermanentHitAt (pre : GameSnapshot) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
    Option TriggerMatchPayload :=
  match e.change with
  | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _ false)) =>
    if !before.phasedOut then
      let subjObj := findTriggerEventObj pre before
      if src.id == subjObj.id then
        let subjCtrl :=
          (before.controller.orElse (fun _ => pre.controllerOf subjObj)).getD before.owner
        some {
          eventIdx := eIdx
          cause := some subjObj
          causeIds := #[]
          causeController := some subjCtrl
          lastKnownPower := some (pre.snapshotPower subjObj)
          groupPlayer? := some subjCtrl
          groupSourceId? := some subjObj.id }
      else none
    else none
  | _ => none

/-- CR 702.55a: `matchAtomicPattern` on `hauntPermanentTrigger` equals `matchZoneAndResourcePattern`
with `.perOccurrence` grouping. -/
theorem matchAtomicPattern_hauntPermanent_eq (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl
        KeywordAbility.hauntPermanentTrigger KeywordAbility.hauntPermanentTrigger.pattern
        controlLostList matchCtx? =
      matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        KeywordAbility.hauntPermanentTrigger.pattern .unlimited matchCtx? := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.hauntPermanentTrigger, TriggerPattern.thisDies,
    TriggerPattern.permanentDies]
  exact applyBatchGrouping_perOccurrence_ht _

/-- CR 702.55a: Exact foldl characterization of `matchZoneAndResourcePattern` for
`hauntPermanentTrigger` across any arbitrary `batch : Array GameEvent`. -/
theorem matchZoneAndResourcePattern_hauntPermanent_eq_foldl (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        KeywordAbility.hauntPermanentTrigger.pattern .unlimited matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]?.bind (hauntPermanentHitAt pre src i) with
        | some h => hits.push h
        | none => hits) #[] := by
  unfold matchZoneAndResourcePattern
  dsimp only [KeywordAbility.hauntPermanentTrigger, TriggerPattern.thisDies,
    TriggerPattern.permanentDies, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_ht (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]?.bind (hauntPermanentHitAt pre src i) with
      | some h => hits.push h
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      rw [Option.bind_some]
      have hlb : (TriggerPattern.zoneChange (.sameAs .this) .battlefield .graveyard).usesLookBack = true :=
        KeywordAbility.hauntPermanentTrigger_flags.2.2.1
      have hhit :
          matchZoneChangeOne pre post board src srcCtrl .perOccurrence
            (.zoneChange (.sameAs .this) .battlefield .graveyard)
            (.sameAs .this) .battlefield .graveyard none none none none matchCtx? eIdx e =
            hauntPermanentHitAt pre src eIdx e := by
        unfold matchZoneChangeOne hauntPermanentHitAt
        cases hch : e.change with
        | engine _ => rfl
        | rules r =>
          cases r with
          | zone z =>
            cases z with
            | created obj ctrl =>
              have hzo : zoneEndpointMatches board src srcCtrl .battlefield (.outside ctrl) matchCtx? = false :=
                Bool.eq_false_iff.mpr fun h => by
                  have h' := (zoneEndpointMatches_battlefield_iff_ht board src srcCtrl (.outside ctrl) matchCtx?).mp h
                  cases h'
              simp [hzo]
            | moved before after evFrom evTo evVerb evActor ew lp meldSec =>
              rw [hlb]
              cases evFrom with
              | battlefield =>
                cases evTo with
                | graveyard gOwner =>
                  have hzBf : zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? = true :=
                    (zoneEndpointMatches_battlefield_iff_ht board src srcCtrl .battlefield matchCtx?).mpr rfl
                  have hzGy : zoneEndpointMatches board src srcCtrl .graveyard (.graveyard gOwner) matchCtx? = true :=
                    (zoneEndpointMatches_graveyard_iff_ht board src srcCtrl (.graveyard gOwner) matchCtx?).mpr ⟨gOwner, rfl⟩
                  cases meldSec with
                  | true => simp
                  | false =>
                    cases hph : before.phasedOut with
                    | true => simp [hph]
                    | false =>
                      have hpred := evalTriggerPred_sameAs_this_ht board src srcCtrl
                        (findTriggerEventObj pre before) none matchCtx?
                      have hneAny : (ZoneEndpointSpec.battlefield != ZoneEndpointSpec.any) = true := rfl
                      have hgrp1 : (BatchGrouping.perOccurrence == BatchGrouping.oncePerBatch) = false := rfl
                      have hgrp2 : (BatchGrouping.perOccurrence == BatchGrouping.perPlayerInBatch) = false := rfl
                      simp [hzBf, hzGy, hpred, hneAny, hph, hgrp1, hgrp2]
                | _ =>
                  simp
                  intro _ _ _ hgy
                  rcases (zoneEndpointMatches_graveyard_iff_ht board src srcCtrl _ matchCtx?).mp hgy with ⟨_, h⟩
                  cases h
              | _ =>
                simp
                intro _ _ _ hbf _
                have h' := (zoneEndpointMatches_battlefield_iff_ht board src srcCtrl _ matchCtx?).mp hbf
                cases h'
            | ceasedToExist snap =>
              have hnotGy : zoneEndpointMatches board src srcCtrl .graveyard (.outside snap.owner) matchCtx? = false :=
                Bool.eq_false_iff.mpr fun h => by
                  rcases (zoneEndpointMatches_graveyard_iff_ht board src srcCtrl (.outside snap.owner) matchCtx?).mp h with ⟨_, hc⟩
                  cases hc
              simp [hnotGy]
          | _ => rfl
      dsimp only
      have hyield : ∀ (a b : Option TriggerMatchPayload), a = b →
          (if let some h := a then ForInStep.yield (hits.push h) else ForInStep.yield hits) =
            ForInStep.yield (match b with | some h => hits.push h | none => hits) := by
        intro a b hab; subst hab; cases a <;> rfl
      exact hyield _ _ hhit

/-- CR 702.55a / CR 400.3 / CR 603.10a / CR 700.4: Permanent Haunt matches any non-phased-out,
non-secondary-meld battlefield → graveyard `.moved` event for `src.id`, for any `ZoneVerb`, any
graveyard owner `gOwner`, and any permanent type (creature, noncreature permanent, or token). -/
theorem matchZoneAndResourcePattern_hauntPermanent_singleton_bf_to_gy
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (turn : Nat) (before after : EventObject) (gOwner : PlayerId)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (cause : EventCause)
    (matchCtx? : Option TriggerMatchCtx)
    (hph : before.phasedOut = false)
    (hid : src.id = (findTriggerEventObj pre before).id) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp false)) cause
    let bObj := findTriggerEventObj pre before
    let bCtrl := (before.controller.orElse (fun _ => pre.controllerOf bObj)).getD before.owner
    matchZoneAndResourcePattern pre post #[ev] board src srcCtrl .perOccurrence
        KeywordAbility.hauntPermanentTrigger.pattern .unlimited matchCtx? =
      #[{
        eventIdx := 0, cause := some bObj, causeIds := #[],
        causeController := some bCtrl,
        lastKnownPower := some (pre.snapshotPower bObj),
        groupPlayer? := some bCtrl, groupSourceId? := some bObj.id }] := by
  intro ev bObj bCtrl
  rw [matchZoneAndResourcePattern_hauntPermanent_eq_foldl]
  have hhit : hauntPermanentHitAt pre src 0 ev =
      some {
        eventIdx := 0, cause := some bObj, causeIds := #[],
        causeController := some bCtrl,
        lastKnownPower := some (pre.snapshotPower bObj),
        groupPlayer? := some bCtrl, groupSourceId? := some bObj.id } := by
    unfold hauntPermanentHitAt
    simp only [ev, GameEvent.change, hph, hid, beq_self_eq_true, Bool.not_false, ↓reduceIte]
    rfl
  change (List.range' 0 1 1).foldl (fun hits i =>
    match (#[ev])[i]?.bind (hauntPermanentHitAt pre src i) with
    | some h => hits.push h
    | none => hits) #[] = _
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]
  have hget : (#[ev])[0]? = some ev := rfl
  rw [hget, Option.bind_some, hhit]
  rfl

/-- CR 702.55a / CR 702.26b / CR 713.8: Permanent Haunt produces `#[]` on any excluded `.moved`
event (phased-out, secondary meld split, non-battlefield origin, non-graveyard destination, or
different object id). -/
theorem matchZoneAndResourcePattern_hauntPermanent_moved_empty_of_excluded
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (turn : Nat) (before after : EventObject) (evFrom evTo : Zone)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (matchCtx? : Option TriggerMatchCtx)
    (hexcl : before.phasedOut = true ∨ meldSec = true ∨ evFrom ≠ .battlefield ∨
      (∀ gOwner, evTo ≠ .graveyard gOwner) ∨ src.id ≠ (findTriggerEventObj pre before).id) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom evTo evVerb evActor ew lp meldSec)) cause
    matchZoneAndResourcePattern pre post #[ev] board src srcCtrl .perOccurrence
        KeywordAbility.hauntPermanentTrigger.pattern .unlimited matchCtx? = #[] := by
  intro ev
  rw [matchZoneAndResourcePattern_hauntPermanent_eq_foldl]
  have hhit : hauntPermanentHitAt pre src 0 ev = none := by
    unfold hauntPermanentHitAt
    dsimp only [ev, GameEvent.change]
    cases evFrom with
    | battlefield =>
      cases evTo with
      | graveyard gOwner =>
        cases meldSec with
        | true => rfl
        | false =>
          rcases hexcl with hph | hmeld | hfrom | hto | hid
          · simp [hph]
          · exact Bool.noConfusion hmeld
          · exact absurd rfl hfrom
          · exact absurd rfl (hto gOwner)
          · have hne : (src.id == (findTriggerEventObj pre before).id) = false :=
              Bool.eq_false_iff.mpr fun h => hid (beq_iff_eq.mp h)
            simp [hne]
      | _ => rfl
    | _ => rfl
  change (List.range' 0 1 1).foldl (fun hits i =>
    match (#[ev])[i]?.bind (hauntPermanentHitAt pre src i) with
    | some h => hits.push h
    | none => hits) #[] = #[]
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]
  have hget : (#[ev])[0]? = some ev := rfl
  rw [hget, Option.bind_some, hhit]

/-! ### 7. CR 702.55a — Instant/Sorcery Spell Haunt Trigger Pattern Matching (`hauntSpellTrigger`) -/

/-- Exact per-event matching specification for `hauntSpellTrigger` at index `eIdx`. -/
def hauntSpellHitAt (pre : GameSnapshot) (board : Game) (src : GameObject)
    (eIdx : Nat) (e : GameEvent) : Option TriggerMatchPayload :=
  match e.change with
  | .rules (.zone (.moved before _ .stack (.graveyard _) .resolve _ _ _ false)) =>
    let subjObj := findTriggerEventObj pre before
    if (src.id == subjObj.id) && board.isInstantOrSorcery subjObj then
      let subjCtrl :=
        (before.controller.orElse (fun _ => pre.controllerOf subjObj)).getD before.owner
      some {
        eventIdx := eIdx
        cause := some subjObj
        causeIds := #[]
        causeController := some subjCtrl
        lastKnownPower := none
        groupPlayer? := some subjCtrl
        groupSourceId? := some subjObj.id }
    else none
  | _ => none

/-- CR 702.55a: `matchAtomicPattern` on `hauntSpellTrigger` equals `matchZoneAndResourcePattern`
with `.perOccurrence` grouping. -/
theorem matchAtomicPattern_hauntSpell_eq (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl
        KeywordAbility.hauntSpellTrigger KeywordAbility.hauntSpellTrigger.pattern
        controlLostList matchCtx? =
      matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        KeywordAbility.hauntSpellTrigger.pattern .unlimited matchCtx? := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.hauntSpellTrigger, TriggerPattern.thisSpellResolvedToGraveyard]
  exact applyBatchGrouping_perOccurrence_ht _

/-- CR 702.55a: Exact foldl characterization of `matchZoneAndResourcePattern` for
`hauntSpellTrigger` across any arbitrary `batch : Array GameEvent`. -/
theorem matchZoneAndResourcePattern_hauntSpell_eq_foldl (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        KeywordAbility.hauntSpellTrigger.pattern .unlimited matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]?.bind (hauntSpellHitAt pre board src i) with
        | some h => hits.push h
        | none => hits) #[] := by
  unfold matchZoneAndResourcePattern
  dsimp only [KeywordAbility.hauntSpellTrigger, TriggerPattern.thisSpellResolvedToGraveyard, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_ht (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]?.bind (hauntSpellHitAt pre board src i) with
      | some h => hits.push h
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      rw [Option.bind_some]
      have hlb : TriggerPattern.thisSpellResolvedToGraveyard.usesLookBack = true :=
        TriggerPattern.thisSpellResolvedToGraveyard_flags.1
      have hhit :
          matchZoneChangeOne pre post board src srcCtrl .perOccurrence
            TriggerPattern.thisSpellResolvedToGraveyard
            (.all #[.sameAs .this, .any #[.hasType .instant, .hasType .sorcery]])
            .stack .graveyard (some .resolve) none none none matchCtx? eIdx e =
            hauntSpellHitAt pre board src eIdx e := by
        unfold matchZoneChangeOne hauntSpellHitAt
        cases hch : e.change with
        | engine _ => rfl
        | rules r =>
          cases r with
          | zone z =>
            cases z with
            | created obj ctrl =>
              have hzo : zoneEndpointMatches board src srcCtrl .stack (.outside ctrl) matchCtx? = false :=
                Bool.eq_false_iff.mpr fun h => by
                  have h' := (zoneEndpointMatches_stack_iff_ht board src srcCtrl (.outside ctrl) matchCtx?).mp h
                  cases h'
              simp [hzo]
            | moved before after evFrom evTo evVerb evActor ew lp meldSec =>
              rw [hlb]
              by_cases hst : evFrom = .stack
              · subst hst
                by_cases hgy : ∃ gOwner, evTo = .graveyard gOwner
                · rcases hgy with ⟨gOwner, rfl⟩
                  by_cases hres : evVerb = .resolve
                  · subst hres
                    cases meldSec with
                    | true => simp
                    | false =>
                      have hzSt : zoneEndpointMatches board src srcCtrl .stack .stack matchCtx? = true :=
                        (zoneEndpointMatches_stack_iff_ht board src srcCtrl .stack matchCtx?).mpr rfl
                      have hzGy : zoneEndpointMatches board src srcCtrl .graveyard (.graveyard gOwner) matchCtx? = true :=
                        (zoneEndpointMatches_graveyard_iff_ht board src srcCtrl (.graveyard gOwner) matchCtx?).mpr ⟨gOwner, rfl⟩
                      have hpred := evalTriggerPred_hauntSpellSubj_ht board src srcCtrl
                        (findTriggerEventObj pre before) none matchCtx?
                      have hneAny : (ZoneEndpointSpec.stack != ZoneEndpointSpec.any) = true := rfl
                      have hvEq : (ZoneVerb.resolve == ZoneVerb.resolve) = true := rfl
                      have hgrp1 : (BatchGrouping.perOccurrence == BatchGrouping.oncePerBatch) = false := rfl
                      have hgrp2 : (BatchGrouping.perOccurrence == BatchGrouping.perPlayerInBatch) = false := rfl
                      simp [hzSt, hzGy, hpred, hneAny, hvEq, hgrp1, hgrp2]
                  · cases evVerb <;> first
                      | exact absurd rfl hres
                      | (simp; intro _ _ _ hv; exact Bool.noConfusion hv)
                · have hzGy : zoneEndpointMatches board src srcCtrl .graveyard evTo matchCtx? = false :=
                    Bool.eq_false_iff.mpr fun h =>
                      hgy ((zoneEndpointMatches_graveyard_iff_ht board src srcCtrl evTo matchCtx?).mp h)
                  cases evTo with
                  | graveyard gOwner => exact absurd ⟨gOwner, rfl⟩ hgy
                  | _ => simp [hzGy]
              · have hzSt : zoneEndpointMatches board src srcCtrl .stack evFrom matchCtx? = false :=
                  Bool.eq_false_iff.mpr fun h =>
                    hst ((zoneEndpointMatches_stack_iff_ht board src srcCtrl evFrom matchCtx?).mp h)
                cases evFrom with
                | stack => exact absurd rfl hst
                | _ => simp [hzSt]
            | ceasedToExist snap =>
              rfl
          | _ => rfl
      dsimp only
      have hyield : ∀ (a b : Option TriggerMatchPayload), a = b →
          (if let some h := a then ForInStep.yield (hits.push h) else ForInStep.yield hits) =
            ForInStep.yield (match b with | some h => hits.push h | none => hits) := by
        intro a b hab; subst hab; cases a <;> rfl
      exact hyield _ _ hhit

/-- CR 702.55a / CR 113.6 / CR 603.3a / CR 608.2n: Instant/sorcery spell Haunt matches
`.moved before after .stack (.graveyard gOwner) .resolve ... false` whenever `src.id = bObj.id`
and `pre.isInstantOrSorcery bObj = true`, recording look-back `cause` and `causeController` from
`pre`. -/
theorem matchZoneAndResourcePattern_hauntSpell_singleton_resolved
    (pre : GameSnapshot) (post : Game) (src : GameObject) (srcCtrl : PlayerId)
    (turn : Nat) (before after : EventObject) (gOwner : PlayerId)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (cause : EventCause)
    (matchCtx? : Option TriggerMatchCtx)
    (hid : src.id = (findTriggerEventObj pre before).id)
    (hios : pre.isInstantOrSorcery (findTriggerEventObj pre before) = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .stack (.graveyard gOwner) .resolve evActor ew lp false)) cause
    let bObj := findTriggerEventObj pre before
    let bCtrl := (before.controller.orElse (fun _ => pre.controllerOf bObj)).getD before.owner
    matchZoneAndResourcePattern pre post #[ev] pre src srcCtrl .perOccurrence
        KeywordAbility.hauntSpellTrigger.pattern .unlimited matchCtx? =
      #[{
        eventIdx := 0, cause := some bObj, causeIds := #[],
        causeController := some bCtrl,
        lastKnownPower := none,
        groupPlayer? := some bCtrl, groupSourceId? := some bObj.id }] := by
  intro ev bObj bCtrl
  rw [matchZoneAndResourcePattern_hauntSpell_eq_foldl]
  have hhit : hauntSpellHitAt pre pre src 0 ev =
      some {
        eventIdx := 0, cause := some bObj, causeIds := #[],
        causeController := some bCtrl,
        lastKnownPower := none,
        groupPlayer? := some bCtrl, groupSourceId? := some bObj.id } := by
    unfold hauntSpellHitAt
    simp only [ev, GameEvent.change, hid, hios, beq_self_eq_true, Bool.true_and, ↓reduceIte]
    rfl
  change (List.range' 0 1 1).foldl (fun hits i =>
    match (#[ev])[i]?.bind (hauntSpellHitAt pre pre src i) with
    | some h => hits.push h
    | none => hits) #[] = _
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]
  have hget : (#[ev])[0]? = some ev := rfl
  rw [hget, Option.bind_some, hhit]
  rfl

/-- CR 702.55a / CR 608.2b / CR 701.5a / CR 702.27a / CR 702.34a: Instant/sorcery spell Haunt
produces `#[]` whenever the spell did not move from `.stack`, did not enter a graveyard
(Flashback / Buyback / *Rest in Peace* / Adventure / Omen / self-exile), had `evVerb ≠ .resolve`
(countered `.counter` or fizzled `.put`), had `meldSec = true`, had a different `ObjectId`, or
was not an instant/sorcery (`isInstantOrSorcery = false`). -/
theorem matchZoneAndResourcePattern_hauntSpell_moved_empty_of_excluded
    (pre : GameSnapshot) (post : Game) (src : GameObject) (srcCtrl : PlayerId)
    (turn : Nat) (before after : EventObject) (evFrom evTo : Zone)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (matchCtx? : Option TriggerMatchCtx)
    (hexcl : evFrom ≠ .stack ∨ (∀ gOwner, evTo ≠ .graveyard gOwner) ∨ evVerb ≠ .resolve ∨
      meldSec = true ∨ src.id ≠ (findTriggerEventObj pre before).id ∨
      pre.isInstantOrSorcery (findTriggerEventObj pre before) = false) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom evTo evVerb evActor ew lp meldSec)) cause
    matchZoneAndResourcePattern pre post #[ev] pre src srcCtrl .perOccurrence
        KeywordAbility.hauntSpellTrigger.pattern .unlimited matchCtx? = #[] := by
  intro ev
  rw [matchZoneAndResourcePattern_hauntSpell_eq_foldl]
  have hhit : hauntSpellHitAt pre pre src 0 ev = none := by
    unfold hauntSpellHitAt
    dsimp only [ev, GameEvent.change]
    cases evFrom with
    | stack =>
      cases evTo with
      | graveyard gOwner =>
        cases evVerb with
        | resolve =>
          cases meldSec with
          | true => rfl
          | false =>
            rcases hexcl with hfrom | hto | hverb | hmeld | hid | hnotIos
            · exact absurd rfl hfrom
            · exact absurd rfl (hto gOwner)
            · exact absurd rfl hverb
            · exact Bool.noConfusion hmeld
            · have hne : (src.id == (findTriggerEventObj pre before).id) = false :=
                Bool.eq_false_iff.mpr fun h => hid (beq_iff_eq.mp h)
              simp [hne]
            · simp [hnotIos]
        | _ => rfl
      | _ => rfl
    | _ => rfl
  change (List.range' 0 1 1).foldl (fun hits i =>
    match (#[ev])[i]?.bind (hauntSpellHitAt pre pre src i) with
    | some h => hits.push h
    | none => hits) #[] = #[]
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]
  have hget : (#[ev])[0]? = some ev := rfl
  rw [hget, Option.bind_some, hhit]

/-- CR 702.55a: A bare `ZoneEvent.ceasedToExist` event does not itself match `hauntSpellTrigger`
(for a resolving instant/sorcery spell copy, `hauntSpellTrigger` fires on the preceding CR 608.2n
`.stack → .graveyard` `.resolve` move, not on the subsequent CR 704.5e SBA cessation). -/
theorem matchZoneAndResourcePattern_hauntSpell_ceasedToExist_empty
    (pre : GameSnapshot) (post : Game) (src : GameObject) (srcCtrl : PlayerId)
    (turn : Nat) (snap : EventObject) (cause : EventCause) (matchCtx? : Option TriggerMatchCtx) :
    matchZoneAndResourcePattern pre post #[GameEvent.ceasedToExist turn snap cause] pre src srcCtrl
        .perOccurrence KeywordAbility.hauntSpellTrigger.pattern .unlimited matchCtx? = #[] := by
  rw [matchZoneAndResourcePattern_hauntSpell_eq_foldl]
  rfl

/-- CR 702.55a / CR 112.1a / CR 608.2n / CR 704.5e / CR 707.10a: When a resolving instant/sorcery
spell copy (`before.isCopy = true`) moves from `.stack` to `.graveyard gOwner` with
`verb = .resolve` and then ceases to exist via CR 704.5e (`ceasedToExist`), `hauntSpellTrigger`
triggers **once** on the `.resolve` move (and not again on `ceasedToExist`), after which the
trigger resolves without haunting because the copy has already ceased to exist (see
`finishExileMove_haunt_empty_noop` and `finishExileMove_haunt_token_or_copy_no_haunt`). -/
theorem matchZoneAndResourcePattern_hauntSpell_copy_resolve_then_ceased
    (pre : GameSnapshot) (post : Game) (src : GameObject) (srcCtrl : PlayerId)
    (turn : Nat) (before after ceaseSnap : EventObject) (gOwner : PlayerId)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition)
    (resCause ceaseCause : EventCause) (matchCtx? : Option TriggerMatchCtx)
    (_hcopy : before.isCopy = true)
    (hid : src.id = (findTriggerEventObj pre before).id)
    (hios : pre.isInstantOrSorcery (findTriggerEventObj pre before) = true) :
    let moveEv := GameEvent.rules turn
      (.zone (.moved before after .stack (.graveyard gOwner) .resolve evActor ew lp false)) resCause
    let ceaseEv := GameEvent.ceasedToExist turn ceaseSnap ceaseCause
    let bObj := findTriggerEventObj pre before
    let bCtrl := (before.controller.orElse (fun _ => pre.controllerOf bObj)).getD before.owner
    matchZoneAndResourcePattern pre post #[moveEv, ceaseEv] pre src srcCtrl .perOccurrence
        KeywordAbility.hauntSpellTrigger.pattern .unlimited matchCtx? =
      #[{
        eventIdx := 0, cause := some bObj, causeIds := #[],
        causeController := some bCtrl,
        lastKnownPower := none,
        groupPlayer? := some bCtrl, groupSourceId? := some bObj.id }] := by
  intro moveEv ceaseEv bObj bCtrl
  rw [matchZoneAndResourcePattern_hauntSpell_eq_foldl]
  have hhit0 : hauntSpellHitAt pre pre src 0 moveEv =
      some {
        eventIdx := 0, cause := some bObj, causeIds := #[],
        causeController := some bCtrl,
        lastKnownPower := none,
        groupPlayer? := some bCtrl, groupSourceId? := some bObj.id } := by
    unfold hauntSpellHitAt
    simp only [moveEv, GameEvent.change, hid, hios, beq_self_eq_true, Bool.true_and, ↓reduceIte]
    rfl
  have hhit1 : hauntSpellHitAt pre pre src 1 ceaseEv = none := rfl
  change (List.range' 0 2 1).foldl (fun hits i =>
    match (#[moveEv, ceaseEv])[i]?.bind (hauntSpellHitAt pre pre src i) with
    | some h => hits.push h
    | none => hits) #[] = _
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]
  have hget0 : (#[moveEv, ceaseEv])[0]? = some moveEv := rfl
  have hget1 : (#[moveEv, ceaseEv])[1]? = some ceaseEv := rfl
  rw [hget0, hget1, Option.bind_some, Option.bind_some, hhit0, hhit1]
  rfl

/-! ### 8. CR 702.55b–c — Exile-Zone `hauntedCreatureDies` Trigger Matching -/

/-- Exact per-event matching specification for `TriggerPattern.hauntedCreatureDies` at index `eIdx`. -/
def hauntedCreatureDiesHitAt (pre : GameSnapshot) (src : GameObject)
    (eIdx : Nat) (e : GameEvent) : Option TriggerMatchPayload :=
  if src.zone != .exile then none
  else
    match src.status.hauntingId, e with
    | some hid, .rules _ (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _ meldSec)) _ _ =>
      if !before.phasedOut && !meldSec && before.id == some hid then
        let beforeObj := findTriggerEventObj pre before
        some {
          eventIdx := eIdx
          cause := some beforeObj
          causeController := (before.controller.orElse (fun _ => pre.controllerOf beforeObj))
          lastKnownPower := some (pre.snapshotPower beforeObj)
          groupSourceId? := some beforeObj.id }
      else none
    | _, _ => none

/-- CR 702.55b–c: Exact foldl characterization of `matchZoneAndResourcePattern` for
`TriggerPattern.hauntedCreatureDies` across any arbitrary `batch : Array GameEvent`. -/
theorem matchZoneAndResourcePattern_hauntedCreatureDies_eq_foldl (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (limit : TriggerLimit) (matchCtx? : Option TriggerMatchCtx) :
    matchZoneAndResourcePattern pre post batch board src srcCtrl grouping
        .hauntedCreatureDies limit matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]?.bind (hauntedCreatureDiesHitAt pre src i) with
        | some h => hits.push h
        | none => hits) #[] := by
  unfold matchZoneAndResourcePattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_ht (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]?.bind (hauntedCreatureDiesHitAt pre src i) with
      | some h => hits.push h
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      rw [Option.bind_some]
      dsimp only
      have hyield : ∀ (a : Option TriggerMatchPayload),
          (if let some h := a then ForInStep.yield (hits.push h) else ForInStep.yield hits) =
            ForInStep.yield (match a with | some h => hits.push h | none => hits) := by
        intro a; cases a <;> rfl
      exact hyield (hauntedCreatureDiesHitAt pre src eIdx e)

/-- CR 702.55b–c / CR 603.10a: When `src` is in `.exile` with `src.status.hauntingId = some hid`,
and a non-phased-out, non-secondary-meld battlefield → graveyard `.moved` event has
`before.id = some hid`, `matchZoneAndResourcePattern` for `.hauntedCreatureDies` produces an
exact 1-element payload — **regardless of whether `before` is still a creature (CR 702.55b)**! -/
theorem matchZoneAndResourcePattern_hauntedCreatureDies_singleton
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (limit : TriggerLimit) (hid : ObjectId)
    (turn : Nat) (before after : EventObject) (gOwner : PlayerId)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (cause : EventCause)
    (matchCtx? : Option TriggerMatchCtx)
    (hexile : src.zone = .exile)
    (hhaunt : src.status.hauntingId = some hid)
    (hph : before.phasedOut = false)
    (hidEq : before.id = some hid) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp false)) cause
    let bObj := findTriggerEventObj pre before
    matchZoneAndResourcePattern pre post #[ev] board src srcCtrl grouping
        .hauntedCreatureDies limit matchCtx? =
      #[{
        eventIdx := 0, cause := some bObj,
        causeController := (before.controller.orElse (fun _ => pre.controllerOf bObj)),
        lastKnownPower := some (pre.snapshotPower bObj),
        groupSourceId? := some bObj.id }] := by
  intro ev bObj
  rw [matchZoneAndResourcePattern_hauntedCreatureDies_eq_foldl]
  have hhit : hauntedCreatureDiesHitAt pre src 0 ev =
      some {
        eventIdx := 0, cause := some bObj,
        causeController := (before.controller.orElse (fun _ => pre.controllerOf bObj)),
        lastKnownPower := some (pre.snapshotPower bObj),
        groupSourceId? := some bObj.id } := by
    unfold hauntedCreatureDiesHitAt
    simp only [ev, hexile, hhaunt, hph, hidEq, bne_self_eq_false, beq_self_eq_true,
      Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  change (List.range' 0 1 1).foldl (fun hits i =>
    match (#[ev])[i]?.bind (hauntedCreatureDiesHitAt pre src i) with
    | some h => hits.push h
    | none => hits) #[] = _
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]
  have hget : (#[ev])[0]? = some ev := rfl
  rw [hget, Option.bind_some, hhit]
  rfl

/-- CR 702.55b–c: `hauntedCreatureDies` produces `#[]` across ANY batch whenever `src.zone ≠ .exile`
or `src.status.hauntingId = none` (e.g., an unexiled card or a card exiled without haunting). -/
theorem matchZoneAndResourcePattern_hauntedCreatureDies_empty_of_not_exiled_haunting
    (pre : GameSnapshot) (post board : Game) (batch : Array GameEvent) (src : GameObject)
    (srcCtrl : PlayerId) (grouping : BatchGrouping) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx)
    (hnot : src.zone ≠ .exile ∨ src.status.hauntingId = none) :
    matchZoneAndResourcePattern pre post batch board src srcCtrl grouping
        .hauntedCreatureDies limit matchCtx? = #[] := by
  rw [matchZoneAndResourcePattern_hauntedCreatureDies_eq_foldl]
  have hhitNone : ∀ (i : Nat) (e : GameEvent), hauntedCreatureDiesHitAt pre src i e = none := by
    intro i e
    unfold hauntedCreatureDiesHitAt
    rcases hnot with hnz | hnh
    · have hne : (src.zone != Zone.exile) = true := bne_iff_ne.mpr hnz
      simp [hne]
    · split
      · rfl
      · rw [hnh]
  suffices ∀ (xs : List Nat) (acc : Array TriggerMatchPayload),
      xs.foldl (fun hits i =>
        match batch[i]?.bind (hauntedCreatureDiesHitAt pre src i) with
        | some h => hits.push h
        | none => hits) acc = acc by
    exact this (List.range' 0 batch.size 1) #[]
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons i rest ih =>
    intro acc
    simp only [List.foldl_cons]
    cases batch[i]? with
    | none => exact ih acc
    | some e =>
      rw [Option.bind_some, hhitNone i e]
      exact ih acc

/-- CR 702.55b–c / CR 702.26b / CR 713.8: `hauntedCreatureDies` produces `#[]` on a singleton
`.moved` event whenever `before.phasedOut = true`, `meldSec = true` (secondary meld split),
`evFrom ≠ .battlefield`, `evTo` is not a graveyard (e.g. exiled / bounced / tucked), or
`before.id ≠ some hid`. -/
theorem matchZoneAndResourcePattern_hauntedCreatureDies_moved_empty_of_excluded
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (limit : TriggerLimit) (hid : ObjectId)
    (turn : Nat) (before after : EventObject) (evFrom evTo : Zone)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (matchCtx? : Option TriggerMatchCtx)
    (hhaunt : src.status.hauntingId = some hid)
    (hexcl : before.phasedOut = true ∨ meldSec = true ∨ evFrom ≠ .battlefield ∨
      (∀ gOwner, evTo ≠ .graveyard gOwner) ∨ before.id ≠ some hid) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom evTo evVerb evActor ew lp meldSec)) cause
    matchZoneAndResourcePattern pre post #[ev] board src srcCtrl grouping
        .hauntedCreatureDies limit matchCtx? = #[] := by
  intro ev
  rw [matchZoneAndResourcePattern_hauntedCreatureDies_eq_foldl]
  have hhit : hauntedCreatureDiesHitAt pre src 0 ev = none := by
    unfold hauntedCreatureDiesHitAt
    dsimp only [ev, GameEvent.rules]
    by_cases hnz : src.zone = .exile
    · have hneF : (src.zone != Zone.exile) = false := by rw [hnz]; rfl
      simp only [hneF, hhaunt, Bool.false_eq_true, ↓reduceIte]
      cases evFrom with
      | battlefield =>
        cases evTo with
        | graveyard gOwner =>
          rcases hexcl with hph | hmeld | hfrom | hto | hidNe
          · simp [hph]
          · simp [hmeld]
          · exact absurd rfl hfrom
          · exact absurd rfl (hto gOwner)
          · have hne : (before.id == some hid) = false := by
              apply Bool.eq_false_iff.mpr
              intro h
              cases hid0 : before.id with
              | none => rw [hid0] at h; exact Bool.noConfusion h
              | some bid =>
                rw [hid0] at h
                have heq : bid = hid := beq_iff_eq.mp h
                exact hidNe (hid0.trans (congrArg some heq))
            simp [hne]
        | _ => rfl
      | _ => rfl
    · have hne : (src.zone != Zone.exile) = true := bne_iff_ne.mpr hnz
      simp [hne]
  change (List.range' 0 1 1).foldl (fun hits i =>
    match (#[ev])[i]?.bind (hauntedCreatureDiesHitAt pre src i) with
    | some h => hits.push h
    | none => hits) #[] = #[]
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]
  have hget : (#[ev])[0]? = some ev := rfl
  rw [hget, Option.bind_some, hhit]

/-- CR 702.55b–c / CR 800.4a: A haunted creature leaving the game via `ZoneEvent.ceasedToExist`
(e.g. its owner concedes or loses the game) does not trigger `hauntedCreatureDies`. -/
theorem matchZoneAndResourcePattern_hauntedCreatureDies_ceasedToExist_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (limit : TriggerLimit) (turn : Nat) (snap : EventObject)
    (cause : EventCause) (matchCtx? : Option TriggerMatchCtx) :
    matchZoneAndResourcePattern pre post #[GameEvent.ceasedToExist turn snap cause] board
        src srcCtrl grouping .hauntedCreatureDies limit matchCtx? = #[] := by
  rw [matchZoneAndResourcePattern_hauntedCreatureDies_eq_foldl]
  have h1 : #[GameEvent.ceasedToExist turn snap cause].size = 1 := rfl
  rw [h1]
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]
  have hget : (#[GameEvent.ceasedToExist turn snap cause])[0]? =
      some (GameEvent.ceasedToExist turn snap cause) := rfl
  rw [hget, Option.bind_some]
  unfold hauntedCreatureDiesHitAt GameEvent.ceasedToExist
  cases src.zone <;> cases src.status.hauntingId <;> rfl

/-! ### 9. CR 702.55a–c / CR 113.6 / CR 400.7 / CR 603.2d / CR 603.4 / CR 614.6 / CR 704.5d–e / CR 800.4d — Zone Scope, Doubling, `finishExileMove` & Zone-Change Reset -/

/-- CR 113.6 / CR 702.55a: `hauntPermanentTrigger` is active exclusively on `.battlefield`, and
`hauntSpellTrigger` is active exclusively on `.stack`. -/
theorem hauntTriggers_activeZones_iff (zk : ZoneKind) :
    (KeywordAbility.hauntPermanentTrigger.activeZones.contains zk = true ↔ zk = .battlefield) ∧
    (KeywordAbility.hauntSpellTrigger.activeZones.contains zk = true ↔ zk = .stack) := by
  constructor <;> cases zk <;>
    simp [KeywordAbility.hauntPermanentTrigger, KeywordAbility.hauntSpellTrigger,
      Array.contains] <;> decide

/-- CR 603.4 / CR 702.55a: Both `hauntPermanentTrigger` and `hauntSpellTrigger` have no
intervening-if clause (`triggerConditionHolds = true`). -/
theorem hauntTriggers_unconditional (g : Game) (controller : PlayerId)
    (cause source : Option GameObject) (causeCtrl : Option PlayerId) :
    g.triggerConditionHolds controller KeywordAbility.hauntPermanentTrigger cause source causeCtrl = true ∧
    g.triggerConditionHolds controller KeywordAbility.hauntSpellTrigger cause source causeCtrl = true := by
  constructor <;> (
    unfold triggerConditionHolds
    simp [KeywordAbility.hauntPermanentTrigger, KeywordAbility.hauntSpellTrigger,
      TriggerPattern.thisDies, TriggerPattern.permanentDies,
      TriggerPattern.thisSpellResolvedToGraveyard, TriggerPattern.outerWhenConds]
    exact Or.inl rfl)

/-- CR 603.2d / CR 110.1 / CR 702.55c: Exile-zone haunting cards (`source.zone = .exile`)
receive `0` extra trigger copies from battlefield/command/spell trigger doublers. -/
theorem extraTriggerCopies_exile_haunt_zero (g : Game) (ctrl : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (matchedDamagePackets : Array DamagePacket := #[])
    (hExile : source.zone = .exile) :
    g.extraTriggerCopies ctrl source causeEv? matchedPat? matchedDamagePackets = 0 := by
  unfold Game.extraTriggerCopies GameObject.isOnBattlefield
  simp [hExile]

/-- CR 800.4d / CR 702.55a: `enqueueWaitingTriggers` drops any Haunt trigger whose controller has
left the game (`stillInGame = false`). -/
theorem enqueueWaitingTriggers_haunt_departed_controller_noop (g : Game) (wt : WaitingTrigger)
    (hgone : g.stillInGame wt.controller = false) :
    g.enqueueWaitingTriggers #[wt] = g := by
  unfold Game.enqueueWaitingTriggers
  simp [hgone]

/-- CR 702.55b / CR 614.6: If a replacement effect redirected the card away from `.exile` (so
`followMovedAllToZone fromId (· == .exile) = #[]`), `finishExileMove` is an exact no-op and never
sets `hauntingId`. -/
theorem finishExileMove_haunt_empty_noop (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (fromId : ObjectId) (cardName : String) (mods : MoveMods) (cause : EventCause)
    (hnone : g.followMovedAllToZone fromId (· == .exile) = #[]) :
    finishExileMove g env ctx fromId cardName mods cause = g := by
  unfold finishExileMove
  simp [hnone]

/-- CR 702.55b: When a nontoken, non-copy card (`moved`) lands in `.exile` via a Haunt exile
(`mods = { hauntTarget? := some htExpr }`) and `htExpr` resolves to a live battlefield permanent
`haunted`, `finishExileMove` records `ObjectChange.hauntingId (some haunted.id)` on `moved.id`. -/
theorem finishExileMove_haunt_sets_hauntingId (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (fromId : ObjectId) (cardName : String) (htExpr : ObjectExpr) (cause : EventCause)
    (moved haunted : GameObject)
    (hmoved : g.followMovedAllToZone fromId (· == .exile) = #[moved])
    (hnotTok : moved.printed.isToken = false)
    (hnotCopy : moved.isCopy = false)
    (hfaceUp : moved.status.faceDown = false)
    (hsrcNone : ctx.sourceId = none)
    (hhaunted : (resolveLiveObjects g env htExpr).find? (·.isOnBattlefield) = some haunted) :
    finishExileMove g env ctx fromId cardName { hauntTarget? := some htExpr } cause =
      ((g.changeObject moved.id (.hauntingId (some haunted.id))).logMsg
        s!"{g.name moved} haunts {g.name haunted}").logMsg s!"{cardName} is exiled" := by
  unfold finishExileMove
  rw [hmoved]
  dsimp only
  rw [← Array.foldl_toList, ← Array.any_toList]
  simp only [List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil,
    hnotTok, hnotCopy, hfaceUp, hsrcNone, hhaunted, Bool.not_false, Bool.true_and,
    Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Option.any_none]
  rfl

/-- CR 702.55b / CR 704.5d–e: A token or copy (`moved.printed.isToken = true ∨ moved.isCopy = true`)
can never haunt a creature — `finishExileMove` skips `ObjectChange.hauntingId` completely. -/
theorem finishExileMove_haunt_token_or_copy_no_haunt (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (fromId : ObjectId) (cardName : String) (htExpr : ObjectExpr) (cause : EventCause)
    (moved : GameObject)
    (hmoved : g.followMovedAllToZone fromId (· == .exile) = #[moved])
    (htokOrCopy : moved.printed.isToken = true ∨ moved.isCopy = true)
    (hfaceUp : moved.status.faceDown = false)
    (hsrcNone : ctx.sourceId = none) :
    finishExileMove g env ctx fromId cardName { hauntTarget? := some htExpr } cause =
      g.logMsg s!"{cardName} is exiled" := by
  unfold finishExileMove
  rw [hmoved]
  dsimp only
  have hguard : (!moved.printed.isToken && !moved.isCopy) = false := by
    rcases htokOrCopy with h | h <;> simp [h]
  rw [← Array.foldl_toList, ← Array.any_toList]
  simp only [List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil,
    hguard, hfaceUp, hsrcNone, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    Option.any_none]
  rfl

/-- CR 400.7 / CR 702.55b: Moving an object into any zone resets `status.hauntingId` to `none`
(`materializeMovedObject` never copies `hauntingId` across zone changes). -/
theorem materializeMovedObject_hauntingId_none (before after : EventObject)
    (toZone : Zone) (entersWith : CounterBag) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.hauntingId =
      none := by
  unfold materializeMovedObject
  dsimp only
  have hwith : ∀ (st : Status) (bag : CounterBag),
      (st.withCounterBag bag).hauntingId = st.hauntingId := fun _ _ => rfl
  repeat (first | rfl | rw [hwith] | split)

end Game

namespace GameObject

/-- CR 702.55b: `GameObject.applyChange` for `ObjectChange.hauntingId` sets `status.hauntingId`
while preserving object identity, zone, owner, and printed card definition. -/
theorem applyChange_hauntingId (o : GameObject) (v : Option ObjectId) :
    let o' := o.applyChange (.hauntingId v)
    o'.status.hauntingId = v ∧ o'.id = o.id ∧ o'.zone = o.zone ∧ o'.owner = o.owner :=
  ⟨rfl, rfl, rfl, rfl⟩

end GameObject
end Mtg.Engine
