import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.InstallEffect
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.RulesProwessLayer6

/-!
# CR 702.108 Prowess Trigger-Matching, Cast Semantics, Layer-7 & Cleanup Proofs (`Mtg.Engine.Proofs.RulesProwess`)

Re-exports `Mtg.Engine.Proofs.RulesProwessLayer6` (CR 702.108a AST / `SimpleKeyword.prowess`
metadata & parsing / `KeywordTag` matching / `KeywordAbility.expand` producing `prowessTrigger` /
Layer-3 text-change invariance, CR 702.108b cumulative keyword multiplicity & `expandAll`,
CR 122.1b absence of prowess keyword counters, and CR 613.1f Layer-6 / `prowessCount` /
`prowessTriggers` / LKI / face-down / snapshot consistency) and proves the full CR 702.108a–b
runtime trigger, cast-semantics, Layer-4 stack-spell type, resolution, Layer 7c–7d P/T, and
cleanup semantics (`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`,
`Game/Layers/Layer4.lean`, `Game/Layers/Layer7.lean`, `Game/Interpreter/InstallEffect.lean`,
`Game/Pumps.lean`, `Game/Turns.lean`, `Game/Event/Specs.lean`):

- **CR 702.108a / CR 102.2–102.3 / CR 109.5 / CR 305.1 / CR 601.2i / CR 602.2 / CR 603.2 /
  CR 603.2c / CR 702.103b / CR 707.10 / CR 707.12 / CR 708.2 / CR 708.4 / CR 810.5
  (Trigger pattern matching, `BatchEventMask`, cast vs. non-cast exclusions, player filter &
  Layer-4 noncreature stack-spell predicates)**:
  - `patternCouldMatchMask` for `prowessTrigger.pattern` equals `mask.hasCast`.
  - Exact iff characterization of `(BatchEventMask.ofBatch batch hcl).hasCast`: true iff `batch`
    contains a `.rules (.cast (.spellCast _ _ _))` event—so copying a spell on the stack
    (`StackObjectEvent.copied`, CR 707.10), playing a land (`ZoneEvent.moved ... .playLand`,
    CR 305.1), activating an ability (`CastEvent.abilityActivated`, CR 602.2), and putting cards
    or tokens onto the battlefield (`ZoneEvent.moved` / `ZoneEvent.created`) never activate the
    Prowess mask.
  - Exact `matchTriggerPlayerFilter` evaluation of `PlayerFilter.you` to
    `g.stillInGame p && (p == srcCtrl)` (for both `matchCtx? = none` and `some mc`): enforces
    `p == srcCtrl` (CR 109.5, excluding opponents per CR 102.2–102.3 and Two-Headed Giant
    teammates per CR 102.3 / 810.5) together with the shared `matchesPlayerFilterFuel` /
    `matchesPlayerRelation` live-player guard `g.stillInGame p` (`allowLost = false`).
  - Exact `evalTriggerPred` evaluation of `.not (.hasType .creature)` to `!g.isCreature target`
    (for both `matchCtx? = none` and `some mc`), plus direct Layer-4 stack-spell proofs that a
    face-down spell cast via Morph/Disguise is a creature spell (`isCreature = true`, CR 708.2 /
    708.4) and therefore does NOT satisfy Prowess, while a creature cast bestowed on the stack is
    an Enchantment — Aura (`isCreature = false`, CR 702.103b) and therefore DOES satisfy Prowess.
  - `applyBatchGrouping .perOccurrence` identity (CR 603.2c) and `matchAtomicPattern` reduction to
    `matchCastAndTargetPattern`.
  - Exact `matchCastAndTargetPattern` characterizations on singleton and arbitrary batches: a
    `GameEvent.spellCast` produces exactly one hit iff it passes the shared
    `matchCastAndTargetPattern` cast-event sentinel guard
    `!(spellSnap.name.isEmpty && !spellSnap.faceDown)` and live-player guard
    `post.stillInGame casterP`, was cast by `srcCtrl` (CR 109.5) from any zone (hand, graveyard,
    exile, library, command—including cast card copies per CR 707.12), is not an uncast stack
    copy (CR 707.10), and is noncreature (`isCreature = false`); creature spells,
    opponent/teammate spells, casters failing `post.stillInGame`, uncast stack copies, and all
    non-`spellCast` events produce zero hits; and across an arbitrary batch, the hit count equals
    the exact count of matching noncreature `spellCast` events by `srcCtrl`.
- **CR 702.108a–b / CR 113.6 / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d
  (Zone scope, unconditional firing, trigger doubling, and departed-player filtering)**:
  - `prowessTrigger.activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6), atomic single
    disjunct `flattenDisjuncts`, and unconditional `triggerConditionHolds = true` (CR 603.4).
  - CR 603.2d `extraTriggerCopies` theorems: non-battlefield / phased-out non-emblem sources
    receive `0` extra copies; attack-trigger-only (`.attackedWith ..`) and damage-trigger-only
    (`.dealtDamage ..`) doublers contribute `0` extra copies on `spellCast`; cast-trigger doublers
    (`.castSpell pred`, `.castOrCopySpell pred`), event-agnostic permanent doublers
    (`evPat? = none`), and active `.gameRule (.extraTrigger source.id extra) d` effects DO add
    `extra` copies on `spellCast`.
  - CR 800.4d `enqueueWaitingTriggers` drops any waiting trigger whose controller is no longer in
    the game (`!g.stillInGame wt.controller`).
- **CR 702.108a–b / CR 113.7a / CR 400.7 / CR 514.2 / CR 611.2a,c / CR 613.4c–d / CR 700.7 /
  CR 702.26b (Resolution effect installation, Layer 7c `+1/+1`, Layer 7d P/T switch & cleanup
  expiry)**:
  - Exact `execInstallEffect` reduction on `prowessTrigger.effect.body`: when `src` is live and
    phased in on the battlefield (`src.isOnBattlefield = true`), runs `pumpPermanent cur 1 1`
    installing `ContinuousEffectSpec.pump cur.id 1 1` regardless of whether `src` still has
    Prowess or any abilities (CR 113.7a) or is still a creature (CR 700.7); when `src` has left
    the battlefield (CR 400.7) or phased out (CR 702.26b), installs no continuous effect and
    leaves `activeEffects` unchanged.
  - `layerSummary` preservation: pushing `(eid, .pump oid 1 1)` sets `hasPtModify = true` while
    preserving every other `LayerSummary` flag.
  - Exact Layer 7c `Game.pumpOf` theorems: `(+1, +1)` on `o.id = oid`, `(0, 0)` on `o'.id ≠ oid`,
    additive `(+es.size, +es.size)` accumulation across `es.size` resolved Prowess triggers
    (covering both multiple Prowess instances per CR 702.108b and multiple noncreature spells cast
    in the same turn), and incremental additivity when pushing onto existing `.objects`-scoped
    `.untilEndOfTurn` pump/switch effects.
  - Exact Layer 7c + Layer 7d `snapshotPT` / `snapshotPower` / `snapshotToughness` / `power` /
    `toughness` theorems: Layer 7c applies Prowess's `+1/+1` bonus to both power and toughness
    BEFORE any Layer 7d P/T switch (CR 613.4c before CR 613.4d).
  - CR 514.2 cleanup expiry: `(ContinuousEffectSpec.pump oid 1 1).duration = .untilEndOfTurn`,
    `EffectDuration.untilEndOfTurn.endsAtCleanup = true`, `effectEndsAtCleanup` and `effectObject?`
    match both `expireObjectUntilEotEffects` and `Turns.clearEOT`'s cleanup predicate, and expiring
    `eid` removes the pump from `activeEffects` restoring `pumpOf` to `(0, 0)`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdPr : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdPr : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdPr : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

namespace Game

/-! ### 5. CR 702.108a / CR 109.5 / CR 305.1 / CR 601.2i / CR 602.2 / CR 603.2 / CR 702.103b / CR 707.10 / CR 708.4 — Trigger Pattern Matching, `BatchEventMask` & Noncreature Spell Predicates -/

/-- CR 702.108a / CR 601.2i: `patternCouldMatchMask` tests `m.hasCast` for `prowessTrigger`. -/
theorem patternCouldMatchMask_prowess (m : BatchEventMask) :
    patternCouldMatchMask m KeywordAbility.prowessTrigger.pattern = m.hasCast := rfl

/-- CR 702.108a / CR 601.2i: A singleton `GameEvent.spellCast` batch activates
`BatchEventMask.hasCast` and therefore satisfies `patternCouldMatchMask` for `prowessTrigger`,
while leaving `hasAttack`, `hasBlock`, `hasBecameBlocked`, `hasRemainedUnblocked`, `hasDamage`,
`hasLifeLoss`, `hasCopySpell`, `hasPlayLand`, `hasActivate`, `hasZoneEnter`, and `hasZoneLeave`
all `false`. -/
theorem batchEventMask_ofBatch_spellCast (turn : Nat) (caster : PlayerId) (eo : EventObject)
    (fromZ : Zone) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.spellCast turn caster eo fromZ cause] hcl
    m.hasCast = true ∧
    patternCouldMatchMask m KeywordAbility.prowessTrigger.pattern = true ∧
    m.hasAttack = false ∧
    m.hasBlock = false ∧
    m.hasBecameBlocked = false ∧
    m.hasRemainedUnblocked = false ∧
    m.hasDamage = false ∧
    m.hasLifeLoss = false ∧
    m.hasCopySpell = false ∧
    m.hasPlayLand = false ∧
    m.hasActivate = false ∧
    m.hasZoneEnter = false ∧
    m.hasZoneLeave = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 707.10 / CR 702.108a: Copying a spell on the stack (`StackObjectEvent.copied`, e.g., Storm,
Replicate, or copy effects) does NOT set `hasCast`, so `patternCouldMatchMask` rejects
`prowessTrigger`. -/
theorem batchEventMask_ofBatch_copied_no_prowess (turn : Nat) (orig : ObjectId)
    (copy : EventObject) (ctrl : PlayerId) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.stackObject (.copied orig copy ctrl)) cause] hcl
    m.hasCast = false ∧
    patternCouldMatchMask m KeywordAbility.prowessTrigger.pattern = false :=
  ⟨rfl, rfl⟩

/-- CR 602.2 / CR 702.108a: Activating an ability (`CastEvent.abilityActivated`) does NOT set
`hasCast`, so `patternCouldMatchMask` rejects `prowessTrigger`. -/
theorem batchEventMask_ofBatch_abilityActivated_no_prowess (turn : Nat) (abId : ObjectId)
    (src : EventObject) (p : PlayerId) (kind : ActivationKind) (cause : Option EventCause)
    (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.abilityActivated turn abId src p kind cause] hcl
    m.hasCast = false ∧
    patternCouldMatchMask m KeywordAbility.prowessTrigger.pattern = false :=
  ⟨rfl, rfl⟩

private def maskAddZoneSpecPr (m : BatchEventMask) : ZoneEvent → BatchEventMask
  | .created obj _ =>
    if obj.zone == .battlefield && !obj.phasedOut then
      { m with hasZoneEnter := true, hasCreate := true, hasZoneMove := true }
    else m
  | .moved before _ fromZ toZ verb _ _ _ _ =>
    let isEnter := fromZ != .battlefield && toZ == .battlefield
    let isLeave := fromZ == .battlefield && toZ != .battlefield && !before.phasedOut
    let isSac := isLeave && verb == .sacrifice
    let isDraw := match fromZ, toZ, verb with | .library _, .hand _, .draw _ _ => true | _, _, _ => false
    let isDisc := match fromZ, verb with | .hand p, .discard => toZ != .hand p | _, _ => false
    let isCtr := fromZ == .stack && verb == .counter
    let isPlayLand := isEnter && verb == .playLand
    { m with
      hasZoneMove := true
      hasZoneEnter := m.hasZoneEnter || isEnter
      hasZoneLeave := m.hasZoneLeave || isLeave
      hasSacrifice := m.hasSacrifice || isSac
      hasDraw := m.hasDraw || isDraw
      hasDiscard := m.hasDiscard || isDisc
      hasCountered := m.hasCountered || isCtr
      hasPlayLand := m.hasPlayLand || isPlayLand }
  | .ceasedToExist snap =>
    if snap.zone == .battlefield && !snap.phasedOut then
      { m with hasZoneLeave := true, hasZoneMove := true }
    else m

private def maskAddPermanentSpecPr (m : BatchEventMask) : PermanentEvent → BatchEventMask
  | .tapped _ _ => { m with hasTap := true }
  | .untapped _ => { m with hasUntap := true }
  | .transformed _ _ => { m with hasTransform := true }
  | .exerted _ _ => { m with hasExert := true }
  | .connived _ _ => { m with hasConnive := true }
  | .evolved _ _ => { m with hasEvolve := true }
  | .trained _ _ => { m with hasTrain := true }
  | .exploited _ _ _ => { m with hasExploit := true }
  | .phasedOut _ _ => { m with hasPhaseOut := true }
  | .unattached _ _ => { m with hasUnattach := true }
  | .attached _ host (some prev) => if prev != host then { m with hasUnattach := true } else m
  | .designation .. => { m with hasDesignation := true }
  | .counters .. => { m with hasCounters := true }
  | .turnedFaceUp _ => { m with hasTurnedFaceUp := true }
  | _ => m

private def maskAddRuleSpecPr (m : BatchEventMask) : RulesEvent → BatchEventMask
  | .zone z => maskAddZoneSpecPr m z
  | .permanent p => maskAddPermanentSpecPr m p
  | .combat (.attackersDeclared _ _) => { m with hasAttack := true }
  | .combat (.remainedUnblocked _) => { m with hasRemainedUnblocked := true }
  | .combat (.blockersDeclared _ _) => { m with hasBlock := true }
  | .combat (.becameBlocked _ _) => { m with hasBecameBlocked := true }
  | .combat (.addedBlockers _ _ _ _) => { m with hasAddedBlockers := true }
  | .combat _ => m
  | .damage (.dealt _) => { m with hasDamage := true }
  | .damage _ => m
  | .life (.gained _ _) => { m with hasLifeGain := true }
  | .life (.lost _ _ _ _) => { m with hasLifeLoss := true }
  | .cast (.spellCast _ _ _) => { m with hasCast := true, hasTarget := true }
  | .cast (.abilityActivated _ _ _ _) => { m with hasActivate := true, hasTarget := true }
  | .cast (.targeted _ _ _ _) => { m with hasTarget := true }
  | .cast _ => m
  | .player (.lost _ _) => { m with hasPlayerLost := true, hasPlayerAction := true }
  | .player (.scried ..) | .player (.surveilled ..) | .player (.proliferated ..)
  | .player (.ringTempted ..) | .player (.manaAdded ..) | .player (.facedDilemma ..)
  | .player (.randomAction ..) | .player (.searched ..) | .player (.bent ..)
  | .player (.committedCrime ..) | .player (.becameMonarch ..) | .player (.coinFlipped ..) =>
    { m with hasPlayerAction := true }
  | .player (.manaSpent ..) => { m with hasManaSpent := true }
  | .player _ => m
  | .turn (.stepBegan _ _) => { m with hasStep := true }
  | .turn _ => m
  | .stackObject (.resolved ..) => { m with hasStackResolve := true }
  | .stackObject (.copied ..) => { m with hasCopySpell := true }
  | .stackObject _ => m
  | .triggerQueue (.triggered ..) | .triggerQueue (.putOnStack ..) => { m with hasTriggered := true }
  | .triggerQueue _ => m
  | .continuousEffect _ | .delayedTrigger _ => m

private def maskStepSpecPr (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecPr m r

private theorem maskAddZoneSpecPr_hasCast (m : BatchEventMask) (z : ZoneEvent) :
    (maskAddZoneSpecPr m z).hasCast = m.hasCast := by
  cases z with
  | created obj _ => dsimp only [maskAddZoneSpecPr]; split <;> rfl
  | moved _ _ _ _ _ _ _ _ _ => rfl
  | ceasedToExist snap => dsimp only [maskAddZoneSpecPr]; split <;> rfl

private theorem maskAddPermanentSpecPr_hasCast (m : BatchEventMask) (p : PermanentEvent) :
    (maskAddPermanentSpecPr m p).hasCast = m.hasCast := by
  cases p with
  | attached _ _ prev =>
    cases prev with
    | none => rfl
    | some _ => dsimp only [maskAddPermanentSpecPr]; split <;> rfl
  | _ => rfl

private theorem maskAddRuleSpecPr_hasCast (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecPr m r).hasCast = true ↔
      m.hasCast = true ∨ ∃ eo p fz, r = .cast (.spellCast eo p fz) := by
  cases r with
  | zone z =>
    rw [maskAddRuleSpecPr, maskAddZoneSpecPr_hasCast]
    simp
  | permanent p =>
    rw [maskAddRuleSpecPr, maskAddPermanentSpecPr_hasCast]
    simp
  | combat c =>
    cases c <;> simp [maskAddRuleSpecPr]
  | damage d =>
    cases d <;> simp [maskAddRuleSpecPr]
  | life l =>
    cases l <;> simp [maskAddRuleSpecPr]
  | cast c =>
    cases c with
    | spellCast eo p fz => simp [maskAddRuleSpecPr]
    | _ => simp [maskAddRuleSpecPr]
  | player p =>
    cases p <;> simp [maskAddRuleSpecPr]
  | turn t =>
    cases t <;> simp [maskAddRuleSpecPr]
  | stackObject s =>
    cases s <;> simp [maskAddRuleSpecPr]
  | triggerQueue t =>
    cases t <;> simp [maskAddRuleSpecPr]
  | continuousEffect _ => simp [maskAddRuleSpecPr]
  | delayedTrigger _ => simp [maskAddRuleSpecPr]

private theorem batchEventMask_ofBatch_eq_foldl_spec_pr (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecPr { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  rfl

/-- CR 702.108a / CR 601.2i / CR 707.10 / CR 305.1 / CR 602.2: Across ANY simultaneous batch of
events, `(BatchEventMask.ofBatch batch hcl).hasCast = true` (equivalently
`patternCouldMatchMask ... prowessTrigger.pattern = true`) if and only if `batch` contains at
least one `.rules (.cast (.spellCast _ _ _))` event. -/
theorem batchEventMask_ofBatch_hasCast_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasCast = true ↔
      ∃ e ∈ batch, ∃ eo p fz, e.change = .rules (.cast (.spellCast eo p fz)) := by
  rw [batchEventMask_ofBatch_eq_foldl_spec_pr]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecPr m).hasCast = true ↔
        m.hasCast = true ∨ ∃ e ∈ xs, ∃ eo p fz, e.change = .rules (.cast (.spellCast eo p fz)) by
    have h := this batch.toList { hasControlLost := hcl }
    simpa [Array.mem_toList_iff] using h
  intro xs
  induction xs with
  | nil => intro m; simp
  | cons e rest ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih]
    have hstep :
        (maskStepSpecPr m e).hasCast = true ↔
          m.hasCast = true ∨ ∃ eo p fz, e.change = .rules (.cast (.spellCast eo p fz)) := by
      unfold maskStepSpecPr
      have hcnt : (if !e.countersPutInEvent.isEmpty then { m with hasCounters := true } else m).hasCast =
          m.hasCast := by
        split <;> rfl
      cases hch : e.change with
      | engine _ =>
        dsimp only
        rw [hcnt]
        simp
      | rules r =>
        dsimp only
        rw [maskAddRuleSpecPr_hasCast, hcnt]
        simp
    rw [hstep]
    constructor
    · rintro ((hm | ⟨eo, p, fz, he⟩) | ⟨e', he', eo, p, fz, he⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨e, List.mem_cons_self, eo, p, fz, he⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', eo, p, fz, he⟩
    · rintro (hm | ⟨e', he', eo, p, fz, he⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp he' with rfl | hmem'
        · exact Or.inl (Or.inr ⟨eo, p, fz, he⟩)
        · exact Or.inr ⟨e', hmem', eo, p, fz, he⟩

/-- CR 305.1 / CR 702.108a: Playing a land (`ZoneEvent.moved ... .playLand`) does NOT set `hasCast`,
so `patternCouldMatchMask` rejects `prowessTrigger`. -/
theorem batchEventMask_ofBatch_playLand_no_prowess (turn : Nat) (before after : EventObject)
    (fromZ : Zone) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch
      #[GameEvent.rules turn (.zone (.moved before after fromZ .battlefield .playLand)) cause] hcl
    m.hasCast = false ∧
    patternCouldMatchMask m KeywordAbility.prowessTrigger.pattern = false := by
  dsimp only
  have h : (BatchEventMask.ofBatch
      #[GameEvent.rules turn (.zone (.moved before after fromZ .battlefield .playLand)) cause] hcl).hasCast = false := by
    apply Bool.eq_false_iff.mpr
    intro hcast
    rw [batchEventMask_ofBatch_hasCast_iff] at hcast
    rcases hcast with ⟨e, he, _, _, _, hch⟩
    have heq : e = GameEvent.rules turn (.zone (.moved before after fromZ .battlefield .playLand)) cause := by
      simpa using he
    subst heq
    cases hch
  exact ⟨h, h⟩

/-- CR 702.108a: Creating an object/token (`ZoneEvent.created`) does NOT set `hasCast`, so
`patternCouldMatchMask` rejects `prowessTrigger`. -/
theorem batchEventMask_ofBatch_zoneCreated_no_prowess (turn : Nat) (obj : EventObject)
    (ctrl : PlayerId) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.zone (.created obj ctrl)) cause] hcl
    m.hasCast = false ∧
    patternCouldMatchMask m KeywordAbility.prowessTrigger.pattern = false := by
  dsimp only
  have h : (BatchEventMask.ofBatch #[GameEvent.rules turn (.zone (.created obj ctrl)) cause] hcl).hasCast = false := by
    apply Bool.eq_false_iff.mpr
    intro hcast
    rw [batchEventMask_ofBatch_hasCast_iff] at hcast
    rcases hcast with ⟨e, he, _, _, _, hch⟩
    have heq : e = GameEvent.rules turn (.zone (.created obj ctrl)) cause := by
      simpa using he
    subst heq
    cases hch
  exact ⟨h, h⟩

/-- CR 702.108a / CR 109.5 / CR 810.5: Evaluating Prowess's caster filter `PlayerFilter.you` in
`matchTriggerPlayerFilter` checks `p == srcCtrl` (CR 109.5) together with the shared
`matchesPlayerFilterFuel` / `matchesPlayerRelation` live-player guard `g.stillInGame p`
(`allowLost = false`), for both `matchCtx? = none` and `matchCtx? = some mc`. -/
theorem matchTriggerPlayerFilter_prowess_you (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (p : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.matchTriggerPlayerFilter src srcCtrl .you p triggerSubject? matchCtx? =
      (g.stillInGame p && (p == srcCtrl)) := by
  have hred : ∀ (b1 b2 : Bool),
      ((false || b1) && (if (!false && !b1) = true then false else b2) &&
        (if (!false && !b1) = true then false else true)) = (b1 && b2) := by
    intro b1 b2
    cases b1 <;> cases b2 <;> rfl
  cases matchCtx? with
  | none => exact hred (g.stillInGame p) (p == srcCtrl)
  | some mc => exact hred (g.stillInGame p) (p == srcCtrl)

/-- CR 702.108a / CR 102.2–102.3 / CR 109.5 / CR 810.5: Any other player `p ≠ srcCtrl` (whether an
opponent or a Two-Headed Giant teammate) fails Prowess's `PlayerFilter.you` check. -/
theorem matchTriggerPlayerFilter_prowess_you_ne (g : Game) (src : GameObject) (srcCtrl p : PlayerId)
    (hne : p ≠ srcCtrl) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.matchTriggerPlayerFilter src srcCtrl .you p triggerSubject? matchCtx? = false := by
  rw [matchTriggerPlayerFilter_prowess_you (triggerSubject? := triggerSubject?) (matchCtx? := matchCtx?)]
  have hbeq : (p == srcCtrl) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Shared `matchesPlayerFilterFuel` / `matchesPlayerRelation` (`allowLost = false`) live-player
guard: when `g.stillInGame p = false`, `matchTriggerPlayerFilter` for `PlayerFilter.you` returns
`false`. -/
theorem matchTriggerPlayerFilter_prowess_you_departed (g : Game) (src : GameObject)
    (srcCtrl p : PlayerId) (hdep : g.stillInGame p = false)
    (triggerSubject? : Option GameObject := none) (matchCtx? : Option TriggerMatchCtx := none) :
    g.matchTriggerPlayerFilter src srcCtrl .you p triggerSubject? matchCtx? = false := by
  rw [matchTriggerPlayerFilter_prowess_you (triggerSubject? := triggerSubject?) (matchCtx? := matchCtx?), hdep]
  rfl

/-- CR 702.108a: Evaluating Prowess's noncreature spell predicate `.not (.hasType .creature)` in
`evalTriggerPred` checks `!g.isCreature target` (for both `matchCtx? = none` and
`matchCtx? = some mc`). -/
theorem evalTriggerPred_prowess_noncreature (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.not (.hasType .creature)) triggerSubject? matchCtx? =
      !g.isCreature target := by
  cases matchCtx? with
  | none => rfl
  | some mc => rfl

/-- CR 708.2 / CR 708.4 / CR 702.108a: A face-down (unbestowed, non-LKI) spell on the stack is
evaluated by Layer 4 as a creature (`g.isCreature spell = true`), so Prowess's noncreature spell
predicate evaluates to `false` (face-down Morph/Disguise spells do NOT trigger Prowess). -/
theorem evalTriggerPred_prowess_faceDown_stack_false (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (spell : GameObject)
    (hzone : spell.zone = .stack) (hfd : spell.status.faceDown = true)
    (hnotBestow : spell.status.bestowed = false) (hnotLki : spell.isLkiSnapshot = false)
    (triggerSubject? : Option GameObject := none) (matchCtx? : Option TriggerMatchCtx := none) :
    g.isCreature spell = true ∧
    g.evalTriggerPred src srcCtrl spell (.not (.hasType .creature)) triggerSubject? matchCtx? =
      false := by
  have hmask : isFaceDownMasked spell = true := by
    unfold isFaceDownMasked
    rw [hfd, hzone]
    rfl
  have hnotBf : spell.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield
    rw [hzone]
    rfl
  have hnotBA : isBestowAura spell = false := by
    unfold isBestowAura
    simp [hnotBestow]
  have hbc : g.baseCard spell =
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) } := by
    unfold baseCard copiableValues
    simp [hmask]
  have hty : g.types spell = #[.creature] := by
    unfold types
    simp only [hnotLki, hnotBA, hnotBf, hmask, hbc, Bool.false_eq_true, Bool.not_true,
      Bool.false_and, ↓reduceIte]
    rfl
  have hcrea : g.isCreature spell = true := by
    unfold isCreature hasType Array.contains
    rw [hty, ← Array.any_toList]
    rfl
  refine ⟨hcrea, ?_⟩
  rw [evalTriggerPred_prowess_noncreature (triggerSubject? := triggerSubject?) (matchCtx? := matchCtx?), hcrea]
  rfl

/-- CR 702.103b / CR 702.108a: A creature cast bestowed (`spell.status.bestowed = true`) on the
stack (`spell.zone = .stack`, non-LKI) is evaluated by Layer 4 as an Enchantment — Aura with
`CardType.creature` stripped (`g.isCreature spell = false`), so Prowess's noncreature spell
predicate evaluates to `true`. -/
theorem evalTriggerPred_prowess_bestow_stack_true (g : Game) (src : GameObject)
    (srcCtrl : PlayerId) (spell : GameObject)
    (hzone : spell.zone = .stack) (hbestow : spell.status.bestowed = true)
    (hnotLki : spell.isLkiSnapshot = false)
    (triggerSubject? : Option GameObject := none) (matchCtx? : Option TriggerMatchCtx := none) :
    g.isCreature spell = false ∧
    g.evalTriggerPred src srcCtrl spell (.not (.hasType .creature)) triggerSubject? matchCtx? =
      true := by
  have hba : isBestowAura spell = true := by
    unfold isBestowAura
    rw [hbestow, hzone]
    rfl
  have hnotBf : spell.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield
    rw [hzone]
    rfl
  have htyEq : g.types spell = (g.evalLayer4NonBattlefield spell).types := by
    unfold types
    simp only [hnotLki, hba, Bool.false_eq_true, ↓reduceIte]
    unfold evalLayer4Full
    simp only [hnotLki, hnotBf, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    unfold evalLayer4NonBattlefieldWithPeers
    dsimp only
    split <;> rfl
  have hnoCrea : (g.evalLayer4NonBattlefield spell).types.contains .creature = false := by
    unfold evalLayer4NonBattlefield
    simp only [hba, ↓reduceIte]
    generalize hts0 :
      (if isFaceDownMasked spell || (g.baseCard spell).staticAbilities.isEmpty then #[]
       else if (g.evalLayer3 spell).isEmpty then (g.baseCard spell).staticAbilities
       else (g.baseCard spell).staticAbilities.map (TextChange.applyStaticAbility (g.evalLayer3 spell))).foldl
        (fun (x : Array CardType × Array CardSubtype × Array Supertype) ab =>
          match ab with
          | .characteristicDefining (.setTypes tm) => tm.apply x.1 x.2.1 x.2.2
          | _ => x)
        ((g.baseCard spell).types,
          if (g.evalLayer3 spell).isEmpty then (g.baseCard spell).subtypes
          else (g.baseCard spell).subtypes.map (TextChange.applySubtype (g.evalLayer3 spell)),
          (g.baseCard spell).supertypes) = triple
    have hfilt : (triple.1.filter (· != CardType.creature)).contains .creature = false := by
      apply Bool.eq_false_iff.mpr
      intro hmem0
      unfold Array.contains at hmem0
      rw [← Array.any_toList, Array.toList_filter, List.any_eq_true] at hmem0
      rcases hmem0 with ⟨ct, hmem, hbeq⟩
      have hne := (List.mem_filter.mp hmem).2
      have hct : ct = .creature := by
        cases ct <;> first | rfl | exact Bool.noConfusion hbeq
      subst hct
      exact Bool.noConfusion hne
    split
    · exact hfilt
    · apply Bool.eq_false_iff.mpr
      intro hor
      unfold Array.contains at hor
      rw [← Array.any_toList, Array.toList_push, List.any_append, List.any_cons, List.any_nil] at hor
      rcases (Bool.or_eq_true _ _).mp hor with h1 | h2
      · have h1' : (triple.1.filter (· != CardType.creature)).contains .creature = true := by
          unfold Array.contains
          rw [← Array.any_toList]
          exact h1
        rw [hfilt] at h1'
        exact Bool.noConfusion h1'
      · simp only [Bool.or_false] at h2
        exact Bool.noConfusion h2
  have hcrea : g.isCreature spell = false := by
    unfold isCreature hasType
    rw [htyEq]
    exact hnoCrea
  refine ⟨hcrea, ?_⟩
  rw [evalTriggerPred_prowess_noncreature (triggerSubject? := triggerSubject?) (matchCtx? := matchCtx?), hcrea]
  rfl

/-- CR 603.2c / CR 702.108a: `applyBatchGrouping .perOccurrence` is the identity on trigger hits. -/
theorem applyBatchGrouping_perOccurrence_pr (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.108a / CR 603.2c: `matchAtomicPattern` dispatches `prowessTrigger`'s pattern directly to
`matchCastAndTargetPattern` with `.perOccurrence` identity grouping. -/
theorem matchAtomicPattern_prowess (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post batch board src srcCtrl KeywordAbility.prowessTrigger
      KeywordAbility.prowessTrigger.pattern controlLostList matchCtx? =
    matchCastAndTargetPattern pre post batch src srcCtrl
      KeywordAbility.prowessTrigger.pattern .unlimited matchCtx? := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.prowessTrigger]
  exact applyBatchGrouping_perOccurrence_pr _

private def prowessCastHitAt (post : Game) (srcCtrl : PlayerId)
    (eIdx : Nat) (e : GameEvent) : Option TriggerMatchPayload :=
  match e.change with
  | .rules (.cast (.spellCast spellSnap casterP _)) =>
    if !(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
        (post.stillInGame casterP && (casterP == srcCtrl)) then
      let castObj := findTriggerEventObj post spellSnap
      if !GameEvent.isUncastStackCopy post.events castObj.id && !post.isCreature castObj then
        some {
          eventIdx := eIdx, cause := some castObj, causeController := some casterP,
          lastKnownPower := none, groupPlayer? := some casterP,
          groupSourceId? := some castObj.id }
      else none
    else none
  | _ => none

private theorem forIn_list_foldl_id_pr {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem matchCastAndTargetPattern_prowess_eq_foldl (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchCastAndTargetPattern pre post batch src srcCtrl
      KeywordAbility.prowessTrigger.pattern .unlimited matchCtx? =
    (List.range' 0 batch.size 1).foldl (fun hits eIdx =>
      match batch[eIdx]?.bind (prowessCastHitAt post srcCtrl eIdx) with
      | some h => hits.push h
      | none => hits) #[] := by
  unfold matchCastAndTargetPattern
  dsimp only [KeywordAbility.prowessTrigger, TriggeredAbility.ofPattern,
    TriggerPattern.youCastNoncreature, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_pr (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits eIdx =>
      match batch[eIdx]?.bind (prowessCastHitAt post srcCtrl eIdx) with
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
      dsimp only [prowessCastHitAt]
      cases hch : e.change with
      | engine _ => rfl
      | rules r =>
        cases r with
        | cast c =>
          cases c with
          | spellCast spellSnap casterP fz =>
            dsimp only
            simp only [Option.all, Bool.true_and, Bool.not_false, Bool.true_or,
              matchTriggerPlayerFilter_prowess_you (triggerSubject? := none) (matchCtx? := matchCtx?),
              evalTriggerPred_prowess_noncreature (triggerSubject? := none) (matchCtx? := matchCtx?)]
            by_cases h1 : (!(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
                (post.stillInGame casterP && (casterP == srcCtrl))) = true
            · simp only [h1, ↓reduceIte]
              generalize hco : findTriggerEventObj post spellSnap = castObj
              by_cases h2 : (!GameEvent.isUncastStackCopy post.events castObj.id && !post.isCreature castObj) = true
              · have hnc : post.isCreature castObj = false := by
                  have hnot := ((Bool.and_eq_true _ _).mp h2).2
                  cases hc : post.isCreature castObj with
                  | false => rfl
                  | true => simp [hc] at hnot
                simp only [h2, ↓reduceIte, Option.orElse, Option.map, Option.isSome,
                  Bool.false_and, Bool.and_true]
                simp only [hnc, Bool.false_eq_true, ↓reduceIte]
                rfl
              · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          | _ => rfl
        | _ => rfl

/-- CR 702.108a / CR 109.5 / CR 601.2i / CR 603.2c / CR 707.12: When `srcCtrl` (passing the
shared live-player guard `post.stillInGame srcCtrl = true`) casts a noncreature spell from ANY
zone `fromZ` (hand, graveyard, exile, library, or command—including a cast card copy per
CR 707.12) that passes the shared `matchCastAndTargetPattern` cast-event sentinel guard
`!(spellSnap.name.isEmpty && !spellSnap.faceDown)` and is not an uncast stack copy (CR 707.10),
`matchCastAndTargetPattern` and `matchAtomicPattern` produce exactly one trigger hit for
`prowessTrigger`. -/
theorem matchCastAndTargetPattern_prowess_singleton_hit (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (spellSnap : EventObject)
    (fromZ : Zone) (cause : Option EventCause)
    (hguard : (spellSnap.name.isEmpty && !spellSnap.faceDown) = false)
    (hlive : post.stillInGame srcCtrl = true)
    (hnotCopy : GameEvent.isUncastStackCopy post.events (findTriggerEventObj post spellSnap).id = false)
    (hnonCrea : post.isCreature (findTriggerEventObj post spellSnap) = false)
    (matchCtx? : Option TriggerMatchCtx := none) :
    let castObj := findTriggerEventObj post spellSnap
    matchCastAndTargetPattern pre post
      #[GameEvent.spellCast turn srcCtrl spellSnap fromZ cause]
      src srcCtrl KeywordAbility.prowessTrigger.pattern .unlimited matchCtx? =
    #[{ eventIdx := 0, cause := some castObj, causeController := some srcCtrl,
        lastKnownPower := none, groupPlayer? := some srcCtrl,
        groupSourceId? := some castObj.id }] := by
  rw [matchCastAndTargetPattern_prowess_eq_foldl]
  have hget : (#[GameEvent.spellCast turn srcCtrl spellSnap fromZ cause] : Array GameEvent)[0]? =
      some (GameEvent.spellCast turn srcCtrl spellSnap fromZ cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold prowessCastHitAt
  dsimp only [GameEvent.spellCast, GameEvent.change]
  simp [hguard, hlive, hnotCopy, hnonCrea]

/-- CR 702.108a / CR 708.2 / CR 708.4: Casting a creature spell (`post.isCreature castObj = true`—including
artifact creatures, enchantment creatures, and face-down Morph/Disguise 2/2 creature spells)
produces ZERO hits for `prowessTrigger`. -/
theorem matchCastAndTargetPattern_prowess_singleton_creature_empty (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl casterP : PlayerId) (turn : Nat) (spellSnap : EventObject)
    (fromZ : Zone) (cause : Option EventCause)
    (hcrea : post.isCreature (findTriggerEventObj post spellSnap) = true)
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchCastAndTargetPattern pre post
      #[GameEvent.spellCast turn casterP spellSnap fromZ cause]
      src srcCtrl KeywordAbility.prowessTrigger.pattern .unlimited matchCtx? = #[] := by
  rw [matchCastAndTargetPattern_prowess_eq_foldl]
  have hget : (#[GameEvent.spellCast turn casterP spellSnap fromZ cause] : Array GameEvent)[0]? =
      some (GameEvent.spellCast turn casterP spellSnap fromZ cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold prowessCastHitAt
  dsimp only [GameEvent.spellCast, GameEvent.change]
  simp [hcrea]

/-- CR 702.108a / CR 102.2–102.3 / CR 109.5 / CR 810.5: Another player (`casterP ≠ srcCtrl`,
whether an opponent or a Two-Headed Giant teammate) casting ANY spell produces ZERO hits for
`prowessTrigger`. -/
theorem matchCastAndTargetPattern_prowess_singleton_other_caster_empty (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl casterP : PlayerId) (turn : Nat)
    (spellSnap : EventObject) (fromZ : Zone) (cause : Option EventCause)
    (hne : casterP ≠ srcCtrl) (matchCtx? : Option TriggerMatchCtx := none) :
    matchCastAndTargetPattern pre post
      #[GameEvent.spellCast turn casterP spellSnap fromZ cause]
      src srcCtrl KeywordAbility.prowessTrigger.pattern .unlimited matchCtx? = #[] := by
  rw [matchCastAndTargetPattern_prowess_eq_foldl]
  have hget : (#[GameEvent.spellCast turn casterP spellSnap fromZ cause] : Array GameEvent)[0]? =
      some (GameEvent.spellCast turn casterP spellSnap fromZ cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold prowessCastHitAt
  dsimp only [GameEvent.spellCast, GameEvent.change]
  have hbeq : (casterP == srcCtrl) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Shared `matchesPlayerFilterFuel` / `matchesPlayerRelation` (`allowLost = false`) live-player
guard: when `post.stillInGame casterP = false`, `matchCastAndTargetPattern` produces ZERO hits for
`prowessTrigger`. -/
theorem matchCastAndTargetPattern_prowess_singleton_departed_caster_empty (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl casterP : PlayerId) (turn : Nat)
    (spellSnap : EventObject) (fromZ : Zone) (cause : Option EventCause)
    (hdep : post.stillInGame casterP = false) (matchCtx? : Option TriggerMatchCtx := none) :
    matchCastAndTargetPattern pre post
      #[GameEvent.spellCast turn casterP spellSnap fromZ cause]
      src srcCtrl KeywordAbility.prowessTrigger.pattern .unlimited matchCtx? = #[] := by
  rw [matchCastAndTargetPattern_prowess_eq_foldl]
  have hget : (#[GameEvent.spellCast turn casterP spellSnap fromZ cause] : Array GameEvent)[0]? =
      some (GameEvent.spellCast turn casterP spellSnap fromZ cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold prowessCastHitAt
  dsimp only [GameEvent.spellCast, GameEvent.change]
  simp [hdep]

/-- CR 707.10 / CR 702.108a: An uncast stack copy (`GameEvent.isUncastStackCopy = true`) produces
ZERO hits for `prowessTrigger`. -/
theorem matchCastAndTargetPattern_prowess_singleton_uncastCopy_empty (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl casterP : PlayerId) (turn : Nat)
    (spellSnap : EventObject) (fromZ : Zone) (cause : Option EventCause)
    (hcopy : GameEvent.isUncastStackCopy post.events (findTriggerEventObj post spellSnap).id = true)
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchCastAndTargetPattern pre post
      #[GameEvent.spellCast turn casterP spellSnap fromZ cause]
      src srcCtrl KeywordAbility.prowessTrigger.pattern .unlimited matchCtx? = #[] := by
  rw [matchCastAndTargetPattern_prowess_eq_foldl]
  have hget : (#[GameEvent.spellCast turn casterP spellSnap fromZ cause] : Array GameEvent)[0]? =
      some (GameEvent.spellCast turn casterP spellSnap fromZ cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold prowessCastHitAt
  dsimp only [GameEvent.spellCast, GameEvent.change]
  simp [hcopy]

/-- CR 702.108a / CR 305.1 / CR 602.2 / CR 707.10: Any event that is NOT `.rules (.cast (.spellCast ..))`
(such as `StackObjectEvent.copied`, `ZoneEvent.moved ... .playLand`, `CastEvent.abilityActivated`,
`ZoneEvent.created`, combat, damage, or life events) produces ZERO hits in
`matchCastAndTargetPattern` and `matchAtomicPattern` for `prowessTrigger`. -/
theorem matchCastAndTargetPattern_prowess_singleton_nonCast_empty (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl : PlayerId) (e : GameEvent)
    (hnot : ∀ eo p fz, e.change ≠ .rules (.cast (.spellCast eo p fz)))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchCastAndTargetPattern pre post #[e] src srcCtrl
      KeywordAbility.prowessTrigger.pattern .unlimited matchCtx? = #[] := by
  rw [matchCastAndTargetPattern_prowess_eq_foldl]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold prowessCastHitAt
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | cast c =>
      cases c with
      | spellCast eo p fz => exact absurd hch (hnot eo p fz)
      | _ => rfl
    | _ => rfl

/-- CR 702.108a / CR 603.2c: Across an arbitrary simultaneous batch `batch`, the number of
Prowess trigger hits produced by `matchCastAndTargetPattern` equals the exact number of matching
noncreature `spellCast` events by the living controller `srcCtrl` in `batch`. -/
theorem matchCastAndTargetPattern_prowess_batch_count (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx := none) :
    (matchCastAndTargetPattern pre post batch src srcCtrl
      KeywordAbility.prowessTrigger.pattern .unlimited matchCtx?).size =
    (batch.filter fun e =>
      match e.change with
      | .rules (.cast (.spellCast spellSnap casterP _)) =>
        let castObj := findTriggerEventObj post spellSnap
        !(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
          post.stillInGame casterP && (casterP == srcCtrl) &&
          !GameEvent.isUncastStackCopy post.events castObj.id &&
          !post.isCreature castObj
      | _ => false).size := by
  rw [matchCastAndTargetPattern_prowess_eq_foldl]
  have hcount : ∀ (k start : Nat) (acc : Array TriggerMatchPayload),
      k = batch.size - start →
      ((List.range' start k 1).foldl (fun hits eIdx =>
        match batch[eIdx]?.bind (prowessCastHitAt post srcCtrl eIdx) with
        | some h => hits.push h
        | none => hits) acc).size =
      acc.size + ((batch.toList.drop start).filter fun e =>
        match e.change with
        | .rules (.cast (.spellCast spellSnap casterP _)) =>
          let castObj := findTriggerEventObj post spellSnap
          !(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
            post.stillInGame casterP && (casterP == srcCtrl) &&
            !GameEvent.isUncastStackCopy post.events castObj.id &&
            !post.isCreature castObj
        | _ => false).length := by
    intro k
    induction k with
    | zero =>
      intro start acc hk
      have hge : batch.toList.length ≤ start := by
        have hsz : batch.size ≤ start := by omega
        simpa using hsz
      rw [List.drop_eq_nil_of_le hge]
      simp
    | succ m ih =>
      intro start acc hk
      have hlt : start < batch.size := by omega
      have hltL : start < batch.toList.length := by simpa using hlt
      simp only [List.range', List.foldl_cons]
      rw [ih (start + 1) _ (by omega)]
      have hdrop : batch.toList.drop start = batch.toList[start]'hltL :: batch.toList.drop (start + 1) :=
        List.drop_eq_getElem_cons hltL
      rw [hdrop, List.filter_cons]
      have hget : batch[start]? = some (batch.toList[start]'hltL) := by
        rw [Array.getElem?_eq_getElem hlt]; rfl
      rw [hget, Option.bind_some]
      unfold prowessCastHitAt
      dsimp only
      cases hch : (batch.toList[start]'hltL).change with
      | engine _ => simp
      | rules r =>
        cases r with
        | cast c =>
          cases c with
          | spellCast spellSnap casterP _ =>
            dsimp only
            let castObj := findTriggerEventObj post spellSnap
            by_cases h1 : (!(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
                (post.stillInGame casterP && (casterP == srcCtrl))) = true
            · rcases (Bool.and_eq_true _ _).mp h1 with ⟨hn, h2⟩
              rcases (Bool.and_eq_true _ _).mp h2 with ⟨hlv, heq⟩
              by_cases h3 : (!GameEvent.isUncastStackCopy post.events castObj.id &&
                  !post.isCreature castObj) = true
              · rcases (Bool.and_eq_true _ _).mp h3 with ⟨hncp, hnc⟩
                simp only [hn, hlv, heq, hncp, hnc, Bool.and_self, ↓reduceIte, Array.size_push,
                  List.length_cons, castObj]
                omega
              · have hfalse : (!(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
                    post.stillInGame casterP && (casterP == srcCtrl) &&
                    !GameEvent.isUncastStackCopy post.events castObj.id &&
                    !post.isCreature castObj) = false := by
                  simp only [hn, hlv, heq, Bool.and_true, Bool.true_and]
                  exact Bool.eq_false_iff.mpr fun hc => h3 hc
                simp only [h1, h3, hfalse, Bool.false_eq_true, ↓reduceIte, castObj]
            · have hfalse : (!(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
                  post.stillInGame casterP && (casterP == srcCtrl) &&
                  !GameEvent.isUncastStackCopy post.events castObj.id &&
                  !post.isCreature castObj) = false := by
                apply Bool.eq_false_iff.mpr
                intro hc
                rw [Bool.and_eq_true] at hc
                rw [Bool.and_eq_true] at hc
                rw [Bool.and_eq_true] at hc
                rw [Bool.and_eq_true] at hc
                exact h1 (by simp [hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2])
              simp only [h1, hfalse, Bool.false_eq_true, ↓reduceIte, castObj]
          | _ => simp
        | _ => simp
  have h0 := hcount batch.size 0 #[] (Nat.sub_zero batch.size)
  simp only [Array.size_empty, Nat.zero_add, List.drop_zero] at h0
  rw [h0]
  rw [← Array.length_toList, Array.toList_filter]

/-! ### 6. CR 702.108a–b / CR 113.6 / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Doubling & Departed Players -/

/-- CR 113.6 / CR 702.108a: `prowessTrigger` is active exclusively on the battlefield. -/
theorem prowessTrigger_activeZones_contains_iff (zk : ZoneKind) :
    KeywordAbility.prowessTrigger.activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 702.108a: `prowessTrigger` has a single atomic disjunct with no outer `whenCond`, so
multi-disjunct `.or` deduplication never suppresses separate Prowess instances. -/
theorem prowessTrigger_flattenDisjuncts :
    KeywordAbility.prowessTrigger.pattern.flattenDisjuncts =
      #[(.castSpell .you (.not (.hasType .creature)), #[])] := rfl

/-- CR 702.108a / CR 603.4: `prowessTrigger` has no intervening-`"if"` condition, no outer `when`
conditions, and no optional-once-each-turn guard, so `triggerConditionHolds` is unconditionally
`true` (both on triggering and on resolution). -/
theorem triggerConditionHolds_prowess (g : Game) (controller : PlayerId)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller KeywordAbility.prowessTrigger cause source causeController =
      true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.prowessTrigger, TriggeredAbility.ofPattern, TriggerPattern.youCastNoncreature,
    TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_pr (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 := by
  unfold extraTriggerCopies
  simp [hnotBf, hnotEmb]

private theorem extraTriggerCopies_activeEffects_zero_pr (g : Game) (source : GameObject)
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.activeEffects.foldl (fun acc x =>
      match x.2 with
      | .gameRule (.extraTrigger oid ex) d =>
        if oid == source.id && g.durationActive d then acc + ex else acc
      | _ => acc) 0 = 0 := by
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List (EffectId × ContinuousEffect)),
      (∀ p ∈ xs, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) →
      xs.foldl (fun acc x =>
        match x.2 with
        | .gameRule (.extraTrigger oid ex) d =>
          if oid == source.id && g.durationActive d then acc + ex else acc
        | _ => acc) 0 = 0 by
    exact this g.activeEffects.toList (fun p hp => hnoEff p (Array.mem_toList_iff.mp hp))
  intro xs hxs
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    have hp := hxs p List.mem_cons_self
    have hstep :
        (match p.2 with
         | .gameRule (.extraTrigger oid ex) d =>
           if oid == source.id && g.durationActive d then 0 + ex else 0
         | _ => 0) = 0 := by
      cases h2 : p.2 with
      | gameRule r d =>
        cases r with
        | extraTrigger oid ex => exact absurd h2 (hp oid ex d)
        | _ => rfl
      | _ => rfl
    rw [hstep]
    exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))

/-- CR 603.2d / CR 702.108a: An attack-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb)`)
contributes `0` extra trigger copies when the triggering event is `GameEvent.spellCast`. -/
theorem extraTriggerCopies_spellCast_attackDoubler_zero (g : Game) (controller caster : PlayerId)
    (source doubler : GameObject) (turn : Nat) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (thisCombatOnly : Bool) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount thisCombatOnly)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.spellCast turn caster eo fromZ cause))
      (matchedPat? := some KeywordAbility.prowessTrigger.pattern) = 0 := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hperms,
    GameEvent.spellCast]
  have h2 := extraTriggerCopies_activeEffects_zero_pr g source hnoEff
  have hadd0 : ∀ (a b : Nat), a = 0 → b = 0 → a + b = 0 := by intro a b ha hb; omega
  refine hadd0 _ _ ?_ h2
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, GameEvent.change]

/-- CR 603.2d / CR 702.108a: A damage-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.dealtDamage ..)) incEmb)`) contributes `0` extra trigger
copies when the triggering event is `GameEvent.spellCast`. -/
theorem extraTriggerCopies_spellCast_damageDoubler_zero (g : Game) (controller caster : PlayerId)
    (source doubler : GameObject) (turn : Nat) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (sc : ObjectFilter) (extra : Nat)
    (combatOnly noncombatOnly : Bool) (minAmt : Nat) (srcPred? : Option ObjectPred) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.spellCast turn caster eo fromZ cause))
      (matchedPat? := some KeywordAbility.prowessTrigger.pattern) = 0 := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hperms,
    GameEvent.spellCast]
  have h2 := extraTriggerCopies_activeEffects_zero_pr g source hnoEff
  have hadd0 : ∀ (a b : Nat), a = 0 → b = 0 → a + b = 0 := by intro a b ha hb; omega
  refine hadd0 _ _ ?_ h2
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, GameEvent.change]

/-- CR 603.2d / CR 702.108a: A cast-trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.castSpell pred)) incEmb)`) whose spell predicate matches
`lkiEventObjectAsGameObject eo` and whose scope matches `source` adds at least `extra` trigger
copies on `GameEvent.spellCast`. -/
theorem extraTriggerCopies_spellCast_castDoubler_adds (g : Game) (controller caster : PlayerId)
    (source doubler : GameObject) (turn : Nat) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra (some (.castSpell pred)) incEmb))])
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject eo) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.spellCast turn caster eo fromZ cause))
      (matchedPat? := some KeywordAbility.prowessTrigger.pattern) ≥ extra := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotEmb, hperms,
    GameEvent.spellCast]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, GameEvent.change, hpred, hscope]

/-- CR 603.2d / CR 702.108a: A cast-or-copy-spell doubler static
(`.trigger (.extraTrigger sc extra (some (.castOrCopySpell pred)) incEmb)`) when `caster = controller`,
`pred` matches `lkiEventObjectAsGameObject eo`, and `sc` matches `source` adds at least `extra`
trigger copies on `GameEvent.spellCast`. -/
theorem extraTriggerCopies_spellCast_castOrCopyDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra (some (.castOrCopySpell pred)) incEmb))])
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject eo) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.spellCast turn controller eo fromZ cause))
      (matchedPat? := some KeywordAbility.prowessTrigger.pattern) ≥ extra := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotEmb, hperms,
    GameEvent.spellCast]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, GameEvent.change, hpred, hscope]

/-- CR 603.2d / CR 702.108a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches the battlefield source
`source` adds at least `extra` extra trigger copies on `GameEvent.spellCast`. -/
theorem extraTriggerCopies_spellCast_unfilteredDoubler_adds (g : Game)
    (controller caster : PlayerId) (source doubler : GameObject) (turn : Nat) (eo : EventObject)
    (fromZ : Zone) (cause : Option EventCause) (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.spellCast turn caster eo fromZ cause))
      (matchedPat? := some KeywordAbility.prowessTrigger.pattern) ≥ extra := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotEmb, hperms,
    GameEvent.spellCast]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, hscope]

/-- CR 603.2d / CR 702.108a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_spellCast_activeEffect_adds (g : Game) (controller caster : PlayerId)
    (source : GameObject) (turn : Nat) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.spellCast turn caster eo fromZ cause))
      (matchedPat? := some KeywordAbility.prowessTrigger.pattern) ≥ extra := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hge :
      g.activeEffects.foldl (fun acc (_, eff) =>
        match eff with
        | .gameRule (.extraTrigger oid ex) d' =>
          if oid == source.id && g.durationActive d' then acc + ex else acc
        | _ => acc) 0 ≥ extra := by
    rw [← Array.foldl_toList]
    have hmem : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈
        g.activeEffects.toList := Array.mem_toList_iff.mpr heff
    have hmono : ∀ (xs : List (EffectId × ContinuousEffect)) (acc : Nat),
        xs.foldl (fun a (_, eff) =>
          match eff with
          | .gameRule (.extraTrigger oid ex) d' =>
            if oid == source.id && g.durationActive d' then a + ex else a
          | _ => a) acc ≥ acc := by
      intro xs
      induction xs with
      | nil => intro acc; exact Nat.le_refl _
      | cons p rest ih =>
        intro acc
        simp only [List.foldl_cons]
        have hstep :
            (match p.2 with
             | .gameRule (.extraTrigger oid ex) d' =>
               if oid == source.id && g.durationActive d' then acc + ex else acc
             | _ => acc) ≥ acc := by
          cases p.2 with
          | gameRule r d' =>
            cases r with
            | extraTrigger oid ex =>
              by_cases hc : (oid == source.id && g.durationActive d') = true
              · simp [hc]
              · simp [hc]
            | _ => exact Nat.le_refl _
          | _ => exact Nat.le_refl _
        exact Nat.le_trans hstep (ih _)
    suffices haux : ∀ (xs : List (EffectId × ContinuousEffect)) (acc : Nat),
        (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ xs →
        xs.foldl (fun a (_, eff) =>
          match eff with
          | .gameRule (.extraTrigger oid ex) d' =>
            if oid == source.id && g.durationActive d' then a + ex else a
          | _ => a) acc ≥ acc + extra by
      have h0 := haux g.activeEffects.toList 0 hmem
      rw [Nat.zero_add] at h0
      exact h0
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons p rest ih =>
      intro acc hy
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hy with rfl | hrest
      · simp only [beq_self_eq_true, hdur, Bool.and_self, ↓reduceIte]
        exact hmono rest (acc + extra)
      · let acc' : Nat :=
          match p.2 with
          | .gameRule (.extraTrigger oid ex) d' =>
            if oid == source.id && g.durationActive d' then acc + ex else acc
          | _ => acc
        have hstep : acc' ≥ acc := by
          dsimp only [acc']
          cases p.2 with
          | gameRule r d' =>
            cases r with
            | extraTrigger oid ex =>
              by_cases hc : (oid == source.id && g.durationActive d') = true
              · simp [hc]
              · simp [hc]
            | _ => exact Nat.le_refl _
          | _ => exact Nat.le_refl _
        have hrec := ih acc' hrest
        exact Nat.le_trans (Nat.add_le_add_right hstep extra) hrec
  exact Nat.le_trans hge (Nat.le_add_left _ _)

/-- CR 800.4d / CR 702.108a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when
all candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_pr (g : Game) (wts : Array WaitingTrigger)
    (hdep : ∀ wt ∈ wts, g.stillInGame wt.controller = false) :
    g.enqueueWaitingTriggers wts = g := by
  unfold enqueueWaitingTriggers
  have hemp : (wts.filter (fun wt => g.stillInGame wt.controller)).isEmpty = true := by
    rw [Array.isEmpty_iff]
    apply Array.ext'
    rw [Array.toList_filter]
    exact List.filter_eq_nil_iff.mpr fun wt hwt => by
      simp [hdep wt (Array.mem_toList_iff.mp hwt)]
  simp [hemp]

/-! ### 7. CR 702.108a–b / CR 113.7a / CR 400.7 / CR 514.2 / CR 611.2a,c / CR 613.4c–d / CR 700.7 / CR 702.26b — Resolution, Layer 7c–7d & Cleanup Expiry -/

private theorem array_singleton_contains_objId_pr (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

/-- CR 702.108a / CR 611.2c / CR 613.4c: `ContinuousEffectSpec.pump oid 1 1` is the exact
object-locked `.layered (.objects #[oid]) (.ptModify 1 1) .untilEndOfTurn` continuous effect. -/
theorem pump_prowess_spec (oid : ObjectId) :
    ContinuousEffectSpec.pump oid 1 1 =
      .layered (.objects #[oid]) (.ptModify 1 1) .untilEndOfTurn := rfl

private theorem resolveLiveObjects_this_live_pr (g : Game) (env : EvalEnv) (sid : ObjectId)
    (src : GameObject)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src) :
    resolveLiveObjects g env .this = #[src] := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith
  change (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .this).filterMap ObjectView.live? = #[src]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps EvalExpr.resolveObjectView? EvalExpr.boardState
  simp [hlki, hlb, hsid, hlive, ObjectView.live?]

private theorem resolveLiveObjects_this_departed_pr (g : Game) (env : EvalEnv) (sid : ObjectId)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hnone : g.findLiveSourceObject? sid = none) :
    resolveLiveObjects g env .this = #[] := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith
  change (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .this).filterMap ObjectView.live? = #[]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps EvalExpr.resolveObjectView? EvalExpr.boardState
  simp only [hlki, hlb, hsid, hnone, Option.getD_none, Array.find?_empty, Option.map_none]
  cases env.lkiOf? sid with
  | some _ => rfl
  | none =>
    cases g.lastKnownBefore? sid with
    | some _ => rfl
    | none =>
      cases env.sourceSnapshot with
      | some _ => rfl
      | none => rfl

/-- CR 702.108a: The instruction body of `prowessTrigger` is
`.installEffect (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const 1) (.const 1)))`. -/
theorem prowessTrigger_body_eq :
    KeywordAbility.prowessTrigger.effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const 1) (.const 1))) := rfl

/-- CR 702.108a / CR 113.7a / CR 611.2a,c / CR 700.7: Resolving `prowessTrigger`'s
`InstallEffectOp` when the source permanent `src` is live and phased in on the battlefield
(`src.isOnBattlefield = true`, with no trigger-LKI override for `sid`) executes `pumpPermanent cur 1 1`
inside a single batch and returns `succeeded = true`—without re-checking whether `src` still has
Prowess or any abilities (CR 113.7a) or is currently a creature (CR 700.7). -/
theorem execInstallEffect_prowess_live (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const 1) (.const 1))) =
      (g.withBatch (some (interpCause g ctx)) (fun g' =>
        match g'.findObject? src.id with
        | some cur => if cur.isOnBattlefield then g'.pumpPermanent cur 1 1 else g'
        | none => g'),
       some { objects := #[src.id], movedCount := 1, succeeded := true }) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[src] :=
    resolveLiveObjects_this_live_pr g (interpEnv g ctx) sid src hEnvLki hEnvLb hEnvSid hlive
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[src] := by
    simp [hbf]
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_this_ne g ctx 1 1 (Or.inl (by omega))]
  dsimp only
  rw [hres, hfilt]
  have hemp : (#[src] : Array GameObject).isEmpty = false := rfl
  have hsz : (#[src] : Array GameObject).size = 1 := rfl
  have hmap : (#[src] : Array GameObject).map (·.id) = #[src.id] := by simp
  rw [hemp, hsz, hmap]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  rfl

/-- CR 400.7 / CR 702.108a: Resolving `prowessTrigger`'s `InstallEffectOp` when the source has
left the battlefield (`g.findLiveSourceObject? sid = none`) installs NO continuous effect
(`activeEffects` unchanged) and logs `"The source is no longer in play"`. -/
theorem execInstallEffect_prowess_departed (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hnone : g.findLiveSourceObject? sid = none) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const 1) (.const 1))) =
      (g.logMsg "The source is no longer in play", none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[] :=
    resolveLiveObjects_this_departed_pr g (interpEnv g ctx) sid hEnvLki hEnvLb hEnvSid hnone
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_this_ne g ctx 1 1 (Or.inl (by omega))]
  simp [hres]

/-- CR 400.7 / CR 702.26b / CR 702.108a: Resolving `prowessTrigger`'s `InstallEffectOp` when the
source is no longer phased in on the battlefield (`src.isOnBattlefield = false`, covering both
non-battlefield zones per CR 400.7 and phased-out permanents per CR 702.26b) installs NO
continuous effect and logs `"The source is no longer in play"`. -/
theorem execInstallEffect_prowess_not_on_battlefield (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hnotBf : src.isOnBattlefield = false) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this (.modifyPT (.const 1) (.const 1))) =
      (g.logMsg "The source is no longer in play", none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[src] :=
    resolveLiveObjects_this_live_pr g (interpEnv g ctx) sid src hEnvLki hEnvLb hEnvSid hlive
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_this_ne g ctx 1 1 (Or.inl (by omega))]
  simp [hres, hnotBf]

/-- CR 702.108a / CR 611.2a / CR 613.4c: `Game.pumpPermanent o 1 1` creates
`ContinuousEffectSpec.pump o.id 1 1` and logs the `+1/+1 until end of turn` message. -/
theorem pumpPermanent_prowess_eq (g : Game) (o : GameObject) :
    g.pumpPermanent o 1 1 =
      let g1 := g.createEffect (.pump o.id 1 1)
      g1.logMsg s!"{g1.name o} gets {signedStat 1}/{signedStat 1} until end of turn" := by
  unfold pumpPermanent
  simp [toString]

/-- CR 702.108a / CR 611.2a: Applying `ContinuousEffectEvent.created eid (.pump oid 1 1)` pushes
`(eid, .pump oid 1 1)` onto `g.activeEffects`. -/
theorem applyContinuousEffectEvent_created_prowessPump (g : Game) (eid : EffectId) (oid : ObjectId) :
    (g.applyContinuousEffectEvent (.created eid (.pump oid 1 1))).activeEffects =
      g.activeEffects.push (eid, .pump oid 1 1) := rfl

/-- CR 611.2c / CR 702.108a: An `.objects #[oid]` continuous effect scope matches `o` iff
`oid == o.id` (independent of controller, creature type, keywords, or phasing lock). -/
theorem scopeMatches_objects_singleton_pr (g : Game) (oid : ObjectId) (o : GameObject)
    (eid? : Option EffectId := none) (dur? : Option EffectDuration := none) :
    g.scopeMatches (.objects #[oid]) o eid? dur? = (oid == o.id) := by
  unfold scopeMatches
  exact array_singleton_contains_objId_pr oid o.id

/-- CR 611.2a / CR 702.108a: `EffectDuration.untilEndOfTurn` is always active while present in
`g.activeEffects`. -/
theorem durationActive_untilEndOfTurn_pr (g : Game) :
    g.durationActive .untilEndOfTurn = true := rfl

private def layerSummaryStepPr (ls : LayerSummary) (s : ContinuousEffectSpec) : LayerSummary :=
  match s with
  | .layered sc eff _ =>
    match eff with
    | .copy _ => { ls with hasCopy := true }
    | .control _ => { ls with hasControl := true }
    | .text _ => { ls with hasText := true }
    | .setName _ => { ls with hasSetName := true }
    | .types mode _ subs _ _ remSubs _ _ _ =>
      let isBasicSet :=
        mode == .set &&
          let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
          !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
      { ls with hasType := true, hasBasicLandSet := ls.hasBasicLandSet || isBasicSet }
    | .colors .. => { ls with hasColor := true }
    | .abilities add rem =>
      let hasGrantStat := !add.staticAbilities.isEmpty
      let isRemAll := rem == .all
      let hasStat := isRemAll || hasGrantStat
      let hasBasic := add.staticAbilities.any (staticIsBasicLandSet 3)
      let isCw := match sc with | .creaturesWithout _ => true | _ => false
      { ls with
        hasAbilities := true
        hasAbilityRemovalAll := ls.hasAbilityRemovalAll || isRemAll
        hasStaticAbilities := ls.hasStaticAbilities || hasStat
        hasGrantedStaticAbilities := ls.hasGrantedStaticAbilities || hasGrantStat
        hasCwAbilities := ls.hasCwAbilities || isCw
        hasIronFist := ls.hasIronFist || add.ironFistTapGrants > 0
        hasBasicLandSet := ls.hasBasicLandSet || hasBasic }
    | .ptSet .. | .powerSet _ | .toughnessSet _ | .ptCda .cardsInHandPower =>
      { ls with hasPtSet := true }
    | .ptModify .. | .ptCda .pumpPerArtifact =>
      { ls with hasPtModify := true }
    | .ptSwitch =>
      { ls with hasPtSwitch := true }
  | .permission _ (.colorlessGrant ..) _ =>
    { ls with hasColorlessGrant := true }
  | .gameRule (.cantHaveKeywords _ _ kws) _ =>
    if !kws.isEmpty then { ls with hasCantHaveKeywords := true } else ls
  | _ => ls

private theorem forIn_array_foldl_id_pr {α β : Type} (xs : Array α) (init : β) (f : β → α → β) :
    (forIn xs init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (xs.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_pr xs.toList init f

private theorem layerSummary_eq_foldl_pr (g : Game) :
    g.layerSummary =
      g.activeEffects.foldl (fun ls (_, s) => layerSummaryStepPr ls s) {} := by
  unfold Game.layerSummary
  by_cases hemp : g.activeEffects.isEmpty = true
  · have hnil : g.activeEffects = #[] := Array.isEmpty_iff.mp hemp
    simp [hnil]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hf : (forIn g.activeEffects ({} : LayerSummary)
        (fun p ls => pure (ForInStep.yield (layerSummaryStepPr ls p.2))) : Id LayerSummary) =
        pure (g.activeEffects.foldl (fun ls (_, s) => layerSummaryStepPr ls s) {}) :=
      forIn_array_foldl_id_pr g.activeEffects {} (fun ls p => layerSummaryStepPr ls p.2)
    have hbody :
        ∀ (p : EffectId × ContinuousEffectSpec) (ls : LayerSummary),
          (match p with
           | (_, s) =>
             match s with
             | .layered sc eff _ =>
               match eff with
               | .copy _ => pure (ForInStep.yield { ls with hasCopy := true })
               | .control _ => pure (ForInStep.yield { ls with hasControl := true })
               | .text _ => pure (ForInStep.yield { ls with hasText := true })
               | .setName _ => pure (ForInStep.yield { ls with hasSetName := true })
               | .types mode _ subs _ _ remSubs _ _ _ =>
                 let isBasicSet :=
                   mode == .set &&
                     let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
                     !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
                 pure (ForInStep.yield { ls with hasType := true, hasBasicLandSet := ls.hasBasicLandSet || isBasicSet })
               | .colors .. => pure (ForInStep.yield { ls with hasColor := true })
               | .abilities add rem =>
                 let hasGrantStat := !add.staticAbilities.isEmpty
                 let isRemAll := rem == .all
                 let hasStat := isRemAll || hasGrantStat
                 let hasBasic := add.staticAbilities.any (staticIsBasicLandSet 3)
                 let isCw := match sc with | .creaturesWithout _ => true | _ => false
                 pure (ForInStep.yield { ls with
                   hasAbilities := true
                   hasAbilityRemovalAll := ls.hasAbilityRemovalAll || isRemAll
                   hasStaticAbilities := ls.hasStaticAbilities || hasStat
                   hasGrantedStaticAbilities := ls.hasGrantedStaticAbilities || hasGrantStat
                   hasCwAbilities := ls.hasCwAbilities || isCw
                   hasIronFist := ls.hasIronFist || add.ironFistTapGrants > 0
                   hasBasicLandSet := ls.hasBasicLandSet || hasBasic })
               | .ptSet .. | .powerSet _ | .toughnessSet _ | .ptCda .cardsInHandPower =>
                 pure (ForInStep.yield { ls with hasPtSet := true })
               | .ptModify .. | .ptCda .pumpPerArtifact =>
                 pure (ForInStep.yield { ls with hasPtModify := true })
               | .ptSwitch =>
                 pure (ForInStep.yield { ls with hasPtSwitch := true })
             | .permission _ (.colorlessGrant ..) _ =>
               pure (ForInStep.yield { ls with hasColorlessGrant := true })
             | .gameRule (.cantHaveKeywords _ _ kws) _ =>
               if !kws.isEmpty then pure (ForInStep.yield { ls with hasCantHaveKeywords := true })
               else pure (ForInStep.yield ls)
             | _ => pure (ForInStep.yield ls) : Id _) =
          pure (ForInStep.yield (layerSummaryStepPr ls p.2)) := by
      rintro ⟨_, s⟩ ls
      cases s with
      | layered sc eff d =>
        cases eff with
        | ptCda c => cases c <;> rfl
        | _ => rfl
      | permission _ pr _ =>
        cases pr <;> rfl
      | gameRule gr _ =>
        cases gr with
        | cantHaveKeywords _ _ kws =>
          dsimp only [layerSummaryStepPr]
          split <;> rfl
        | _ => rfl
      | _ => rfl
    dsimp only [Id.run, bind, pure] at hf ⊢
    rw [← hf]
    congr 1
    funext p ls
    exact hbody p ls

/-- CR 702.108a / CR 613.4c: Pushing a Prowess pump `(eid, .pump oid 1 1)` onto `activeEffects`
sets `hasPtModify = true` while preserving every other `LayerSummary` flag. -/
theorem layerSummary_push_prowessPump (g : Game) (eid : EffectId) (oid : ObjectId) :
    ({ g with activeEffects := g.activeEffects.push (eid, .pump oid 1 1) }).layerSummary =
      { g.layerSummary with hasPtModify := true } := by
  rw [layerSummary_eq_foldl_pr, layerSummary_eq_foldl_pr, Array.foldl_push]
  rfl

private theorem layerSummaryStepPr_hasPtModify_mono (ls : LayerSummary) (s : ContinuousEffectSpec)
    (h : ls.hasPtModify = true) :
    (layerSummaryStepPr ls s).hasPtModify = true := by
  cases s with
  | layered _ eff _ =>
    cases eff with
    | ptCda c => cases c <;> simp [layerSummaryStepPr, h]
    | _ => simp [layerSummaryStepPr, h]
  | permission _ pr _ => cases pr <;> simp [layerSummaryStepPr, h]
  | gameRule gr _ =>
    cases gr with
    | cantHaveKeywords _ _ _ => dsimp only [layerSummaryStepPr]; split <;> simp [h]
    | _ => simp [layerSummaryStepPr, h]
  | _ => simp [layerSummaryStepPr, h]

private theorem layerSummary_hasPtModify_of_mem_prowessPump (g : Game) (eid : EffectId)
    (oid : ObjectId) (hmem : (eid, ContinuousEffectSpec.pump oid 1 1) ∈ g.activeEffects) :
    g.layerSummary.hasPtModify = true := by
  rw [layerSummary_eq_foldl_pr, ← Array.foldl_toList]
  have hmemL := Array.mem_toList_iff.mpr hmem
  suffices ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      (eid, ContinuousEffectSpec.pump oid 1 1) ∈ xs →
      (xs.foldl (fun acc (_, s) => layerSummaryStepPr acc s) ls).hasPtModify = true from
    this g.activeEffects.toList {} hmemL
  have hkeep : ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      ls.hasPtModify = true →
      (xs.foldl (fun acc (_, s) => layerSummaryStepPr acc s) ls).hasPtModify = true := by
    intro xs
    induction xs with
    | nil => intro ls h; exact h
    | cons p rest ih =>
      intro ls h
      simp only [List.foldl_cons]
      exact ih _ (layerSummaryStepPr_hasPtModify_mono ls p.2 h)
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    intro ls h
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact hkeep rest _ rfl
    · exact ih _ hrest

/-- CR 702.108a / CR 613.4c: A single active Prowess pump `(eid, .pump o.id 1 1)` on a non-LKI
object `o` contributes exactly `(+1, +1)` in `Game.pumpOf`. -/
theorem pumpOf_singleton_prowess_self (g : Game) (eid : EffectId) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = #[(eid, .pump o.id 1 1)]) :
    g.pumpOf o = (1, 1) := by
  have hpt : g.layerSummary.hasPtModify = true :=
    layerSummary_hasPtModify_of_mem_prowessPump g eid o.id (by simp [heff])
  unfold pumpOf
  simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
  rw [← Array.foldl_toList]
  simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_pr, durationActive_untilEndOfTurn_pr]

/-- CR 702.108a / CR 611.2c / CR 613.4c: A Prowess pump `(eid, .pump oid 1 1)` on `oid` does NOT
affect any other object `o` with `oid ≠ o.id` (`pumpOf o = (0, 0)`). -/
theorem pumpOf_singleton_prowess_other (g : Game) (eid : EffectId) (oid : ObjectId)
    (o : GameObject) (hne : oid ≠ o.id)
    (heff : g.activeEffects = #[(eid, .pump oid 1 1)]) :
    g.pumpOf o = (0, 0) := by
  unfold pumpOf
  by_cases hskip : (o.isLkiSnapshot || !g.layerSummary.hasPtModify) = true
  · simp [hskip]
  · simp only [hskip, heff]
    rw [← Array.foldl_toList]
    simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_pr,
      durationActive_untilEndOfTurn_pr, beq_false_of_ne hne]

/-- CR 702.108b / CR 613.4c: Multiple resolved Prowess triggers `es` on `oid` (whether from
multiple cumulative instances of Prowess on one noncreature spell or from multiple noncreature
spells cast in the same turn) stack additively in Layer 7c: `pumpOf o` equals
`(Int.ofNat es.size, Int.ofNat es.size)` when `oid = o.id` and `(0, 0)` when `oid ≠ o.id`. -/
theorem pumpOf_prowess_multi (g : Game) (oid : ObjectId) (o : GameObject)
    (es : Array EffectId) (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = es.map fun eid => (eid, .pump oid 1 1)) :
    g.pumpOf o =
      if oid == o.id then (Int.ofNat es.size, Int.ofNat es.size) else (0, 0) := by
  by_cases hemp : es.isEmpty = true
  · have hnil : es = #[] := Array.isEmpty_iff.mp hemp
    have hact : g.activeEffects = #[] := by simp [heff, hnil]
    have hnoPt : g.layerSummary.hasPtModify = false := by
      rw [layerSummary_eq_foldl_pr, hact]; rfl
    unfold pumpOf
    simp [hnotLki, hnoPt, hnil]
  · have hne : es.size > 0 := by
      cases hsz : es.size with
      | zero => exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hsz) hemp
      | succ _ => exact Nat.zero_lt_succ _
    have hmem0 : (es[0], ContinuousEffectSpec.pump oid 1 1) ∈ g.activeEffects := by
      rw [heff]
      exact Array.mem_map.mpr ⟨es[0], Array.getElem_mem hne, rfl⟩
    have hpt : g.layerSummary.hasPtModify = true :=
      layerSummary_hasPtModify_of_mem_prowessPump g es[0] oid hmem0
    unfold pumpOf
    simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
    rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
    suffices ∀ (xs : List EffectId) (ap atg : Int),
        xs.foldl (fun (acc : Int × Int) (eid : EffectId) =>
          if g.scopeMatches (.objects #[oid]) o (eid? := some eid) (dur? := some .untilEndOfTurn) &&
              g.durationActive .untilEndOfTurn then
            (acc.1 + 1, acc.2 + 1)
          else acc) (ap, atg) =
        if oid == o.id then
          (ap + Int.ofNat xs.length, atg + Int.ofNat xs.length)
        else (ap, atg) by
      have h := this es.toList 0 0
      simpa [ContinuousEffectSpec.pump] using h
    intro xs
    induction xs with
    | nil =>
      intro ap atg
      split <;> simp
    | cons eid rest ih =>
      intro ap atg
      rw [List.foldl_cons, List.length_cons]
      have hstep :
          (if g.scopeMatches (.objects #[oid]) o (eid? := some eid) (dur? := some .untilEndOfTurn) &&
              g.durationActive .untilEndOfTurn then
            (ap + 1, atg + 1)
           else (ap, atg)) =
          if oid == o.id then (ap + 1, atg + 1) else (ap, atg) := by
        simp [scopeMatches_objects_singleton_pr, durationActive_untilEndOfTurn_pr]
      rw [hstep]
      cases hEq : (oid == o.id) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih ap atg
        simpa [hEq] using hrec
      | true =>
        simp only [↓reduceIte]
        have hrec := ih (ap + 1) (atg + 1)
        simp only [hEq, ↓reduceIte] at hrec
        rw [hrec]
        have hadd : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := Int.natCast_add rest.length 1
        rw [hadd]
        congr 1 <;> omega

private def isEotObjectPtOrSwitchEffectPr : ContinuousEffectSpec → Bool
  | .layered (.objects _) (.ptModify _ _) .untilEndOfTurn => true
  | .layered (.objects _) .ptSwitch .untilEndOfTurn => true
  | _ => false

/-- CR 702.108a–b / CR 613.4c: Pushing an additional Prowess pump `(eid, .pump oid 1 1)` onto any
state whose existing `activeEffects` are `.objects`-scoped `.untilEndOfTurn` P/T modification or
P/T switch effects adds `(+1, +1)` to `pumpOf o` iff `oid = o.id`, and leaves `pumpOf o` unchanged
otherwise. -/
theorem pumpOf_push_prowess_of_ptOrSwitch (g : Game) (eid : EffectId) (oid : ObjectId)
    (o : GameObject) (hnotLki : o.isLkiSnapshot = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectPr p.2 = true) :
    let g' := { g with activeEffects := g.activeEffects.push (eid, .pump oid 1 1) }
    g'.pumpOf o =
      if oid == o.id then ((g.pumpOf o).1 + 1, (g.pumpOf o).2 + 1) else g.pumpOf o := by
  dsimp only
  let g' : Game := { g with activeEffects := g.activeEffects.push (eid, .pump oid 1 1) }
  have hpt' : g'.layerSummary.hasPtModify = true := by
    change ({ g with activeEffects := g.activeEffects.push (eid, .pump oid 1 1) }).layerSummary.hasPtModify = true
    rw [layerSummary_push_prowessPump]
  have hstepEq : ∀ (acc : Int × Int) (p : EffectId × ContinuousEffectSpec),
      p ∈ g.activeEffects →
      (match p.2 with
       | .layered scope (.ptModify pw tg) d =>
         let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
         if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
             g'.durationActive d then
           (acc.1 + pw, acc.2 + tg)
         else acc
       | _ => acc) =
      (match p.2 with
       | .layered scope (.ptModify pw tg) d =>
         let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
         if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
             g.durationActive d then
           (acc.1 + pw, acc.2 + tg)
         else acc
       | _ => acc) := by
    intro acc p hp
    have hok := honly p hp
    cases h2 : p.2 with
    | layered sc eff d =>
      cases sc with
      | objects ids =>
        cases eff with
        | ptModify pw tg =>
          cases d with
          | untilEndOfTurn =>
            simp [scopeMatches, durationActive_untilEndOfTurn_pr]
          | _ => simp [h2, isEotObjectPtOrSwitchEffectPr] at hok
        | ptSwitch => rfl
        | _ => simp [h2, isEotObjectPtOrSwitchEffectPr] at hok
      | _ => simp [h2, isEotObjectPtOrSwitchEffectPr] at hok
    | _ => simp [h2, isEotObjectPtOrSwitchEffectPr] at hok
  have hfoldEq :
      g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
        match p.2 with
        | .layered scope (.ptModify pw tg) d =>
          let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
          if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
              g'.durationActive d then
            (acc.1 + pw, acc.2 + tg)
          else acc
        | _ => acc) (0, 0) = g.pumpOf o := by
    have hfoldSame :
        g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
          match p.2 with
          | .layered scope (.ptModify pw tg) d =>
            let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
            if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                g'.durationActive d then
              (acc.1 + pw, acc.2 + tg)
            else acc
          | _ => acc) (0, 0) =
        g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
          match p.2 with
          | .layered scope (.ptModify pw tg) d =>
            let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
            if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                g.durationActive d then
              (acc.1 + pw, acc.2 + tg)
            else acc
          | _ => acc) (0, 0) := by
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (acc : Int × Int),
          (∀ p ∈ xs, p ∈ g.activeEffects) →
          xs.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
            match p.2 with
            | .layered scope (.ptModify pw tg) d =>
              let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
              if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                  g'.durationActive d then
                (acc.1 + pw, acc.2 + tg)
              else acc
            | _ => acc) acc =
          xs.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
            match p.2 with
            | .layered scope (.ptModify pw tg) d =>
              let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
              if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                  g.durationActive d then
                (acc.1 + pw, acc.2 + tg)
              else acc
            | _ => acc) acc by
        exact this g.activeEffects.toList (0, 0) (fun p hp => Array.mem_toList_iff.mp hp)
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons p rest ih =>
        intro acc hxs
        simp only [List.foldl_cons]
        rw [hstepEq acc p (hxs p List.mem_cons_self)]
        exact ih _ (fun q hq => hxs q (List.mem_cons_of_mem p hq))
    rw [hfoldSame]
    by_cases hpt : g.layerSummary.hasPtModify = true
    · unfold pumpOf
      simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have hnoPt : ∀ p ∈ g.activeEffects, ∀ sc pw tg d, p.2 ≠ .layered sc (.ptModify pw tg) d := by
        intro p hp sc pw tg d hEq
        have hhas : g.layerSummary.hasPtModify = true := by
          rw [layerSummary_eq_foldl_pr, ← Array.foldl_toList]
          have hmemL := Array.mem_toList_iff.mpr hp
          suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              p ∈ xs →
              (xs.foldl (fun acc (_, s) => layerSummaryStepPr acc s) ls).hasPtModify = true from
            this g.activeEffects.toList {} hmemL
          have hkeep : ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              ls.hasPtModify = true →
              (xs.foldl (fun acc (_, s) => layerSummaryStepPr acc s) ls).hasPtModify = true := by
            intro xs
            induction xs with
            | nil => intro _ h; exact h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              exact ih _ (layerSummaryStepPr_hasPtModify_mono ls q.2 h)
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons q rest ih =>
            intro ls h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | hrest
            · exact hkeep rest _ (by simp [hEq, layerSummaryStepPr])
            · exact ih _ hrest
        exact hpt hhas
      have hzero :
          g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
            match p.2 with
            | .layered scope (.ptModify pw tg) d =>
              let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
              if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                  g.durationActive d then
                (acc.1 + pw, acc.2 + tg)
              else acc
            | _ => acc) (0, 0) = (0, 0) := by
        rw [← Array.foldl_toList]
        suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
            (∀ p ∈ xs, ∀ sc pw tg d, p.2 ≠ .layered sc (.ptModify pw tg) d) →
            xs.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
              match p.2 with
              | .layered scope (.ptModify pw tg) d =>
                let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
                if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                    g.durationActive d then
                  (acc.1 + pw, acc.2 + tg)
                else acc
              | _ => acc) (0, 0) = (0, 0) by
          exact this g.activeEffects.toList (fun p hp => hnoPt p (Array.mem_toList_iff.mp hp))
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons p rest ih =>
          intro hxs
          simp only [List.foldl_cons]
          have hstep :
              (match p.2 with
               | .layered scope (.ptModify pw tg) d =>
                 let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
                 if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                     g.durationActive d then
                   (0 + pw, 0 + tg)
                 else (0, 0)
               | _ => (0, 0)) = (0, 0) := by
            cases h2 : p.2 with
            | layered sc eff d =>
              cases eff with
              | ptModify pw tg => exact absurd h2 (hxs p List.mem_cons_self sc pw tg d)
              | _ => rfl
            | _ => rfl
          rw [hstep]
          exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
      rw [hzero]
      unfold pumpOf
      simp [hnotLki, hpt]
  change g'.pumpOf o = _
  conv => lhs; unfold pumpOf
  simp only [hnotLki, hpt', Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  change (g.activeEffects.push (eid, .pump oid 1 1)).foldl
      (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
        match p.2 with
        | .layered scope (.ptModify pw tg) d =>
          let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
          if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
              g'.durationActive d then
            (acc.1 + pw, acc.2 + tg)
          else acc
        | _ => acc) (0, 0) = _
  rw [Array.foldl_push, hfoldEq]
  simp only [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_pr,
    durationActive_untilEndOfTurn_pr, Bool.not_false, Bool.true_and, Bool.and_true]

private theorem mem_battlefieldAndEmblems_of_mem_battlefield_pr (g : Game) (src : GameObject)
    (hbf : src ∈ g.battlefield) : src ∈ g.battlefieldAndEmblems := by
  unfold Game.battlefieldAndEmblems
  by_cases hemp : (g.zoneObjects .command).isEmpty = true
  · simp [hemp, hbf]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    suffices ∀ (xs : List GameObject) (acc : Array GameObject),
        src ∈ acc →
        src ∈ xs.foldl (fun acc o => if (g.baseCard o).types.isEmpty then acc.push o else acc) acc from
      this (g.zoneObjects .command).toList g.battlefield hbf
    intro xs
    induction xs with
    | nil => intro _ h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · exact Array.mem_push.mpr (Or.inl hacc)
      · exact hacc

private theorem mem_battlefieldAndEmblems_of_mem_command_emblem_pr (g : Game) (src : GameObject)
    (hcmd : src ∈ g.zoneObjects .command) (hemb : (g.baseCard src).types.isEmpty = true) :
    src ∈ g.battlefieldAndEmblems := by
  unfold Game.battlefieldAndEmblems
  have hne : (g.zoneObjects .command).isEmpty = false := by
    by_cases hemp : (g.zoneObjects .command).isEmpty = true
    · rw [Array.isEmpty_iff.mp hemp] at hcmd
      simp at hcmd
    · exact Bool.eq_false_iff.mpr hemp
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList]
  have hkeep : ∀ (xs : List GameObject) (acc : Array GameObject),
      src ∈ acc →
      src ∈ xs.foldl (fun acc o => if (g.baseCard o).types.isEmpty then acc.push o else acc) acc := by
    intro xs
    induction xs with
    | nil => intro _ h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · exact Array.mem_push.mpr (Or.inl hacc)
      · exact hacc
  suffices ∀ (xs : List GameObject) (acc : Array GameObject),
      src ∈ xs →
      src ∈ xs.foldl (fun acc o => if (g.baseCard o).types.isEmpty then acc.push o else acc) acc from
    this (g.zoneObjects .command).toList g.battlefield (Array.mem_toList_iff.mpr hcmd)
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    intro acc hmem
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp only [hemb, ↓reduceIte]
      exact hkeep rest _ (Array.mem_push_self)
    · exact ih _ hrest

private theorem zoneKind_beq_command_iff_pr (zk : ZoneKind) :
    (zk == ZoneKind.command) = true ↔ zk = .command := by
  cases zk <;> decide

private theorem zone_eq_command_of_mem_zoneObjects_command_pr (g : Game) (src : GameObject)
    (hsrc : src ∈ g.zoneObjects .command) : src.zone = .command := by
  have hkind : src.zone.kind = .command := by
    dsimp only [Game.zoneObjects] at hsrc
    split at hsrc
    · split at hsrc
      · rcases Array.mem_filterMap.mp hsrc with ⟨id, _, hmap⟩
        split at hmap
        · split at hmap
          next hk =>
            cases Option.some.inj hmap
            exact (zoneKind_beq_command_iff_pr _).mp hk
          next => cases hmap
        · cases hmap
      · exact (zoneKind_beq_command_iff_pr _).mp (Array.mem_filter.mp hsrc).2
    · exact (zoneKind_beq_command_iff_pr _).mp (Array.mem_filter.mp hsrc).2
  cases hz : src.zone <;> simp [hz, Zone.kind] at hkind ⊢

/-- CR 702.108a–b / CR 613.4a–d: End-to-end Layer 7c + Layer 7d P/T evaluation for a clean face-up
non-LKI permanent `o` (no copy effects, no printed P/T CDA, no Layer 7b base-setting effects, and
no battlefield/emblem static P/T modifiers) under any combination of object-locked until-end-of-turn
Prowess pumps and `switchCnt` Layer 7d `.ptSwitch` effects on `o.id`:
- Layer 7c adds `g.pumpOf o` (each Prowess trigger adding `+1/+1`) BEFORE Layer 7d switches P/T.
- When `switchCnt % 2 = 0` (including no switches), `g.power o = baseP + (g.pumpOf o).1 + cN` and
  `g.toughness o = baseT + (g.pumpOf o).2 + (cN - m01)`.
- When `switchCnt % 2 = 1` (odd Layer 7d P/T switch), power and toughness swap AFTER Layer 7c's
  `+1/+1` bonus (CR 613.4c before CR 613.4d). -/
theorem snapshotPT_prowess_layer7c_7d (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0))
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectPr p.2 = true) :
    let baseP := o.printed.powerValue.getD 0
    let baseT := o.printed.toughnessValue.getD 0
    let cN : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
    let m01 : Int := (o.status.counters.count .minusZeroMinusOne : Int)
    let preP := baseP + (g.pumpOf o).1 + cN
    let preT := baseT + (g.pumpOf o).2 + (cN - m01)
    let switchCnt :=
      g.activeEffects.foldl (fun cnt (_, s) =>
        match s with
        | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
          if ids.contains o.id then cnt + 1 else cnt
        | _ => cnt) 0
    g.snapshotPT o = (if switchCnt % 2 == 1 then (preT, preP) else (preP, preT)) ∧
    g.power o = (if switchCnt % 2 == 1 then preT else preP) ∧
    g.toughness o = (if switchCnt % 2 == 1 then preP else preT) := by
  have hnoPeerBase : ∀ (pred : StaticAbility → Bool),
      g.hasPeerOrEmblemStaticLayer6 o pred (some false) = false := by
    intro pred
    unfold Game.hasPeerOrEmblemStaticLayer6
    by_cases hst : isStackAbilityObj o = true
    · simp [hst]
    · simp only [hst, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
      have hbf : g.battlefield.any (fun src =>
          !src.status.faceDown &&
            (!src.printed.staticAbilities.isEmpty &&
              src.printed.staticAbilities.any (staticMayAffectTargetLayer6 src o pred))) = false := by
        rw [← Array.any_toList]
        simp only [List.any_eq_false]
        intro src hsrc
        have hmem := mem_battlefieldAndEmblems_of_mem_battlefield_pr g src (Array.mem_toList_iff.mp hsrc)
        have ⟨hpr, _, _⟩ := hnoBfStatic src hmem
        simp [hpr]
      have hcmd : (g.zoneObjects .command).any (fun src =>
          !src.printed.staticAbilities.isEmpty &&
            src.printed.types.isEmpty &&
            src.printed.staticAbilities.any fun ab =>
              if o.isOnBattlefield then
                pred ab || staticTransitivelyGrants pred 3 ab
              else
                (staticMayAffectZone o.zone.kind ab && pred ab) ||
                  staticTransitivelyGrants (fun s => staticMayAffectZone o.zone.kind s && pred s) 3 ab) = false := by
        rw [← Array.any_toList]
        simp only [List.any_eq_false]
        intro src hsrc
        by_cases hty : src.printed.types.isEmpty = true
        · have hsrcCmd : src ∈ g.zoneObjects .command := Array.mem_toList_iff.mp hsrc
          have hbcSrc : (g.baseCard src).types.isEmpty = true := by
            unfold Game.baseCard Game.copiableValues Game.unmaskedCopiableValues Game.isFaceDownMasked
            have hz := zone_eq_command_of_mem_zoneObjects_command_pr g src hsrcCmd
            have hnotFd : (src.status.faceDown && (src.zone == .battlefield || src.zone == .stack)) = false := by
              rw [hz]
              cases src.status.faceDown <;> rfl
            simp only [hnotFd, Bool.false_eq_true, ↓reduceIte]
            cases src.isLkiSnapshot <;> simp [hnoCopy, hty]
          have hmem := mem_battlefieldAndEmblems_of_mem_command_emblem_pr g src hsrcCmd hbcSrc
          have ⟨hpr, _, _⟩ := hnoBfStatic src hmem
          simp [hpr]
        · simp [hty]
      have hor0 : ∀ (a b : Bool), a = false → b = false → (a || b) = false := by
        intro a b ha hb; simp [ha, hb]
      exact hor0 _ _ hbf hcmd
  have hart : g.artifactCountPump o = (0, 0) := by
    unfold artifactCountPump
    by_cases hskip : (!o.isOnBattlefield || o.isLkiSnapshot || !g.layerSummary.hasPtModify) = true
    · simp [hskip]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      have hmult : g.activeEffects.foldl (fun cnt x =>
          match x.2 with
          | .layered sc (.ptCda .pumpPerArtifact) d =>
            if g.scopeMatches sc o (eid? := some x.1) (dur? := some d) && g.durationActive d then
              cnt + 1
            else cnt
          | _ => cnt) 0 = 0 := by
        rw [← Array.foldl_toList]
        suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
            (∀ p ∈ xs, isEotObjectPtOrSwitchEffectPr p.2 = true) →
            xs.foldl (fun cnt x =>
              match x.2 with
              | .layered sc (.ptCda .pumpPerArtifact) d =>
                if g.scopeMatches sc o (eid? := some x.1) (dur? := some d) && g.durationActive d then
                  cnt + 1
                else cnt
              | _ => cnt) 0 = 0 by
          exact this g.activeEffects.toList (fun p hp => honly p (Array.mem_toList_iff.mp hp))
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons p rest ih =>
          intro hxs
          simp only [List.foldl_cons]
          have hok := hxs p List.mem_cons_self
          have hstep :
              (match p.2 with
               | .layered sc (.ptCda .pumpPerArtifact) d =>
                 if g.scopeMatches sc o (eid? := some p.1) (dur? := some d) && g.durationActive d then
                   0 + 1
                 else 0
               | _ => 0) = 0 := by
            cases h2 : p.2 with
            | layered sc eff d =>
              cases eff with
              | ptCda _ => simp [h2, isEotObjectPtOrSwitchEffectPr] at hok
              | _ => rfl
            | _ => rfl
          rw [hstep]
          exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
      have hite : ∀ (k : Nat) (b : Int × Int), k = 0 →
          (if (k == 0) = true then ((0 : Int), (0 : Int)) else b) = (0, 0) := by
        intro k b hk; subst hk; rfl
      exact hite _ _ hmult
  have huntilTurn : g.activeEffects.foldl (fun acc (eid, s) =>
      match s with
      | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
        if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
          addStats acc (pw, tg)
        else acc
      | _ => acc) (0, 0) = (0, 0) := by
    rw [← Array.foldl_toList]
    suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
        (∀ p ∈ xs, isEotObjectPtOrSwitchEffectPr p.2 = true) →
        xs.foldl (fun acc (eid, s) =>
          match s with
          | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
            if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
              addStats acc (pw, tg)
            else acc
          | _ => acc) (0, 0) = (0, 0) by
      exact this g.activeEffects.toList (fun p hp => honly p (Array.mem_toList_iff.mp hp))
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hxs
      simp only [List.foldl_cons]
      have hok := hxs p List.mem_cons_self
      have hstep :
          (match p.2 with
           | .layered scope (.ptModify pw tg) (.untilNextTurnOf q) =>
             if g.scopeMatches scope o (eid? := some p.1) (dur? := some (.untilNextTurnOf q)) then
               addStats (0, 0) (pw, tg)
             else (0, 0)
           | _ => (0, 0)) = (0, 0) := by
        cases h2 : p.2 with
        | layered sc eff d =>
          cases eff with
          | ptModify _ _ =>
            cases d with
            | untilNextTurnOf _ => simp [h2, isEotObjectPtOrSwitchEffectPr] at hok
            | _ => rfl
          | _ => rfl
        | _ => rfl
      rw [hstep]
      exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
  have hswitchEq :
      (if !g.layerSummary.hasPtSwitch then 0
       else
         g.activeEffects.foldl (fun cnt (eid, s) =>
           match s with
           | .layered scope .ptSwitch d =>
             if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
               cnt + 1
             else cnt
           | _ => cnt) 0) =
      g.activeEffects.foldl (fun cnt (_, s) =>
        match s with
        | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
          if ids.contains o.id then cnt + 1 else cnt
        | _ => cnt) 0 := by
    have hfoldSame :
        g.activeEffects.foldl (fun cnt (eid, s) =>
          match s with
          | .layered scope .ptSwitch d =>
            if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
              cnt + 1
            else cnt
          | _ => cnt) 0 =
        g.activeEffects.foldl (fun cnt (_, s) =>
          match s with
          | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
            if ids.contains o.id then cnt + 1 else cnt
          | _ => cnt) 0 := by
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (acc : Nat),
          (∀ p ∈ xs, isEotObjectPtOrSwitchEffectPr p.2 = true) →
          xs.foldl (fun cnt (eid, s) =>
            match s with
            | .layered scope .ptSwitch d =>
              if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
                cnt + 1
              else cnt
            | _ => cnt) acc =
          xs.foldl (fun cnt (_, s) =>
            match s with
            | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
              if ids.contains o.id then cnt + 1 else cnt
            | _ => cnt) acc by
        exact this g.activeEffects.toList 0 (fun p hp => honly p (Array.mem_toList_iff.mp hp))
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons p rest ih =>
        intro acc hxs
        simp only [List.foldl_cons]
        have hok := hxs p List.mem_cons_self
        have hstep :
            (match p.2 with
             | .layered scope .ptSwitch d =>
               if g.scopeMatches scope o (eid? := some p.1) (dur? := some d) && g.durationActive d then
                 acc + 1
               else acc
             | _ => acc) =
            (match p.2 with
             | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
               if ids.contains o.id then acc + 1 else acc
             | _ => acc) := by
          cases h2 : p.2 with
          | layered sc eff d =>
            cases eff with
            | ptSwitch =>
              cases sc with
              | objects ids =>
                cases d with
                | untilEndOfTurn =>
                  simp [scopeMatches, durationActive_untilEndOfTurn_pr]
                | _ => simp [h2, isEotObjectPtOrSwitchEffectPr] at hok
              | _ => simp [h2, isEotObjectPtOrSwitchEffectPr] at hok
            | _ => cases sc <;> rfl
          | _ => rfl
        rw [hstep]
        exact ih _ (fun q hq => hxs q (List.mem_cons_of_mem p hq))
    by_cases hsw : g.layerSummary.hasPtSwitch = true
    · simp only [hsw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hfoldSame
    · simp only [hsw, Bool.not_false, ↓reduceIte]
      have hnoSw : ∀ p ∈ g.activeEffects, ∀ ids, p.2 ≠ .layered (.objects ids) .ptSwitch .untilEndOfTurn := by
        intro p hp ids hEq
        have hhas : g.layerSummary.hasPtSwitch = true := by
          rw [layerSummary_eq_foldl_pr, ← Array.foldl_toList]
          have hmemL := Array.mem_toList_iff.mpr hp
          have hmonoSw : ∀ (ls : LayerSummary) (s : ContinuousEffectSpec),
              ls.hasPtSwitch = true → (layerSummaryStepPr ls s).hasPtSwitch = true := by
            intro ls s h
            cases s with
            | layered _ eff _ =>
              cases eff with
              | ptCda c => cases c <;> simp [layerSummaryStepPr, h]
              | _ => simp [layerSummaryStepPr, h]
            | permission _ pr _ => cases pr <;> simp [layerSummaryStepPr, h]
            | gameRule gr _ =>
              cases gr with
              | cantHaveKeywords _ _ _ => dsimp only [layerSummaryStepPr]; split <;> simp [h]
              | _ => simp [layerSummaryStepPr, h]
            | _ => simp [layerSummaryStepPr, h]
          have hkeepSw : ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              ls.hasPtSwitch = true →
              (xs.foldl (fun acc (_, s) => layerSummaryStepPr acc s) ls).hasPtSwitch = true := by
            intro xs
            induction xs with
            | nil => intro _ h; exact h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              exact ih _ (hmonoSw ls q.2 h)
          suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              p ∈ xs →
              (xs.foldl (fun acc (_, s) => layerSummaryStepPr acc s) ls).hasPtSwitch = true from
            this g.activeEffects.toList {} hmemL
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons q rest ih =>
            intro ls h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | hrest
            · exact hkeepSw rest _ (by simp [hEq, layerSummaryStepPr])
            · exact ih _ hrest
        exact hsw hhas
      symm
      rw [← Array.foldl_toList]
      suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
          (∀ p ∈ xs, ∀ ids, p.2 ≠ .layered (.objects ids) .ptSwitch .untilEndOfTurn) →
          xs.foldl (fun cnt (_, s) =>
            match s with
            | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
              if ids.contains o.id then cnt + 1 else cnt
            | _ => cnt) 0 = 0 by
        exact this g.activeEffects.toList (fun p hp => hnoSw p (Array.mem_toList_iff.mp hp))
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons p rest ih =>
        intro hxs
        simp only [List.foldl_cons]
        have hstep :
            (match p.2 with
             | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
               if ids.contains o.id then 0 + 1 else 0
             | _ => 0) = 0 := by
          cases h2 : p.2 with
          | layered sc eff d =>
            cases sc with
            | objects ids =>
              cases eff with
              | ptSwitch =>
                cases d with
                | untilEndOfTurn => exact absurd h2 (hxs p List.mem_cons_self ids)
                | _ => rfl
              | _ => rfl
            | _ => rfl
          | _ => rfl
        rw [hstep]
        exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
  have hmain0 :=
    snapshotPT_of_clean_layer7 g o hnotLki hfaceUp hnoCopy hnoPtSet hnoGrantStat hnoCda
      hnoPeerBase hart huntilTurn hnoBfStatic
  let baseP := o.printed.powerValue.getD 0
  let baseT := o.printed.toughnessValue.getD 0
  let cN : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
  let m01 : Int := (o.status.counters.count .minusZeroMinusOne : Int)
  let preP := baseP + (g.pumpOf o).1 + cN
  let preT := baseT + (g.pumpOf o).2 + (cN - m01)
  have hmain := hmain0.trans
    (congrArg (fun k => if k % 2 == 1 then (preT, preP) else (preP, preT)) hswitchEq)
  refine ⟨hmain, ?_, ?_⟩
  · unfold power snapshotPower
    rw [hmain]
    split <;> rfl
  · unfold toughness snapshotToughness
    rw [hmain]
    split <;> rfl

/-- CR 702.108a / CR 514.2: A Prowess pump's duration is `.untilEndOfTurn`. -/
theorem duration_pump_prowess (oid : ObjectId) :
    (ContinuousEffectSpec.pump oid 1 1).duration = .untilEndOfTurn := rfl

/-- CR 514.2 / CR 702.108a: `EffectDuration.untilEndOfTurn.endsAtCleanup = true`. -/
theorem endsAtCleanup_untilEndOfTurn_pr :
    EffectDuration.untilEndOfTurn.endsAtCleanup = true := rfl

/-- CR 514.2 / CR 702.108a: `effectEndsAtCleanup` classifies every Prowess pump as expiring during
the cleanup step. -/
theorem effectEndsAtCleanup_prowessPump (oid : ObjectId) :
    effectEndsAtCleanup (.pump oid 1 1) = true := rfl

/-- CR 514.2 / CR 702.108a: `effectObject?` recovers `some oid` for every Prowess pump on `oid`. -/
theorem effectObject?_prowessPump (oid : ObjectId) :
    effectObject? (.pump oid 1 1) = some oid := rfl

/-- CR 514.2 / CR 702.108a: Every Prowess pump satisfies BOTH cleanup expiry predicates used in
`Turns.clearEOT`: per-object `expireObjectUntilEotEffects` and global `expireMatching`. -/
theorem cleanupExpirePreds_prowessPump (o : GameObject) :
    let e := ContinuousEffectSpec.pump o.id 1 1
    (effectEndsAtCleanup e && effectObject? e == some o.id) = true ∧
    (match e with
     | .layered _ (.copy ..) _ | .layered _ (.control _) _ => false
     | .layered _ _ d | .gameRule _ d => d.endsAtCleanup
     | _ => false) = true := by
  dsimp only
  rw [effectEndsAtCleanup_prowessPump, effectObject?_prowessPump]
  simp [ContinuousEffectSpec.pump, EffectDuration.endsAtCleanup]

/-- CR 514.2 / CR 702.108a: Expiring `eid` on a state whose sole active effect is a Prowess pump
`(eid, .pump o.id 1 1)` empties `activeEffects` and restores `pumpOf o` to `(0, 0)`. -/
theorem applyContinuousEffectEvent_expired_prowessPump_restores (g : Game) (eid : EffectId)
    (o : GameObject) (heff : g.activeEffects = #[(eid, .pump o.id 1 1)]) :
    let g' := g.applyContinuousEffectEvent (.expired eid (some (.pump o.id 1 1)))
    g'.activeEffects = #[] ∧ g'.pumpOf o = (0, 0) := by
  have hfind : g.activeEffects.findIdx? (·.1 == eid) = some 0 := by
    simp [heff]
  have hact : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id 1 1)))).activeEffects = #[] := by
    unfold applyContinuousEffectEvent
    dsimp only
    split
    next hnone => exact absurd (hnone.symm.trans hfind) (by simp)
    next idx hsome =>
      have hidx : idx = 0 := Option.some.inj (hsome.symm.trans hfind)
      subst hidx
      simp [heff]
  refine ⟨hact, ?_⟩
  have hnoPt : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id 1 1)))).layerSummary.hasPtModify = false := by
    rw [layerSummary_eq_foldl_pr, hact]
    rfl
  unfold pumpOf
  rw [hnoPt]
  simp

end Game
end Mtg.Engine
