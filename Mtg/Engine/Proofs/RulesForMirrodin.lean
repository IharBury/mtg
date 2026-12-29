import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.Interpreter.InstrStep
import Mtg.Engine.Game.Interpreter.ContStep
import Mtg.Engine.Proofs.StateIndex
import Mtg.Engine.Proofs.RulesForMirrodinLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.163 For Mirrodin! ETB Trigger, Doubling, Rebel Token, Resolution & Equipment Attachment Proofs (`Mtg.Engine.Proofs.RulesForMirrodin`)

Re-exports `Mtg.Engine.Proofs.RulesForMirrodinLayer6` (CR 702.163a AST / `MechanicKeyword.forMirrodin`
& `SimpleKeyword.mechanic .forMirrodin` metadata and parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `forMirrodinTrigger` / `TokenSpec.forMirrodinRebel` specification /
Layer-3 text-change invariance including color-word & creature-type immunity, CR 113.2c cumulative
keyword multiplicity & `expandedKeywordTriggers` bijection with `forMirrodinCount`, CR 122.1b
absence of For Mirrodin! keyword counters, and CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 612.2 /
613.1a,c,f / 708.2a Layer-6 / LKI / face-down / snapshot consistency) and proves the full
CR 702.163a runtime ETB trigger, doubling, suppression, departed-player, printed Rebel token
realization, `.bind` resolution dispatch, CR 616.1 token-creation replacement, Equipment attachment
legality & pool selection, and zone/attachment reducer semantics (`Game/TriggerMatch/Patterns.lean`,
`Game/TriggerMatch/Match.lean`, `Game/State/ZoneReducers.lean`, `Game/State/PermanentReducers.lean`,
`Game/Tokens.lean`, `Game/Attachments.lean`, `Game/Interpreter/Common.lean`,
`Game/Interpreter/Permanent.lean`, `Game/Interpreter/InstrStep.lean`,
`Game/Interpreter/ContStep.lean`):

- **CR 702.163a / CR 101.2 / CR 603.2 / CR 603.2c / CR 603.6a / CR 603.10 / CR 702.26b,d
  (ETB trigger pattern matching & `BatchEventMask`)**:
  - `forMirrodinTrigger.pattern.flattenDisjuncts` yields the single unconditional (`whenConds = #[]`),
    non-look-back (`usesLookBack = false`, CR 603.10), non-attack (`isAttackTrigger = false`)
    atomic pattern `.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield`.
  - `patternCouldMatchMask` tests `m.hasZoneEnter`, and `(BatchEventMask.ofBatch batch hcl).hasZoneEnter = true`
    iff `batch` contains either a non-phased-out battlefield `.created` event or a
    non-battlefield→battlefield `.moved` event—so phased-out `.created` (CR 702.26b), phasing in
    and phasing out (CR 702.26d), non-battlefield moves (discard / mill / countered spell / exile /
    bounce), `.ceasedToExist`, combat, damage, life, and spell-cast events never activate
    `hasZoneEnter`.
  - Exact `zoneEndpointMatches` characterizations for `.notIn .battlefield` (`z ≠ .battlefield`) and
    `.battlefield` (`z = .battlefield`), `evalTriggerPred` evaluation of `.sameAs .this`
    (`src.id == target.id`), and `applyBatchGrouping .perOccurrence` identity (CR 603.2c).
  - Exact `matchAtomicPattern` / `matchZoneAndResourcePattern` characterizations:
    - Singleton non-battlefield→battlefield `.moved` event for `src.id` (with `after.phasedOut = false`
      and `!post.eventSuppressedByKarn ev`) produces an exact 1-element payload across ANY
      non-battlefield origin (stack, hand, graveyard, library, exile, command) and ANY `ZoneVerb`
      (CR 603.6a).
    - Singleton non-phased-out battlefield `.created` event for `src.id` (with
      `!post.eventSuppressedByKarn ev`) produces an exact 1-element payload (token Equipment copies,
      CR 111.1 / 603.6a).
    - Phased-out entries (`after.phasedOut = true` / `obj.phasedOut = true`, CR 702.26b),
      suppressed entries (`post.eventSuppressedByKarn ev = true`, CR 101.2 / 603.6a),
      non-battlefield destination moves, battlefield→battlefield moves, other permanents entering,
      `.ceasedToExist`, and `.phasedIn` / `.phasedOut` events (CR 702.26d) produce `#[]`.
    - Across any arbitrary batch, `(matchAtomicPattern ...).size` equals the exact count of
      matching ETB `.moved` / `.created` events for `src.id` (CR 603.2c).
- **CR 702.163a / CR 110.1 / CR 113.6 / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d
  (Zone scope, unconditional firing, ETB trigger doubling, and departed-player filtering)**:
  - `forMirrodinTrigger.activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4).
  - CR 603.2d `extraTriggerCopies` theorems on ETB events: non-battlefield non-emblem non-spell
    sources receive `0` extra copies; attack-trigger-only and dies-only doublers contribute `0`; ETB
    doublers (`.permanentEntered pred _`, e.g., *Panharmonicon* / *Elesh Norn, Mother of Machines*)
    add `≥ extra` on matching non-phased-out `.moved` and `.created` entries and contribute `0`
    when `pred` is `false` (e.g., a creature-only ETB doubler when a noncreature Equipment enters);
    event-agnostic permanent doublers and active `.gameRule (.extraTrigger source.id extra) d`
    effects add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller has left the game;
    CR 110.1 / 702.26b `battlefield` excludes phased-out permanents.
- **CR 702.163a / CR 105.1 / CR 105.2a / CR 111.1–111.3, 111.5 / CR 202.1b / CR 202.2e / CR 202.3a
  (Printed Rebel token realization)**:
  - `forMirrodinRebelPrinted` is the exact `CardDef` unconditionally produced by
    `buildCustomTokenPrinted`, `customTokenPrinted?`, `resolveCustomTokenPrinted`, and
    `resolveTokenPrinted?` for `TokenSpec.forMirrodinRebel`: `name = "Rebel"`
    (`buildCustomTokenPrinted`'s subtype-only default rather than CR 111.4's `"Rebel Token"`
    naming rule), `types = #[.creature]`, `subtypes = #[.rebel]`, `supertypes = #[]`,
    `power = some (.fixed 2)`, `toughness = some (.fixed 2)`,
    `colorIndicator = some (ColorSet.singleton .red)` (CR 202.2e), `manaCost = ManaCost.empty`
    (`manaValue = 0`), `colors = ColorSet.singleton .red` (`isColorless = false`,
    `isMonocolored = true`, `isMulticolored = false`, `count = 1`), `keywords = #[]`,
    `isToken = true`, `isInstantOrSorcery = false`, non-Aura, and non-Equipment.
- **CR 702.163a / CR 111.1–111.3, 111.7 / CR 113.7a / CR 603.3a / CR 614.1a / CR 616.1 /
  CR 704.5d / CR 800.4b (Resolution Step 1: `.bind` framing, Rebel token creation, CR 616.1
  replacements & zone reducers)**:
  - `stepInterpInstr` on `forMirrodinTrigger.effect.body` allocates a fresh `EffectId`, pushes
    `.bindClose ⟨0⟩ startIdx id forMirrodinAttachInstr none`, and queues `#[forMirrodinCreateInstr]`.
  - `EvalExpr.evalPlayer` evaluates `.you` under `interpEnv g ctx` to `#[ctx.controller]` iff
    `g.stillInGame ctx.controller`, independently of `ctx.sourceId` (CR 113.7a / 603.3a / 800.4b).
  - Departed controllers (`stillInGame = false`, CR 800.4b) no-op token creation; live controllers
    dispatch via `makeTokenSpecBatched` → `createKindTokens` → `createToken` honoring `sbaPaused`,
    CR 800.4b, CR 616.1 `Pending.chooseReplacement` pauses, and CR 614.1a / 616.1 replaced batches
    expanded via `expandTokenBatches`.
  - `applyZoneCreatedEvent` materializes an untapped summoning-sick battlefield 2/2 red Rebel
    creature token owned and controlled by `p`; `applyTriggerQueueEvent` records the entering
    Equipment's controller on the stack (CR 603.3a); `applyZoneCeasedEvent` removes off-battlefield
    tokens cleanly (CR 111.7 / 704.5d); and `stepInterpCont` on `.bindClose` stores the bound
    `StepOutcome` in `⟨0⟩` and queues `#[forMirrodinAttachInstr]`.
- **CR 702.163a / CR 115.10a / CR 301.5c / CR 400.7 / CR 609.3 / CR 613.7e / CR 700.7 /
  CR 701.3a–b / CR 702.16d / CR 702.26b / CR 702.151 / CR 800.4g (Resolution Step 2: Equipment
  attachment legality, pool selection & attachment reducers)**:
  - Exact `Game.canAttachSourceTo` characterizations for non-creature Equipment and creature
    Equipment (CR 301.5c / 701.3a–b / 702.16d / 702.151): enforces phased-in battlefield presence
    of both objects, non-self attachment, Equipment subtype, Reconfigure requirement if animated
    into a creature, creature host type, and absence of host Protection from the Equipment, while
    remaining completely independent of Shroud and Hexproof (non-targeting per CR 115.10a).
  - `Game.attachSourceTo` no-op guards (missing objects CR 400.7 / 609.3, already attached to the
    same host CR 701.3b / 613.7e, illegal attachment CR 701.3b) and legal `GameEvent.attached`
    emission.
  - `execPermanent` on `forMirrodinAttachInstr` (`PermanentOp.attach .this (.stepObjects ⟨0⟩) true`):
    no-ops when no live created hosts exist, when the Equipment has left or phased out (CR 400.7 /
    609.3 / 702.26b), or when zero created hosts pass `canAttachSourceTo` (CR 301.5c / 700.7 /
    702.16d); attaches immediately with zero prompt when exactly one legal host exists (including
    after filtering out extra noncreature replacement tokens); prompts the Equipment's controller
    (`(g.controllerOf att).getD ctx.controller`, CR 301.5c) via `Pending.chooseObjects` +
    `.onObjectsChoice (.attachObjectToChosen att.id)` when multiple legal hosts exist and the
    chooser is still in the game (and skips the prompt when departed, reflecting the documented
    CR 800.4g gap); and `stepInterpCont` on `.attachObjectToChosen` calls `attachSourceToWithExpiry` when
    both chosen host and Equipment remain phased-in on the battlefield.
  - `applyPermanentAttachEvent` on `PermanentEvent.attached`: updates `attachedTo := some host`,
    clears `attachedToPlayer := none`, increments `timestamp := g.timestamp + 1` (CR 613.7e),
    records `attachedEventIdx`, preserves all other fields and other objects, and no-ops when the
    attachment object is absent.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdFm : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdFm : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqZoneFm : LawfulBEq Zone where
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

private theorem forIn_list_foldl_id_fm {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

namespace Game

/-! ### 5. CR 702.163a / CR 101.2 / CR 603.2 / CR 603.2c / CR 603.6a / CR 603.10 / CR 702.26b,d — ETB Trigger Pattern Matching & `BatchEventMask` -/

/-- CR 702.163a / CR 603.6a / CR 603.10: `forMirrodinTrigger.pattern.flattenDisjuncts` produces a
single unconditional atomic enters-the-battlefield disjunct whose `usesLookBack = false`. -/
theorem forMirrodinTrigger_flattenDisjuncts :
    KeywordAbility.forMirrodinTrigger.pattern.flattenDisjuncts =
      #[(.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield, #[])] := rfl

/-- CR 702.163a / CR 603.6a: `patternCouldMatchMask` tests `m.hasZoneEnter` for `For Mirrodin!`'s
trigger pattern (`TriggerPattern.thisEnters`). -/
theorem patternCouldMatchMask_forMirrodin (m : BatchEventMask) :
    patternCouldMatchMask m KeywordAbility.forMirrodinTrigger.pattern = m.hasZoneEnter := by
  have hbf : (ZoneKind.battlefield == ZoneKind.battlefield) = true := rfl
  simp [patternCouldMatchMask, KeywordAbility.forMirrodinTrigger, TriggerPattern.thisEnters,
    TriggerPattern.permanentEnters, ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone,
    ZoneEndpointSpec.isBattlefieldOnly, hbf]

private def maskAddZoneSpecFm (m : BatchEventMask) : ZoneEvent → BatchEventMask
  | .created obj _ =>
    if obj.zone == .battlefield && !obj.phasedOut then
      { m with hasZoneEnter := true, hasCreate := true, hasZoneMove := true,
               hasAttach := m.hasAttach || obj.attachedTo.isSome }
    else m
  | .moved before after fromZ toZ verb _ _ _ _ =>
    let isEnter := fromZ != .battlefield && toZ == .battlefield
    let isAttach := isEnter && !after.phasedOut && after.attachedTo.isSome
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
      hasAttach := m.hasAttach || isAttach
      hasSacrifice := m.hasSacrifice || isSac
      hasDraw := m.hasDraw || isDraw
      hasDiscard := m.hasDiscard || isDisc
      hasCountered := m.hasCountered || isCtr
      hasPlayLand := m.hasPlayLand || isPlayLand }
  | .ceasedToExist snap =>
    if snap.zone == .battlefield && !snap.phasedOut then
      { m with hasZoneLeave := true, hasZoneMove := true }
    else m

private def maskAddPermanentSpecFm (m : BatchEventMask) : PermanentEvent → BatchEventMask
  | .tapped _ _ _ => { m with hasTap := true }
  | .untapped _ => { m with hasUntap := true }
  | .transformed _ _ => { m with hasTransform := true }
  | .exerted _ _ => { m with hasExert := true }
  | .connived _ _ => { m with hasConnive := true }
  | .explored .. => { m with hasExplore := true }
  | .exiledWhileActivating .. => { m with hasExiledWhileActivating := true }
  | .evolved _ _ => { m with hasEvolve := true }
  | .trained _ _ => { m with hasTrain := true }
  | .mentored _ _ _ => { m with hasMentor := true }
  | .exploited _ _ _ => { m with hasExploit := true }
  | .phasedOut _ _ => { m with hasPhaseOut := true }
  | .phasedIn _ _ => { m with hasPhaseIn := true }
  | .unattached _ _ => { m with hasUnattach := true }
  | .attached _ host (some prev) => { m with hasAttach := true, hasUnattach := m.hasUnattach || (prev != host) }
  | .attached _ _ none => { m with hasAttach := true }
  | .becamePlotted .. => { m with hasPlotted := true }
  | .designation .. => { m with hasDesignation := true }
  | .counters .. => { m with hasCounters := true }
  | .turnedFaceUp _ _ => { m with hasTurnedFaceUp := true }
  | .doorChanged .. => { m with hasDoorChange := true }
  | .mutated .. => { m with hasMutate := true }
  | _ => m

private def maskAddPlayerSpecFm (m : BatchEventMask) : PlayerEvent → BatchEventMask
  | .lost _ _ => { m with hasPlayerLost := true, hasPlayerAction := true }
  | .scried .. | .surveilled .. | .proliferated .. | .timeTraveled ..
  | .ringTempted .. | .manaAdded .. | .facedDilemma ..
  | .randomAction .. | .searched .. | .bent ..
  | .committedCrime .. | .becameMonarch .. | .coinFlipped ..
  | .manifestedDread .. | .schemeSetInMotion .. | .schemeAbandoned ..
  | .expended .. | .foraged .. | .collectedEvidence .. | .gaveGift ..
  | .investigated .. | .wonClash .. | .discovered .. | .finishedVoting ..
  | .planeswalked .. | .chaosEnsued .. | .rolledPlanarDie .. | .encounteredPhenomenon .. =>
    { m with hasPlayerAction := true }
  | .manaSpent .. => { m with hasManaSpent := true }
  | .dieRolled .. => { m with hasDieRoll := true }
  | _ => m

private def maskAddRuleSpecFm (m : BatchEventMask) : RulesEvent → BatchEventMask
  | .zone z => maskAddZoneSpecFm m z
  | .permanent p => maskAddPermanentSpecFm m p
  | .combat (.attackersDeclared _ _) => { m with hasAttack := true }
  | .combat (.remainedUnblocked _) => { m with hasRemainedUnblocked := true }
  | .combat (.blockersDeclared _ _) => { m with hasBlock := true }
  | .combat (.becameBlocked _ _ _) => { m with hasBecameBlocked := true }
  | .combat (.addedBlockers _ _ _ _ _) => { m with hasAddedBlockers := true }
  | .combat _ => m
  | .damage (.dealt _) => { m with hasDamage := true }
  | .damage (.prevented _ _ _) => { m with hasDamagePrevented := true }
  | .damage _ => m
  | .life (.gained _ _) => { m with hasLifeGain := true }
  | .life (.lost _ _ _ _) => { m with hasLifeLoss := true }
  | .cast (.spellCast _ _ _) => { m with hasCast := true, hasTarget := true }
  | .cast (.abilityActivated _ _ _ _) => { m with hasActivate := true, hasTarget := true }
  | .cast (.targeted _ _ _ _) => { m with hasTarget := true }
  | .cast _ => m
  | .player p => maskAddPlayerSpecFm m p
  | .turn (.stepBegan _ _) => { m with hasStep := true }
  | .turn _ => m
  | .stackObject (.resolved ..) => { m with hasStackResolve := true }
  | .stackObject (.copied ..) => { m with hasCopySpell := true }
  | .stackObject _ => m
  | .triggerQueue (.triggered ..) | .triggerQueue (.putOnStack ..) => { m with hasTriggered := true }
  | .triggerQueue _ => m
  | .continuousEffect _ | .delayedTrigger _ => m

private def maskStepSpecFm (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecFm m r

private theorem batchEventMask_ofBatch_eq_foldl_fm (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecFm { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  congr 1
  funext m e
  unfold maskStepSpecFm
  cases e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | zone z => cases z <;> rfl
    | permanent p =>
      cases p with
      | attached _ _ prev => cases prev <;> rfl
      | _ => rfl
    | combat c => cases c <;> rfl
    | damage d => cases d <;> rfl
    | life l => cases l <;> rfl
    | cast c => cases c <;> rfl
    | player p => cases p <;> rfl
    | turn t => cases t <;> rfl
    | stackObject s => cases s <;> rfl
    | triggerQueue t => cases t <;> rfl
    | continuousEffect _ => rfl
    | delayedTrigger _ => rfl

/-- Predicate on `RulesEvent` identifying events that activate `BatchEventMask.hasZoneEnter`. -/
def isZoneEnterRulesEventFm : RulesEvent → Prop
  | .zone (.created obj _) =>
    obj.zone = .battlefield ∧ obj.phasedOut = false
  | .zone (.moved _ _ fromZ toZ _ _ _ _ _) =>
    fromZ ≠ .battlefield ∧ toZ = .battlefield
  | _ => False

private theorem maskAddPermanentSpecFm_preserves_hasZoneEnter (m : BatchEventMask)
    (p : PermanentEvent) : (maskAddPermanentSpecFm m p).hasZoneEnter = m.hasZoneEnter := by
  cases p with
  | attached _ _ prev => cases prev <;> rfl
  | _ => rfl

private theorem maskAddPlayerSpecFm_preserves_hasZoneEnter (m : BatchEventMask)
    (p : PlayerEvent) : (maskAddPlayerSpecFm m p).hasZoneEnter = m.hasZoneEnter := by
  cases p <;> rfl

private theorem maskAddRuleSpecFm_hasZoneEnter_iff (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecFm m r).hasZoneEnter = true ↔
      m.hasZoneEnter = true ∨ isZoneEnterRulesEventFm r := by
  cases r with
  | zone z =>
    cases z with
    | created obj ctrl =>
      unfold maskAddRuleSpecFm maskAddZoneSpecFm isZoneEnterRulesEventFm
      dsimp only
      split
      · rename_i hc
        have ⟨hz, hph⟩ := Bool.and_eq_true_iff.mp hc
        have hph' : obj.phasedOut = false := by
          cases h : obj.phasedOut with
          | false => rfl
          | true => simp [h] at hph
        exact ⟨fun _ => Or.inr ⟨beq_iff_eq.mp hz, hph'⟩, fun _ => rfl⟩
      · rename_i hc
        constructor
        · exact Or.inl
        · rintro (hm | ⟨hz, hph⟩)
          · exact hm
          · exact absurd (by simp [hz, hph]) hc
    | moved before after fromZ toZ verb actor ew lp meldSec =>
      unfold maskAddRuleSpecFm maskAddZoneSpecFm isZoneEnterRulesEventFm
      dsimp only
      rw [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    | ceasedToExist snap =>
      unfold maskAddRuleSpecFm maskAddZoneSpecFm isZoneEnterRulesEventFm
      dsimp only
      split
      · exact ⟨Or.inl, fun h => h.elim id False.elim⟩
      · exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | permanent p =>
    rw [show (maskAddRuleSpecFm m (.permanent p)).hasZoneEnter = m.hasZoneEnter from
      maskAddPermanentSpecFm_preserves_hasZoneEnter m p]
    exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | player p =>
    rw [show (maskAddRuleSpecFm m (.player p)).hasZoneEnter = m.hasZoneEnter from
      maskAddPlayerSpecFm_preserves_hasZoneEnter m p]
    exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | combat c => cases c <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | damage d => cases d <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | life l => cases l <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | cast c => cases c <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | turn t => cases t <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | stackObject s => cases s <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | triggerQueue t => cases t <;> exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | continuousEffect _ => exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | delayedTrigger _ => exact ⟨Or.inl, fun h => h.elim id False.elim⟩

/-- CR 702.163a / CR 603.6a / CR 702.26b,d: Exact iff characterization of
`(BatchEventMask.ofBatch batch hcl).hasZoneEnter` — true iff `batch` contains a non-phased-out
battlefield `.created` event or a non-battlefield→battlefield `.moved` event. -/
theorem batchEventMask_ofBatch_hasZoneEnter_iff_fm (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasZoneEnter = true ↔
      ∃ e ∈ batch, ∃ r, e.change = .rules r ∧ isZoneEnterRulesEventFm r := by
  rw [batchEventMask_ofBatch_eq_foldl_fm]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecFm m).hasZoneEnter = true ↔
        m.hasZoneEnter = true ∨ ∃ e ∈ xs, ∃ r, e.change = .rules r ∧ isZoneEnterRulesEventFm r by
    have h := this batch.toList { hasControlLost := hcl }
    simpa [Array.mem_toList_iff] using h
  intro xs
  induction xs with
  | nil => intro m; simp
  | cons e rest ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih]
    have hstep : (maskStepSpecFm m e).hasZoneEnter = true ↔
        m.hasZoneEnter = true ∨ ∃ r, e.change = .rules r ∧ isZoneEnterRulesEventFm r := by
      unfold maskStepSpecFm
      have hm : (if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m).hasZoneEnter =
          m.hasZoneEnter := by
        split <;> rfl
      cases hch : e.change with
      | engine _ =>
        dsimp only
        rw [hm]
        exact ⟨Or.inl, fun h => h.elim id (fun ⟨_, h, _⟩ => nomatch h)⟩
      | rules r =>
        dsimp only
        rw [maskAddRuleSpecFm_hasZoneEnter_iff, hm]
        constructor
        · rintro (h | hp)
          · exact Or.inl h
          · exact Or.inr ⟨r, rfl, hp⟩
        · rintro (h | ⟨r', hr', hp⟩)
          · exact Or.inl h
          · cases hr'; exact Or.inr hp
    rw [hstep]
    constructor
    · rintro ((hm | ⟨r, hr, hp⟩) | ⟨e', he', r, hr, hp⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨e, List.mem_cons_self, r, hr, hp⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', r, hr, hp⟩
    · rintro (hm | ⟨e', he', r, hr, hp⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp he' with rfl | hmem'
        · exact Or.inl (Or.inr ⟨r, hr, hp⟩)
        · exact Or.inr ⟨e', hmem', r, hr, hp⟩

/-- CR 702.163a / CR 603.6a: A non-battlefield→battlefield `.moved` event activates
`BatchEventMask.hasZoneEnter` and satisfies `patternCouldMatchMask` for `forMirrodinTrigger`. -/
theorem patternCouldMatchMask_forMirrodin_moved_enter (turn : Nat) (before after : EventObject)
    (fromZ : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (hcl : Bool)
    (hnotBf : fromZ ≠ .battlefield) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after fromZ .battlefield evVerb evActor ew lp meldSec)) cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      KeywordAbility.forMirrodinTrigger.pattern = true := by
  intro ev
  rw [patternCouldMatchMask_forMirrodin, batchEventMask_ofBatch_hasZoneEnter_iff_fm]
  exact ⟨ev, by simp, _, rfl, hnotBf, rfl⟩

/-- CR 702.163a / CR 111.1 / CR 603.6a: A non-phased-out battlefield `.created` event activates
`BatchEventMask.hasZoneEnter` and satisfies `patternCouldMatchMask` for `forMirrodinTrigger`. -/
theorem patternCouldMatchMask_forMirrodin_created_bf (turn : Nat) (obj : EventObject)
    (ctrl : PlayerId) (cause : EventCause) (hcl : Bool)
    (hbf : obj.zone = .battlefield) (hph : obj.phasedOut = false) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      KeywordAbility.forMirrodinTrigger.pattern = true := by
  intro ev
  rw [patternCouldMatchMask_forMirrodin, batchEventMask_ofBatch_hasZoneEnter_iff_fm]
  exact ⟨ev, by simp, _, rfl, hbf, hph⟩

/-- CR 702.26b: A phased-out `.created` event does not activate `hasZoneEnter`. -/
theorem patternCouldMatchMask_forMirrodin_created_phasedOut_false (turn : Nat) (obj : EventObject)
    (ctrl : PlayerId) (cause : EventCause) (hcl : Bool) (hph : obj.phasedOut = true) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      KeywordAbility.forMirrodinTrigger.pattern = false := by
  intro ev
  rw [patternCouldMatchMask_forMirrodin]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneEnter_iff_fm] at h
  rcases h with ⟨e, he, r, hch, hen⟩
  have heq : e = ev := by simpa using he
  subst heq
  dsimp only [ev] at hch
  cases hch
  dsimp only [isZoneEnterRulesEventFm] at hen
  rw [hph] at hen
  exact Bool.noConfusion hen.2

/-- CR 702.26d: Phasing in (`PermanentEvent.phasedIn`) does not activate `hasZoneEnter`. -/
theorem patternCouldMatchMask_forMirrodin_phasedInEvent_false (turn : Nat) (eo : EventObject)
    (indirectly : Bool) (cause : EventCause) (hcl : Bool) :
    patternCouldMatchMask (BatchEventMask.ofBatch #[GameEvent.phasedIn turn eo indirectly cause] hcl)
      KeywordAbility.forMirrodinTrigger.pattern = false := by
  rw [patternCouldMatchMask_forMirrodin]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneEnter_iff_fm] at h
  rcases h with ⟨e, he, r, hch, hen⟩
  have heq : e = GameEvent.phasedIn turn eo indirectly cause := by simpa using he
  subst heq
  cases hch
  exact hen

/-- CR 702.26d: Phasing out (`PermanentEvent.phasedOut`) does not activate `hasZoneEnter`. -/
theorem patternCouldMatchMask_forMirrodin_phasedOutEvent_false (turn : Nat) (eo : EventObject)
    (indirectly : Bool) (cause : EventCause) (hcl : Bool) :
    patternCouldMatchMask (BatchEventMask.ofBatch #[GameEvent.phasedOut turn eo indirectly cause] hcl)
      KeywordAbility.forMirrodinTrigger.pattern = false := by
  rw [patternCouldMatchMask_forMirrodin]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneEnter_iff_fm] at h
  rcases h with ⟨e, he, r, hch, hen⟩
  have heq : e = GameEvent.phasedOut turn eo indirectly cause := by simpa using he
  subst heq
  cases hch
  exact hen

/-- CR 702.163a / CR 603.6a: Moving an object to any non-battlefield zone (e.g. countered from
stack, discarded from hand, milled from library, exiled, bounced, or dying) does not activate
`hasZoneEnter`. -/
theorem patternCouldMatchMask_forMirrodin_nonBattlefieldDest_false (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (hcl : Bool) (hnotBf : toZ ≠ .battlefield) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after fromZ toZ evVerb evActor ew lp meldSec)) cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      KeywordAbility.forMirrodinTrigger.pattern = false := by
  intro ev
  rw [patternCouldMatchMask_forMirrodin]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneEnter_iff_fm] at h
  rcases h with ⟨e, he, r, hch, hen⟩
  have heq : e = ev := by simpa using he
  subst heq
  dsimp only [ev] at hch
  cases hch
  exact hnotBf hen.2

/-- Exact characterization of `zoneEndpointMatches` for `ZoneEndpointSpec.notIn .battlefield`. -/
theorem zoneEndpointMatches_notIn_battlefield_iff_fm (board : Game) (src : GameObject)
    (srcCtrl : PlayerId) (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl (.notIn .battlefield) z matchCtx? = true ↔
      z ≠ .battlefield := by
  unfold zoneEndpointMatches
  cases z <;> simp <;> decide

/-- Exact characterization of `zoneEndpointMatches` for `ZoneEndpointSpec.battlefield`. -/
theorem zoneEndpointMatches_battlefield_iff_fm (board : Game) (src : GameObject)
    (srcCtrl : PlayerId) (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl .battlefield z matchCtx? = true ↔ z = .battlefield := by
  unfold zoneEndpointMatches ZoneEndpointSpec.battlefield ZoneEndpointSpec.ofZone Array.contains
  cases z <;> simp <;> decide

private theorem array_singleton_contains_objId_fm (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

/-- CR 702.163a: Evaluating For Mirrodin!'s trigger subject predicate `.sameAs .this` in
`evalTriggerPred` checks `src.id == target.id` for both `matchCtx? = none` and `some mc`. -/
theorem evalTriggerPred_forMirrodin_sameAs_this (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_fm src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_fm src.id target.id

/-- CR 603.2c / CR 702.163a: `applyBatchGrouping .perOccurrence` leaves trigger hits unchanged. -/
theorem applyBatchGrouping_perOccurrence_fm (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.163a: `matchAtomicPattern` on `forMirrodinTrigger` delegates directly to
`matchZoneAndResourcePattern` with `.perOccurrence` grouping. -/
theorem matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern (pre : GameSnapshot)
    (post : Game) (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? =
      matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        KeywordAbility.forMirrodinTrigger.pattern .unlimited matchCtx? := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.forMirrodinTrigger, TriggerPattern.thisEnters,
    TriggerPattern.permanentEnters]
  exact applyBatchGrouping_perOccurrence_fm _

/-- Exact per-event matching specification for `forMirrodinTrigger` on event `e` at index `eIdx`. -/
def forMirrodinEnterHitAt (post : Game) (board : Game) (src : GameObject) (eIdx : Nat)
    (e : GameEvent) : Option TriggerMatchPayload :=
  match e.change with
  | .rules (.zone (.created obj ctrl)) =>
    if obj.zone == .battlefield && !obj.phasedOut && !post.eventSuppressedByKarn e (some src) then
      let enterCtrl := obj.controller.getD ctrl
      let entered := findTriggerEventObj board { obj with controller := some enterCtrl }
      if src.id == entered.id then
        some {
          eventIdx := eIdx
          cause := some entered
          causeIds := #[]
          causeController := some enterCtrl
          groupPlayer? := some enterCtrl
          groupSourceId? := some entered.id }
      else none
    else none
  | .rules (.zone (.moved _ after evFrom .battlefield _ _ _ _ _)) =>
    if evFrom != .battlefield && !after.phasedOut && !post.eventSuppressedByKarn e (some src) then
      let subjObj := findTriggerEventObj post after
      let subjCtrl :=
        (after.controller.orElse (fun _ => board.controllerOf subjObj)).getD after.owner
      if src.id == subjObj.id then
        some {
          eventIdx := eIdx
          cause := some subjObj
          causeIds := #[]
          causeController := some subjCtrl
          lastKnownPower := none
          groupPlayer? := some subjCtrl
          groupSourceId? := some subjObj.id }
      else none
    else none
  | _ => none

private theorem forMirrodin_usesLookBack :
    (TriggerPattern.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield).usesLookBack = false :=
  KeywordAbility.forMirrodinTrigger_fields.2.2.2.1

private theorem matchZoneAndResourcePattern_forMirrodin_eq_foldl (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        KeywordAbility.forMirrodinTrigger.pattern .unlimited matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]?.bind (forMirrodinEnterHitAt post board src i) with
        | some h => hits.push h
        | none => hits) #[] := by
  unfold matchZoneAndResourcePattern
  dsimp only [KeywordAbility.forMirrodinTrigger, TriggerPattern.thisEnters,
    TriggerPattern.permanentEnters, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_fm (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]?.bind (forMirrodinEnterHitAt post board src i) with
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
      have hhit :
          (match e.change with
          | .rules (.zone (.created obj ctrl)) =>
            if obj.zone == .battlefield && !obj.phasedOut && !post.eventSuppressedByKarn e (some src) then
              let enterCtrl := obj.controller.getD ctrl
              let zOk :=
                zoneEndpointMatches board src srcCtrl (.notIn .battlefield) (.outside ctrl) matchCtx? &&
                  zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx?
              if zOk && true && true && true then
                let entered := findTriggerEventObj board { obj with controller := some enterCtrl }
                if board.evalTriggerPred src srcCtrl entered (.sameAs .this) (matchCtx? := matchCtx?) then
                  some {
                    eventIdx := eIdx, cause := some entered, causeIds := #[],
                    causeController := some enterCtrl,
                    groupPlayer? := some enterCtrl, groupSourceId? := some entered.id }
                else none
              else none
            else none
          | .rules (.zone (.moved before after evFrom evTo evVerb evActor _ _ meldSec)) =>
            let isEnter := evFrom != .battlefield && evTo == .battlefield
            let isLeaveBf := evFrom == .battlefield && evTo != .battlefield
            let suppressed := isEnter && (after.phasedOut || post.eventSuppressedByKarn e (some src))
            let phasedLeave := isLeaveBf && before.phasedOut
            let skipMeldLookBack := meldSec &&
              (TriggerPattern.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield).usesLookBack
            if !suppressed && !phasedLeave && !skipMeldLookBack then
              let zOk :=
                (ZoneEndpointSpec.notIn .battlefield != .any || evFrom != evTo) &&
                zoneEndpointMatches board src srcCtrl (.notIn .battlefield) evFrom matchCtx? &&
                  zoneEndpointMatches board src srcCtrl .battlefield evTo matchCtx?
              if zOk && true && true && true then
                let subjObj :=
                  if (TriggerPattern.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield).usesLookBack then
                    findTriggerEventObj pre before
                  else if isEnter then findTriggerEventObj post after
                  else findTriggerEventObj board after
                let subjCtrl :=
                  if (TriggerPattern.zoneChange (.sameAs .this) (.notIn .battlefield) .battlefield).usesLookBack then
                    (before.controller.orElse (fun _ => pre.controllerOf subjObj)).getD before.owner
                  else
                    (after.controller.orElse (fun _ => board.controllerOf subjObj)).getD after.owner
                if board.evalTriggerPred src srcCtrl subjObj (.sameAs .this) (matchCtx? := matchCtx?) then
                  let lkp := if isLeaveBf then some (pre.snapshotPower subjObj) else none
                  some {
                    eventIdx := eIdx, cause := some subjObj, causeIds := #[],
                    causeController := some subjCtrl,
                    lastKnownPower := lkp, groupPlayer? := some subjCtrl,
                    groupSourceId? := some subjObj.id }
                else none
              else none
            else none
          | .rules (.zone (.ceasedToExist snap)) =>
            if true && true && snap.zone == .battlefield && !snap.phasedOut then
              let zOk :=
                zoneEndpointMatches board src srcCtrl (.notIn .battlefield) .battlefield matchCtx? &&
                  zoneEndpointMatches board src srcCtrl .battlefield (.outside snap.owner) matchCtx?
              if zOk && true then
                let beforeObj := findTriggerEventObj pre snap
                let ctrl := (snap.controller.orElse (fun _ => pre.controllerOf beforeObj)).getD snap.owner
                if board.evalTriggerPred src srcCtrl beforeObj (.sameAs .this) (matchCtx? := matchCtx?) then
                  some {
                    eventIdx := eIdx, cause := some beforeObj, causeIds := #[],
                    causeController := some ctrl,
                    lastKnownPower := some (pre.snapshotPower beforeObj),
                    groupPlayer? := some ctrl, groupSourceId? := some beforeObj.id }
                else none
              else none
            else none
          | _ => none) = forMirrodinEnterHitAt post board src eIdx e := by
        unfold forMirrodinEnterHitAt
        cases hch : e.change with
        | engine _ => rfl
        | rules r =>
          cases r with
          | zone z =>
            cases z with
            | created obj ctrl =>
              have hzOut : zoneEndpointMatches board src srcCtrl (.notIn .battlefield) (.outside ctrl) matchCtx? = true :=
                (zoneEndpointMatches_notIn_battlefield_iff_fm board src srcCtrl (.outside ctrl) matchCtx?).mpr (by intro h; cases h)
              have hzBf : zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? = true :=
                (zoneEndpointMatches_battlefield_iff_fm board src srcCtrl .battlefield matchCtx?).mpr rfl
              have hpred := evalTriggerPred_forMirrodin_sameAs_this board src srcCtrl
                (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }) none matchCtx?
              simp [hzOut, hzBf, hpred]
            | moved before after evFrom evTo evVerb evActor ew lp meldSec =>
              rw [forMirrodin_usesLookBack]
              by_cases hto : evTo = .battlefield
              · subst hto
                by_cases hfrom : evFrom = .battlefield
                · subst hfrom
                  have hzNot : zoneEndpointMatches board src srcCtrl (.notIn .battlefield) .battlefield matchCtx? = false := by
                    apply Bool.eq_false_iff.mpr
                    intro h
                    exact ((zoneEndpointMatches_notIn_battlefield_iff_fm board src srcCtrl .battlefield matchCtx?).mp h) rfl
                  simp [hzNot]
                · have hneBf : (evFrom != .battlefield) = true := bne_iff_ne.mpr hfrom
                  have hnotEqBf : (evFrom == .battlefield) = false := beq_false_of_ne hfrom
                  have hzFrom : zoneEndpointMatches board src srcCtrl (.notIn .battlefield) evFrom matchCtx? = true :=
                    (zoneEndpointMatches_notIn_battlefield_iff_fm board src srcCtrl evFrom matchCtx?).mpr hfrom
                  have hzTo : zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? = true :=
                    (zoneEndpointMatches_battlefield_iff_fm board src srcCtrl .battlefield matchCtx?).mpr rfl
                  have hneAny : (ZoneEndpointSpec.notIn .battlefield != ZoneEndpointSpec.any) = true := by decide
                  have hpred := evalTriggerPred_forMirrodin_sameAs_this board src srcCtrl
                    (findTriggerEventObj post after) none matchCtx?
                  simp [hneBf, hnotEqBf, hzFrom, hzTo, hneAny, hpred]
              · have hzToFalse : zoneEndpointMatches board src srcCtrl .battlefield evTo matchCtx? = false := by
                  apply Bool.eq_false_iff.mpr
                  intro h
                  exact hto ((zoneEndpointMatches_battlefield_iff_fm board src srcCtrl evTo matchCtx?).mp h)
                simp only [hzToFalse, Bool.and_false, Bool.false_and, Bool.false_eq_true,
                  ↓reduceIte, ite_self]
                cases evTo with
                | battlefield => exact absurd rfl hto
                | _ => rfl
            | ceasedToExist snap =>
              have hnotBf : zoneEndpointMatches board src srcCtrl (.notIn .battlefield) .battlefield matchCtx? = false := by
                apply Bool.eq_false_iff.mpr
                intro h
                exact ((zoneEndpointMatches_notIn_battlefield_iff_fm board src srcCtrl .battlefield matchCtx?).mp h) rfl
              simp [hnotBf]
          | _ => rfl
      dsimp only
      have hyield : ∀ (a b : Option TriggerMatchPayload), a = b →
          (if let some h := a then ForInStep.yield (hits.push h) else ForInStep.yield hits) =
            ForInStep.yield (match b with | some h => hits.push h | none => hits) := by
        intro a b hab
        subst hab
        cases a <;> rfl
      exact hyield _ _ hhit

/-- CR 702.163a / CR 603.6a / CR 603.10: A singleton non-battlefield→battlefield `.moved` event
for `src` (with `after.phasedOut = false` and not suppressed by `eventSuppressedByKarn`) matches
`forMirrodinTrigger` with an exact 1-element payload, uniformly across ANY non-battlefield origin
(stack, hand, graveyard, library, exile, command) and ANY `ZoneVerb`. -/
theorem matchAtomicPattern_forMirrodin_moved_enter_hit (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hnotBf : evFrom ≠ .battlefield)
    (hph : after.phasedOut = false)
    (hnotSup : post.eventSuppressedByKarn
      (GameEvent.rules turn (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause) (some src) = false)
    (hid : (findTriggerEventObj post after).id = src.id) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    let subjObj := findTriggerEventObj post after
    let subjCtrl := (after.controller.orElse (fun _ => board.controllerOf subjObj)).getD after.owner
    matchAtomicPattern pre post #[ev] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? =
      #[{ eventIdx := 0
          cause := some subjObj
          causeIds := #[]
          causeController := some subjCtrl
          lastKnownPower := none
          groupPlayer? := some subjCtrl
          groupSourceId? := some subjObj.id }] := by
  dsimp only
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  have hne : (evFrom != .battlefield) = true := bne_iff_ne.mpr hnotBf
  simp [forMirrodinEnterHitAt, GameEvent.change, hne, hph, hnotSup, hid]

/-- CR 702.163a / CR 111.1 / CR 603.6a: A singleton non-phased-out battlefield `.created` event
for `src` (such as a token Equipment copy with For Mirrodin! entering the battlefield, when not
suppressed by `eventSuppressedByKarn`) matches `forMirrodinTrigger` with an exact 1-element
payload. -/
theorem matchAtomicPattern_forMirrodin_created_hit (pre : GameSnapshot) (post : Game) (board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (obj : EventObject) (ctrl : PlayerId)
    (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hbf : obj.zone = .battlefield)
    (hph : obj.phasedOut = false)
    (hnotSup : post.eventSuppressedByKarn (GameEvent.rules turn (.zone (.created obj ctrl)) cause) (some src) = false)
    (hid : (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }).id = src.id) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    let enterCtrl := obj.controller.getD ctrl
    let entered := findTriggerEventObj board { obj with controller := some enterCtrl }
    matchAtomicPattern pre post #[ev] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? =
      #[{ eventIdx := 0
          cause := some entered
          causeIds := #[]
          causeController := some enterCtrl
          groupPlayer? := some enterCtrl
          groupSourceId? := some entered.id }] := by
  dsimp only
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  have hbeq : (src.id == (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }).id) = true :=
    beq_iff_eq.mpr hid.symm
  have hhit : forMirrodinEnterHitAt post board src 0 (GameEvent.rules turn (.zone (.created obj ctrl)) cause) =
      some {
        eventIdx := 0
        cause := some (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) })
        causeIds := #[]
        causeController := some (obj.controller.getD ctrl)
        groupPlayer? := some (obj.controller.getD ctrl)
        groupSourceId? := some (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }).id } := by
    unfold forMirrodinEnterHitAt
    dsimp only [GameEvent.change]
    have hcond : (obj.zone == .battlefield && !obj.phasedOut &&
        !post.eventSuppressedByKarn (GameEvent.rules turn (.zone (.created obj ctrl)) cause) (some src)) = true := by
      rw [hbf, hph, hnotSup]
      rfl
    rw [hcond]
    simp only [↓reduceIte]
    rw [hbeq]
    rfl
  simp [hhit]

/-- CR 702.26b: A `.moved` event where the permanent enters phased out (`after.phasedOut = true`)
produces `#[]` under `matchAtomicPattern` for `forMirrodinTrigger`. -/
theorem matchAtomicPattern_forMirrodin_moved_phasedOut_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hph : after.phasedOut = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  simp [forMirrodinEnterHitAt, GameEvent.change, hph]

/-- CR 702.26b: A phased-out `.created` event (`obj.phasedOut = true`) produces `#[]` under
`matchAtomicPattern` for `forMirrodinTrigger`. -/
theorem matchAtomicPattern_forMirrodin_created_phasedOut_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (obj : EventObject)
    (ctrl : PlayerId) (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) (hph : obj.phasedOut = true) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  simp [forMirrodinEnterHitAt, GameEvent.change, hph]

/-- CR 101.2 / CR 603.6a: When a `"don't cause abilities to trigger"` effect suppresses an ETB
`.moved` event (`post.eventSuppressedByKarn ev = true`), `matchAtomicPattern` produces `#[]`. -/
theorem matchAtomicPattern_forMirrodin_moved_suppressed_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hsup : post.eventSuppressedByKarn
      (GameEvent.rules turn (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause) (some src) = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  simp [forMirrodinEnterHitAt, GameEvent.change, hsup]

/-- CR 101.2 / CR 603.6a: When a `"don't cause abilities to trigger"` effect suppresses a `.created`
ETB event (`post.eventSuppressedByKarn ev = true`), `matchAtomicPattern` produces `#[]`. -/
theorem matchAtomicPattern_forMirrodin_created_suppressed_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (obj : EventObject)
    (ctrl : PlayerId) (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hsup : post.eventSuppressedByKarn (GameEvent.rules turn (.zone (.created obj ctrl)) cause) (some src) = true) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  simp [forMirrodinEnterHitAt, GameEvent.change, hsup]

/-- CR 702.163a / CR 603.6a: Moving an object to any non-battlefield destination (countered on
stack, discarded from hand, milled from library, exiled, bounced, or dying) produces `#[]` for
`forMirrodinTrigger`. -/
theorem matchAtomicPattern_forMirrodin_nonBattlefieldDest_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evFrom evTo : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) (hnotBf : evTo ≠ .battlefield) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom evTo evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  cases evTo with
  | battlefield => exact absurd rfl hnotBf
  | _ => simp [forMirrodinEnterHitAt, GameEvent.change]

/-- CR 702.163a / CR 603.6a: A `.battlefield`→`.battlefield` `.moved` event does not trigger
`forMirrodinTrigger`. -/
theorem matchAtomicPattern_forMirrodin_battlefieldToBattlefield_empty (pre : GameSnapshot)
    (post : Game) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield .battlefield evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  simp [forMirrodinEnterHitAt, GameEvent.change]

/-- CR 702.163a: Another permanent entering via `.moved` (`(findTriggerEventObj post after).id ≠ src.id`)
produces `#[]` for `forMirrodinTrigger`. -/
theorem matchAtomicPattern_forMirrodin_otherPermanent_moved_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hne : (findTriggerEventObj post after).id ≠ src.id) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  have hbeq : (src.id == (findTriggerEventObj post after).id) = false :=
    beq_false_of_ne (Ne.symm hne)
  simp [forMirrodinEnterHitAt, GameEvent.change, hbeq]

/-- CR 702.163a: Another permanent entering via `.created` produces `#[]` for `forMirrodinTrigger`. -/
theorem matchAtomicPattern_forMirrodin_otherPermanent_created_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (obj : EventObject)
    (ctrl : PlayerId) (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hne : (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }).id ≠ src.id) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  have hbeq : (src.id == (findTriggerEventObj board { obj with controller := some (obj.controller.getD ctrl) }).id) = false :=
    beq_false_of_ne (Ne.symm hne)
  simp [forMirrodinEnterHitAt, GameEvent.change, hbeq]

/-- CR 702.163a: A `.ceasedToExist` event produces `#[]` for `forMirrodinTrigger`. -/
theorem matchAtomicPattern_forMirrodin_ceasedToExist_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (snap : EventObject)
    (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[GameEvent.ceasedToExist turn snap cause] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  simp [forMirrodinEnterHitAt, GameEvent.ceasedToExist, GameEvent.change]

/-- CR 702.26d: Phasing in (`PermanentEvent.phasedIn`) does not trigger `forMirrodinTrigger`. -/
theorem matchAtomicPattern_forMirrodin_phasedIn_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject)
    (indirectly : Bool) (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[GameEvent.phasedIn turn eo indirectly cause] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  simp [forMirrodinEnterHitAt, GameEvent.phasedIn, GameEvent.change]

/-- CR 702.26d: Phasing out (`PermanentEvent.phasedOut`) does not trigger `forMirrodinTrigger`. -/
theorem matchAtomicPattern_forMirrodin_phasedOut_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject)
    (indirectly : Bool) (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[GameEvent.phasedOut turn eo indirectly cause] board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  simp [forMirrodinEnterHitAt, GameEvent.phasedOut, GameEvent.change]

/-- CR 702.163a / CR 603.2c: Across any event batch, the number of `forMirrodinTrigger` hits equals
the exact number of matching non-phased-out, unsuppressed ETB `.moved`/`.created` events for
`src.id`. -/
theorem matchAtomicPattern_forMirrodin_size (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    (matchAtomicPattern pre post batch board src srcCtrl
        KeywordAbility.forMirrodinTrigger KeywordAbility.forMirrodinTrigger.pattern
        controlLostList matchCtx?).size =
      (List.range' 0 batch.size 1).foldl (fun acc i =>
        if (batch[i]?.bind (forMirrodinEnterHitAt post board src i)).isSome then acc + 1 else acc) 0 := by
  rw [matchAtomicPattern_forMirrodin_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_forMirrodin_eq_foldl]
  suffices ∀ (idxs : List Nat) (hits : Array TriggerMatchPayload),
      (idxs.foldl (fun hs i =>
        match batch[i]?.bind (forMirrodinEnterHitAt post board src i) with
        | some h => hs.push h
        | none => hs) hits).size =
      idxs.foldl (fun acc i =>
        if (batch[i]?.bind (forMirrodinEnterHitAt post board src i)).isSome then acc + 1 else acc)
        hits.size by
    exact this (List.range' 0 batch.size 1) #[]
  intro idxs
  induction idxs with
  | nil => intro hits; rfl
  | cons i rest ih =>
    intro hits
    simp only [List.foldl_cons]
    cases h : batch[i]?.bind (forMirrodinEnterHitAt post board src i) with
    | none => simpa using ih hits
    | some p => simpa [Array.size_push] using ih (hits.push p)

/-! ### 6. CR 702.163a / CR 110.1 / CR 113.6 / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Trigger Doubling & Departed-Player Filtering -/

/-- CR 113.6 / CR 702.163a: `forMirrodinTrigger` is active exclusively on the battlefield. -/
theorem forMirrodinTrigger_activeZones_contains_iff (zk : ZoneKind) :
    KeywordAbility.forMirrodinTrigger.activeZones.contains zk = true ↔ zk = .battlefield := by
  unfold KeywordAbility.forMirrodinTrigger Array.contains
  dsimp only
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases zk <;> decide

/-- CR 603.4 / CR 702.163a: `forMirrodinTrigger` has no intervening-if clause, no outer `whenCond`,
and no optional-once-per-turn cap, so `triggerConditionHolds` is unconditionally `true`. -/
theorem triggerConditionHolds_forMirrodin (g : Game) (controller : PlayerId)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller KeywordAbility.forMirrodinTrigger cause source
      causeController = true := by
  simp [triggerConditionHolds, KeywordAbility.forMirrodinTrigger, TriggerPattern.thisEnters,
    TriggerPattern.permanentEnters, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.163a: `extraTriggerCopies` returns `0` for any non-battlefield, non-emblem,
non-spell source. -/
theorem extraTriggerCopies_nonBattlefield_zero_fm (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source causeEv?
    matchedPat? hnotBf hnotEmb hnotSpell

/-- CR 603.2d / CR 702.163a: An attack-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb)`)
contributes `0` extra trigger copies on an ETB `.moved` event—For Mirrodin! is not an attack
trigger. -/
theorem extraTriggerCopies_forMirrodin_attackDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (before after : EventObject) (evFrom : Zone)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter)
    (extra : Nat) (pred : ObjectPred) (minCount : Nat) (thisCombatOnly : Bool) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount thisCombatOnly)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d', p.2 ≠ .gameRule (.extraTrigger oid ex) d') :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some KeywordAbility.forMirrodinTrigger.pattern) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause))
    (some KeywordAbility.forMirrodinTrigger.pattern)
    sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb hsrcBf hperms hstat
    (by simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change])
    hnoEff

/-- CR 603.2d / CR 702.163a: A death-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.permanentDied pred minCount)) incEmb)`) contributes `0`
extra trigger copies on an ETB `.moved` event. -/
theorem extraTriggerCopies_forMirrodin_diedDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (before after : EventObject) (evFrom : Zone)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter)
    (extra : Nat) (pred : ObjectPred) (minCount : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentDied pred minCount)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d', p.2 ≠ .gameRule (.extraTrigger oid ex) d') :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some KeywordAbility.forMirrodinTrigger.pattern) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause))
    (some KeywordAbility.forMirrodinTrigger.pattern)
    sc extra (some (.permanentDied pred minCount)) incEmb hsrcBf hperms hstat
    (by
      cases evFrom <;> simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change])
    hnoEff

/-- CR 603.2d / CR 702.163a: An ETB trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.permanentEntered pred minCount)) incEmb)`, e.g.
*Panharmonicon* / *Elesh Norn, Mother of Machines*) adds at least `extra` extra copies to
For Mirrodin! on a non-phased-out non-battlefield→battlefield `.moved` event when `pred` holds on
`after` and `source` matches `sc`. -/
theorem extraTriggerCopies_forMirrodin_enteredDoubler_moved_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (before after : EventObject) (evFrom : Zone)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter)
    (extra : Nat) (pred : ObjectPred) (minCount : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentEntered pred minCount)) incEmb))])
    (hnotBf : evFrom ≠ .battlefield)
    (hph : after.phasedOut = false)
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject after) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some KeywordAbility.forMirrodinTrigger.pattern) ≥ extra := by
  have hne : (evFrom != .battlefield) = true := bne_iff_ne.mpr hnotBf
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.permanentEntered pred minCount))
      (some (GameEvent.rules turn
        (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause))
      (some KeywordAbility.forMirrodinTrigger.pattern) = true := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change, hne, hph, hpred]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source
    doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause))
    (some KeywordAbility.forMirrodinTrigger.pattern)
    sc extra (some (.permanentEntered pred minCount)) incEmb hsrcBf hnotEmb hperms hstat hev hscope

/-- CR 603.2d / CR 702.163a: An ETB trigger doubler static also adds at least `extra` extra copies
to For Mirrodin! on a non-phased-out battlefield `.created` event (token Equipment copy) when
`pred` holds on `obj` and `source` matches `sc`. -/
theorem extraTriggerCopies_forMirrodin_enteredDoubler_created_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (obj : EventObject) (ctrl : PlayerId)
    (cause : EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred) (minCount : Nat)
    (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentEntered pred minCount)) incEmb))])
    (hbf : obj.zone = .battlefield)
    (hph : obj.phasedOut = false)
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject obj) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    let ev := GameEvent.rules turn (.zone (.created obj ctrl)) cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some KeywordAbility.forMirrodinTrigger.pattern) ≥ extra := by
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.permanentEntered pred minCount))
      (some (GameEvent.rules turn (.zone (.created obj ctrl)) cause))
      (some KeywordAbility.forMirrodinTrigger.pattern) = true := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change, hbf, hph, hpred]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source
    doubler
    (some (GameEvent.rules turn (.zone (.created obj ctrl)) cause))
    (some KeywordAbility.forMirrodinTrigger.pattern)
    sc extra (some (.permanentEntered pred minCount)) incEmb hsrcBf hnotEmb hperms hstat hev hscope

/-- CR 603.2d / CR 702.163a: When an ETB trigger doubler's subject predicate `pred` does not hold
on the entering permanent (for example, a creature-only ETB doubler when a noncreature Equipment
with For Mirrodin! enters), that doubler contributes `0` extra copies. -/
theorem extraTriggerCopies_forMirrodin_enteredDoubler_predFalse_zero (g : Game)
    (controller : PlayerId) (source doubler : GameObject) (turn : Nat) (before after : EventObject)
    (evFrom : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter)
    (extra : Nat) (pred : ObjectPred) (minCount : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentEntered pred minCount)) incEmb))])
    (hpredFalse : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject after) pred = false)
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d', p.2 ≠ .gameRule (.extraTrigger oid ex) d') :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some KeywordAbility.forMirrodinTrigger.pattern) = 0 := by
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.permanentEntered pred minCount))
      (some (GameEvent.rules turn
        (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause))
      (some KeywordAbility.forMirrodinTrigger.pattern) = false := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change, hpredFalse]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source
    doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after evFrom .battlefield evVerb evActor ew lp meldSec)) cause))
    (some KeywordAbility.forMirrodinTrigger.pattern)
    sc extra (some (.permanentEntered pred minCount)) incEmb hsrcBf hperms hstat hev hnoEff

/-- CR 603.2d / CR 702.163a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) adds at least `extra` extra copies for
For Mirrodin!. -/
theorem extraTriggerCopies_forMirrodin_unfilteredDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥
      extra :=
  TriggerCombatShared.extraTriggerCopies_unfilteredDoubler_adds g controller source doubler
    causeEv? matchedPat? sc extra incEmb hsrcBf hnotEmb hperms hstat hscope

/-- CR 603.2d / CR 702.163a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies` for
a battlefield permanent `source`. -/
theorem extraTriggerCopies_forMirrodin_activeEffect_adds (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥
      extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source causeEv?
    matchedPat? eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.163a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when all
candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_fm (g : Game) (wts : Array WaitingTrigger)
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

/-- CR 110.1 / CR 702.26b: An object belongs to `g.battlefield` iff it belongs to
`g.zoneObjects .battlefield` and is not phased out. -/
theorem mem_battlefield_iff_fm (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_fm (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_fm]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

/-! ### 7. CR 702.163a / CR 105.1 / CR 105.2a / CR 111.1–111.3, 111.5 / CR 202.1b / CR 202.2e / CR 202.3a — Printed Rebel Token Realization -/

/-- Exact `CustomTokenSpec` record underlying `TokenSpec.forMirrodinRebel`. -/
def forMirrodinRebelCustomSpec : CustomTokenSpec :=
  { name? := none
    supertypes := #[]
    types := #[.creature]
    subtypes := #[.rebel]
    colors := ColorSet.singleton .red
    power? := some (.const 2)
    toughness? := some (.const 2)
    loyalty? := none
    keywords := #[]
    abilities := #[] }

/-- Exact printed `CardDef` produced when realizing `TokenSpec.forMirrodinRebel`: a 2/2 red Rebel
creature token with no mana cost (`ManaCost.empty`, mana value 0), red color indicator
(`some (ColorSet.singleton .red)`), no keywords, and `isToken = true` (CR 702.163a / CR 105.1 /
CR 105.2a / CR 111.1–111.3 / CR 202.1b / CR 202.2e / CR 202.3a).
Note: `name = "Rebel"` reflects `buildCustomTokenPrinted`'s subtype-only default rather than
CR 111.4's `"Rebel Token"` naming rule. -/
def forMirrodinRebelPrinted : CardDef :=
  { name := "Rebel"
    supertypes := #[]
    types := #[.creature]
    subtypes := #[.rebel]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    loyalty := none
    colorIndicator := some (ColorSet.singleton .red)
    keywords := #[]
    isToken := true }

/-- CR 702.163a / CR 105.1 / CR 105.2a / CR 111.1–111.3, 111.5 / CR 202.1b / CR 202.2e / CR 202.3a:
Exact characteristics of `forMirrodinRebelPrinted` (`name = "Rebel"` is `buildCustomTokenPrinted`'s
subtype-only default, not CR 111.4's `"Rebel Token"`). -/
theorem forMirrodinRebelPrinted_characteristics :
    forMirrodinRebelPrinted.name = "Rebel" ∧
    forMirrodinRebelPrinted.supertypes = #[] ∧
    forMirrodinRebelPrinted.types = #[.creature] ∧
    forMirrodinRebelPrinted.subtypes = #[.rebel] ∧
    forMirrodinRebelPrinted.power = some (.fixed 2) ∧
    forMirrodinRebelPrinted.toughness = some (.fixed 2) ∧
    forMirrodinRebelPrinted.loyalty = none ∧
    forMirrodinRebelPrinted.colorIndicator = some (ColorSet.singleton .red) ∧
    forMirrodinRebelPrinted.colors = ColorSet.singleton .red ∧
    forMirrodinRebelPrinted.colors.contains .red = true ∧
    forMirrodinRebelPrinted.colors.isColorless = false ∧
    forMirrodinRebelPrinted.colors.isMonocolored = true ∧
    forMirrodinRebelPrinted.colors.isMulticolored = false ∧
    forMirrodinRebelPrinted.colors.count = 1 ∧
    forMirrodinRebelPrinted.keywords = #[] ∧
    forMirrodinRebelPrinted.manaCost = ManaCost.empty ∧
    forMirrodinRebelPrinted.manaCost.manaValue = 0 ∧
    forMirrodinRebelPrinted.isToken = true ∧
    forMirrodinRebelPrinted.isInstantOrSorcery = false ∧
    forMirrodinRebelPrinted.subtypes.contains .aura = false ∧
    forMirrodinRebelPrinted.subtypes.contains .equipment = false := by
  have hcols : forMirrodinRebelPrinted.colors = ColorSet.singleton .red := by
    unfold CardDef.colors forMirrodinRebelPrinted KeywordAbility.hasDevoid KeywordAbility.hasSimple
    simp
    rfl
  have hred : forMirrodinRebelPrinted.colors.contains .red = true := by rw [hcols]; rfl
  have hcless : forMirrodinRebelPrinted.colors.isColorless = false := by rw [hcols]; rfl
  have hmono : forMirrodinRebelPrinted.colors.isMonocolored = true := by rw [hcols]; rfl
  have hmulti : forMirrodinRebelPrinted.colors.isMulticolored = false := by rw [hcols]; rfl
  have hcnt : forMirrodinRebelPrinted.colors.count = 1 := by rw [hcols]; rfl
  have his : forMirrodinRebelPrinted.isInstantOrSorcery = false := by
    unfold CardDef.isInstantOrSorcery forMirrodinRebelPrinted
    simp [CardType.isInstantOrSorcery]
  have hnotSub : ∀ (s : CardSubtype), s.englishName ≠ "Rebel" →
      forMirrodinRebelPrinted.subtypes.contains s = false := fun s hs => by
    unfold forMirrodinRebelPrinted Array.contains
    rw [← Array.any_toList]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    cases h : (s == CardSubtype.rebel) with
    | false => rfl
    | true =>
      have heq : s = CardSubtype.rebel := by
        cases ha : s with
        | mk ia =>
          cases hb : CardSubtype.rebel with
          | mk ib =>
            rw [ha, hb] at h
            exact congrArg CardSubtype.mk (eq_of_beq h)
      have hr : CardSubtype.rebel.englishName = "Rebel" :=
        CardSubtype.ofName_englishName "Rebel" (by decide)
      exact absurd (by rw [heq, hr]) hs
  have haura : forMirrodinRebelPrinted.subtypes.contains .aura = false :=
    hnotSub .aura (by
      have hna : CardSubtype.aura.englishName = "Aura" :=
        CardSubtype.ofName_englishName "Aura" (by decide)
      rw [hna]
      decide)
  have hequip : forMirrodinRebelPrinted.subtypes.contains .equipment = false :=
    hnotSub .equipment (by
      have hne : CardSubtype.equipment.englishName = "Equipment" :=
        CardSubtype.ofName_englishName "Equipment" (by decide)
      rw [hne]
      decide)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcols, hred, hcless, hmono, hmulti, hcnt, rfl, rfl, rfl, rfl, his, haura, hequip⟩

/-- `buildCustomTokenPrinted forMirrodinRebelCustomSpec (some 2) (some 2)` equals
`forMirrodinRebelPrinted`. -/
theorem buildCustomTokenPrinted_forMirrodinRebel :
    buildCustomTokenPrinted forMirrodinRebelCustomSpec (some 2) (some 2) =
      forMirrodinRebelPrinted := by
  unfold buildCustomTokenPrinted forMirrodinRebelCustomSpec forMirrodinRebelPrinted
  have hneq : (#[CardSubtype.rebel] == #[CardSubtype.sculpture, CardSubtype.treasure]) = false := by
    decide
  have hname : CardSubtype.rebel.englishName = "Rebel" :=
    CardSubtype.ofName_englishName "Rebel" (by decide)
  have hcol : (ColorSet.singleton .red).isColorless = false := rfl
  simp [hneq, hname, hcol]

/-- Context-independent `customTokenPrinted?` realizes `forMirrodinRebelCustomSpec` to
`some forMirrodinRebelPrinted` for any `x`. -/
theorem customTokenPrinted?_forMirrodinRebel (x : Nat) :
    customTokenPrinted? forMirrodinRebelCustomSpec x = some forMirrodinRebelPrinted := by
  unfold customTokenPrinted?
  exact congrArg some buildCustomTokenPrinted_forMirrodinRebel

/-- `EvalExpr.evalValue` evaluates any constant `.const k` directly to `k`. -/
theorem evalValue_const_fm (g : Game) (env : EvalEnv) (k : Int) :
    EvalExpr.evalValue g env (.const k) = k := by
  unfold EvalExpr.evalValue EvalExpr.evalValueWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.evalValueFuel.eq_def]
  rfl

/-- `resolveCustomTokenPrinted` realizes `forMirrodinRebelCustomSpec` to `forMirrodinRebelPrinted`
independently of `g` and `env`. -/
theorem resolveCustomTokenPrinted_forMirrodinRebel (g : Game) (env : EvalEnv) :
    resolveCustomTokenPrinted g env forMirrodinRebelCustomSpec = forMirrodinRebelPrinted := by
  unfold resolveCustomTokenPrinted
  have h1 : (forMirrodinRebelCustomSpec.power?.map (EvalExpr.evalValue g env)) = some 2 := by
    simp [forMirrodinRebelCustomSpec, evalValue_const_fm]
  have h2 : (forMirrodinRebelCustomSpec.toughness?.map (EvalExpr.evalValue g env)) = some 2 := by
    simp [forMirrodinRebelCustomSpec, evalValue_const_fm]
  rw [h1, h2]
  exact buildCustomTokenPrinted_forMirrodinRebel

/-- CR 702.163a / CR 111.5: `Game.resolveTokenPrinted?` unconditionally resolves
`TokenSpec.forMirrodinRebel` to `some forMirrodinRebelPrinted` for any game state `g`, `x`,
`copyEnv`, and `controller`. -/
theorem resolveTokenPrinted?_forMirrodinRebel (g : Game) (x : Nat) (copyEnv : StoredEvalEnv)
    (controller : PlayerId) :
    g.resolveTokenPrinted? TokenSpec.forMirrodinRebel x copyEnv controller =
      some forMirrodinRebelPrinted := by
  unfold Game.resolveTokenPrinted?
  dsimp only [TokenSpec.forMirrodinRebel, TokenSpec.creature]
  change (let printed := resolveCustomTokenPrinted g _ forMirrodinRebelCustomSpec
    if cardFaceIsInstantOrSorcery printed then none else some printed) = some forMirrodinRebelPrinted
  rw [resolveCustomTokenPrinted_forMirrodinRebel]
  simp [cardFaceIsInstantOrSorcery, CardDef.isInstantOrSorcery, CardDef.splitFaces,
    CardType.isInstantOrSorcery, forMirrodinRebelPrinted]

/-! ### 8. CR 702.163a / CR 111.1–111.3, 111.7 / CR 113.7a / CR 603.3a / CR 614.1a / CR 616.1 / CR 704.5d / CR 800.4b — Resolution Step 1: `.bind` Framing, Rebel Token Creation, Replacements & Zone Reducers -/

/-- CR 702.163a: Stepping `forMirrodinTrigger.effect.body` (`.bind ⟨0⟩ forMirrodinCreateInstr forMirrodinAttachInstr`)
in `stepInterpInstr` allocates a fresh `EffectId`, pushes `.bindClose ⟨0⟩ startIdx id forMirrodinAttachInstr none`
onto the continuation stack, sets `ctx.oneShotEffectId := id`, and queues `#[forMirrodinCreateInstr]`
so the Rebel token is created first and its created object IDs are bound into `⟨0⟩` before
attachment. -/
theorem stepInterpInstr_forMirrodin_bind (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) :
    stepInterpInstr g ctx queue pc stack KeywordAbility.forMirrodinTrigger.effect.body =
      let id : EffectId := ⟨max 1 g.nextEffectId⟩
      let g1 := g.change (.nextEffectId (id.raw + 1))
      let startIdx := g1.events.size
      let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
      let stack := stack.push (.bindClose ⟨0⟩ startIdx id KeywordAbility.forMirrodinAttachInstr none)
      let ctx := { ctx with oneShotEffectId := id }
      (g1, { ctx, queue := #[KeywordAbility.forMirrodinCreateInstr], pc := 0, stack }, false) :=
  stepInterpInstr_bind_create g ctx queue pc stack ⟨0⟩
    (.tokens .you (.const 1) TokenSpec.forMirrodinRebel {}) KeywordAbility.forMirrodinAttachInstr

/-- CR 113.7a / CR 603.3a / CR 800.4b: Evaluating `PlayerExpr.you` under `interpEnv g ctx`
returns `#[ctx.controller]` when `ctx.controller` is still in the game and `#[]` otherwise,
completely independently of `ctx.sourceId` (so the Rebel token is still created under the trigger's
controller even if the Equipment left the battlefield, phased out, lost For Mirrodin!, or changed
control before resolution). -/
theorem evalPlayer_you_interpEnv_fm (g : Game) (ctx : InterpCtx) :
    EvalExpr.evalPlayer g (interpEnv g ctx) .you =
      if g.stillInGame ctx.controller then #[ctx.controller] else #[] := by
  unfold EvalExpr.evalPlayer EvalExpr.evalPlayerWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.evalPlayerFuel.eq_def]
  change EvalExpr.evalPlayerLeaf EvalExpr.fullOps g (interpEnv g ctx)
    (EvalExpr.boardState g (interpEnv g ctx)) .you = _
  have hlb : (interpEnv g ctx).lookBackState? = none := by
    unfold interpEnv EvalEnv.ofInterpCtx
    rfl
  have hctrl : (interpEnv g ctx).controller = ctx.controller := by
    unfold interpEnv EvalEnv.ofInterpCtx
    rfl
  have hst : EvalExpr.boardState g (interpEnv g ctx) = g := by
    simp [EvalExpr.boardState, hlb]
  rw [hst]
  unfold EvalExpr.evalPlayerLeaf
  simp [hctrl]

/-- CR 800.4b / CR 702.163a: When `ctx.controller` has already left the game
(`g.stillInGame ctx.controller = false`), executing For Mirrodin!'s token-creation step in
`execCreate` creates zero tokens and leaves `g` completely unchanged. -/
theorem execCreate_forMirrodin_departed (g : Game) (ctx : InterpCtx)
    (hdep : g.stillInGame ctx.controller = false) :
    execCreate g ctx (.tokens .you (.const 1) TokenSpec.forMirrodinRebel {}) = (g, #[]) := by
  unfold execCreate
  dsimp only
  have hval : (EvalExpr.evalValue g (interpEnv g ctx) (.const 1)).toNat = 1 := by
    rw [evalValue_const_fm]; rfl
  rw [hval]
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    evalPlayer_you_interpEnv_fm, hdep]
  unfold execCreateTokensLoop
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

private theorem execCreateTokensLoop_forMirrodin_singleton (g : Game) (env : EvalEnv)
    (ctx : InterpCtx) (p : PlayerId) (copyEnv : StoredEvalEnv) (cause : EventCause)
    (hlive : g.stillInGame p = true) :
    execCreateTokensLoop g env ctx #[p] 1 TokenSpec.forMirrodinRebel {} #[] copyEnv cause =
      let g1 := g.makeTokenSpecBatched p TokenSpec.forMirrodinRebel 1 ctx.chosenX #[] (some cause)
        copyEnv none none (isEmbalmed := false)
      if g1.sbaPaused || g1.pending != .none then
        (g1, #[])
      else
        (applyAfterTokensEnter g1 env ctx g.events.size p {} cause, #[]) := by
  unfold execCreateTokensLoop
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have hrem : (#[p] : Array PlayerId).extract 1 1 = #[] := rfl
  have hget0 : (#[p] : Array PlayerId)[0]? = some p := rfl
  have hsz : (#[p] : Array PlayerId).size = 1 := rfl
  have hr1 : List.range' 0 1 1 = [0] := rfl
  rw [hsz, hr1]
  simp only [List.forIn_cons, List.forIn_nil, hget0, hlive, hrem,
    Option.isSome_none, Option.bind_none, ite_self,
    Array.isEmpty_empty, Bool.not_true, Bool.and_false, Bool.false_and,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure, bind]
  generalize g.makeTokenSpecBatched p TokenSpec.forMirrodinRebel 1 ctx.chosenX #[] (some cause)
    copyEnv none none false = g1
  by_cases hp : (g1.sbaPaused || g1.pending != .none) = true <;> simp [hp]

/-- CR 702.163a / CR 113.7a / CR 603.3a: For a live controller `ctx.controller`, `execCreate` on
For Mirrodin!'s token-creation step delegates directly to `makeTokenSpecBatched` with
`TokenSpec.forMirrodinRebel`, `count = 1`, empty `EnterMods`, and empty `extraCounters`, followed
(when not paused) by `applyAfterTokensEnter` with empty `EnterMods`. -/
theorem execCreate_forMirrodin_live (g : Game) (ctx : InterpCtx)
    (hlive : g.stillInGame ctx.controller = true) :
    execCreate g ctx (.tokens .you (.const 1) TokenSpec.forMirrodinRebel {}) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let g1 := g.makeTokenSpecBatched ctx.controller TokenSpec.forMirrodinRebel 1 ctx.chosenX #[]
        (some cause) env.toStored none none (isEmbalmed := false)
      if g1.sbaPaused || g1.pending != .none then
        (g1, #[])
      else
        (applyAfterTokensEnter g1 env ctx g.events.size ctx.controller {} cause, #[]) := by
  unfold execCreate
  dsimp only
  have hval : (EvalExpr.evalValue g (interpEnv g ctx) (.const 1)).toNat = 1 := by
    rw [evalValue_const_fm]; rfl
  rw [hval]
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    evalPlayer_you_interpEnv_fm, hlive]
  exact execCreateTokensLoop_forMirrodin_singleton g (interpEnv g ctx) ctx ctx.controller
    (interpEnv g ctx).toStored (interpCause g ctx) hlive

private theorem foldl_fst_preserved_fm {α β γ : Type} (xs : Array α) (init : β × γ)
    (f : β × γ → α → β × γ) (hpres : ∀ acc x, (f acc x).1 = acc.1) :
    (xs.foldl f init).1 = init.1 := by
  rw [← Array.foldl_toList]
  suffices ∀ (l : List α) (acc : β × γ), (l.foldl f acc).1 = acc.1 from this xs.toList init
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, hpres]

/-- With empty `EnterMods` (`{}`), `applyAfterTokensEnter` performs no post-entry mutations; when
a batch is still open or `pending ≠ .none`, it is the exact identity on `g`. -/
theorem applyAfterTokensEnter_emptyMods_of_batch_or_pending_fm (g : Game) (env : EvalEnv)
    (ctx : InterpCtx) (startEventIdx : Nat) (p : PlayerId) (cause : EventCause)
    (hguard : g.currentBatch.isSome = true ∨ g.pending ≠ .none) :
    applyAfterTokensEnter g env ctx startEventIdx p {} cause = g := by
  unfold applyAfterTokensEnter
  dsimp only
  rw [foldl_fst_preserved_fm (g.tokensCreatedSince startEventIdx) (g, false) _ (fun ⟨g0, b0⟩ tid => by
    dsimp only
    cases g0.findObject? tid with
    | none => rfl
    | some tok =>
      dsimp only
      simp only [Bool.false_eq_true, Bool.or_self, Array.isEmpty_empty, Bool.not_true, ↓reduceIte]
      split <;> rfl)]
  have hdel : (({} : EnterMods).delayedAction? == some .exileWhenSourceLeaves) = false := rfl
  simp only [hdel, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases hguard with hbatch | hpend
  · have hnone : g.currentBatch.isNone = false := by
      cases hb : g.currentBatch with
      | none => simp [hb] at hbatch
      | some _ => rfl
    simp [hnone]
  · have hpeq : (g.pending == .none) = false := by
      cases hp : g.pending with
      | none => exact absurd hp hpend
      | _ => rfl
    simp [hpeq]

/-- CR 800.4b / CR 702.163a: `makeTokenSpecBatched` creates no tokens when `p` has left the game
(`g.stillInGame p = false`). -/
theorem makeTokenSpecBatched_forMirrodin_departed (g : Game) (p : PlayerId) (x : Nat)
    (cause : Option EventCause) (copyEnv : StoredEvalEnv) (hdep : g.stillInGame p = false) :
    g.makeTokenSpecBatched p TokenSpec.forMirrodinRebel 1 x #[] cause copyEnv none none false =
      if g.sbaPaused then g else g.change (.recentTokenIds #[]) := by
  unfold makeTokenSpecBatched
  cases g.sbaPaused <;> simp [hdep]

/-- CR 702.163a / CR 111.5: For a live controller `p` and `sbaPaused = false`, `createKindTokens`
on `TokenSpec.forMirrodinRebel` with count `1` unconditionally resolves `forMirrodinRebelPrinted`
and delegates directly to `createToken` with `count := 1`, `tapped := false`, `attacking := false`,
and `extraCounters := #[]`. -/
theorem createKindTokens_forMirrodin_live (g : Game) (p : PlayerId) (x : Nat)
    (resetRecent : Bool) (cause : Option EventCause) (copyEnv : StoredEvalEnv)
    (hnotPaused : g.sbaPaused = false) (hlive : g.stillInGame p = true) :
    g.createKindTokens p TokenSpec.forMirrodinRebel 1 (tapped := false) (attacking := false)
        (attackingTarget := none) (resetRecent := resetRecent) (cause := cause)
        (copyEnv := copyEnv) (x := x) (extraCounters := #[]) (attachToPlayer := none)
        (attachToHost := none) (isEmbalmed := false) =
      let g0 := if resetRecent then g.change (.recentTokenIds #[]) else g
      (g0.createToken p forMirrodinRebelPrinted (tapped := false) (attacking := false)
        (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
        (cause := cause) (count := 1) (attachToPlayer := none) (attachToHost := none)
        (isEmbalmed := false)).1 := by
  unfold createKindTokens
  simp only [hnotPaused, hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show ((1 : Nat) == 0) = false from rfl]
  have hres := resolveTokenPrinted?_forMirrodinRebel
    (if resetRecent then g.change (.recentTokenIds #[]) else g) x
    (if x > 0 then { copyEnv with chosenX := x } else copyEnv) p
  change (match (if resetRecent then g.change (.recentTokenIds #[]) else g).resolveTokenPrinted?
      TokenSpec.forMirrodinRebel x (if x > 0 then { copyEnv with chosenX := x } else copyEnv)
      (controller := p) with
    | none => _
    | some printed => _) = _
  rw [hres]
  rfl

/-- CR 800.4b / CR 702.163a: `createToken` with `g.stillInGame p = false` creates no Rebel token
(only logs the CR 800.4b message, leaving `g.objects` unchanged). -/
theorem createToken_forMirrodin_departed (g : Game) (p : PlayerId) (cause : Option EventCause)
    (hnotPaused : g.sbaPaused = false) (hdep : g.stillInGame p = false) :
    (g.createToken p forMirrodinRebelPrinted (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := 1) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)).1 = g.logMsg "no token is created (CR 800.4b)" := by
  unfold createToken
  simp [hnotPaused, hdep]

/-- Initial `ProposedTokenBatch` constructed by `createToken` for `For Mirrodin!`. -/
def forMirrodinProposedBatch (p : PlayerId) (cause : Option EventCause) : ProposedTokenBatch :=
  { controller := p
    printed := forMirrodinRebelPrinted
    count := 1
    tapped := false
    attacking := false
    attackingTarget := none
    extraCounters := #[]
    attachToPlayer := none
    attachToHost := none
    cause := cause
    isEmbalmed := false }

/-- CR 616.1 / CR 702.163a: When non-commuting token-creation replacements require an affected-player
choice (`replaceTokenBatchesChoice` returns `some (chooser, choices)`), `createToken` pauses via
`promptChooseReplacement` without prematurely creating tokens. -/
theorem createToken_forMirrodin_replacement_pause (g : Game) (p : PlayerId)
    (cause : Option EventCause) (batches : Array ProposedTokenBatch)
    (applied : Array ReplacementId) (chooser : PlayerId) (choices : Array ReplacementId)
    (hnotPaused : g.sbaPaused = false) (hlive : g.stillInGame p = true)
    (hrep : g.replaceTokenBatchesChoice #[forMirrodinProposedBatch p cause] (applyFoodBonus := true) =
      (batches, applied, some (chooser, choices))) :
    (g.createToken p forMirrodinRebelPrinted (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := 1) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)).1 =
      g.promptChooseReplacement chooser choices
        (.createToken p forMirrodinRebelPrinted false false none true #[] true cause 1 none none false) := by
  unfold createToken
  have hproh : g.tokenProhibited p forMirrodinRebelPrinted = false := by
    simp [tokenProhibited, effectiveEnteringFace, enteringBackFaceUpTarget?,
      canEnterTransformedFace, cardFaceIsInstantOrSorcery, CardDef.isInstantOrSorcery,
      CardDef.splitFaces, CardType.isInstantOrSorcery, forMirrodinRebelPrinted]
  simp only [show ((1 : Nat) == 0) = false from rfl, hnotPaused, hlive, hproh, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  unfold forMirrodinProposedBatch at hrep
  simp only [hrep]

/-- CR 614.1a / CR 616.1 / CR 702.163a: When `replaceTokenBatchesChoice` resolves without pausing
(returning `(batches, applied, none)`—covering unmodified `#[forMirrodinProposedBatch p cause]`,
token doublers, extra Food bonuses, and token-type replacements), `createToken` consumes `applied`
and delegates to `createTokenBatches (expandTokenBatches batches)`. -/
theorem createToken_forMirrodin_replacement_applied (g : Game) (p : PlayerId)
    (cause : Option EventCause) (batches : Array ProposedTokenBatch)
    (applied : Array ReplacementId)
    (hnotPaused : g.sbaPaused = false) (hlive : g.stillInGame p = true)
    (hrep : g.replaceTokenBatchesChoice #[forMirrodinProposedBatch p cause] (applyFoodBonus := true) =
      (batches, applied, none)) :
    (g.createToken p forMirrodinRebelPrinted (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := 1) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)) =
      ((g.consumeReplacementOrder applied).recordTokenReplacementUses p applied cause).createTokenBatches (expandTokenBatches batches)
        (attacking := false) (attackingTarget := none) (extraCounters := #[])
        (recordRecent := true) (cause := cause) := by
  unfold createToken
  have hproh : g.tokenProhibited p forMirrodinRebelPrinted = false := by
    simp [tokenProhibited, effectiveEnteringFace, enteringBackFaceUpTarget?,
      canEnterTransformedFace, cardFaceIsInstantOrSorcery, CardDef.isInstantOrSorcery,
      CardDef.splitFaces, CardType.isInstantOrSorcery, forMirrodinRebelPrinted]
  simp only [show ((1 : Nat) == 0) = false from rfl, hnotPaused, hlive, hproh, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  unfold forMirrodinProposedBatch at hrep
  simp only [hrep]

/-- CR 702.163a / CR 614.1a / CR 616.1: Expanding a singleton `ProposedTokenBatch` `#[b]` via
`expandTokenBatches` yields `Array.replicate b.count { b with count := 1 }` — so an unreplaced
For Mirrodin! batch (`count = 1`) expands to 1 unit Rebel batch, and a doubled batch (`count = 2`)
expands to 2 unit Rebel batches. -/
theorem expandTokenBatches_singleton_fm (b : ProposedTokenBatch) :
    expandTokenBatches #[b] = Array.replicate b.count { b with count := 1 } := by
  unfold expandTokenBatches
  dsimp only [Id.run]
  rw [← Array.forIn_toList]
  have htoList : (#[b] : Array ProposedTokenBatch).toList = [b] := rfl
  rw [htoList]
  simp only [List.forIn_cons, List.forIn_nil, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure, bind]
  have hfold := forIn_list_foldl_id_fm (List.range' 0 b.count 1) (#[] : Array ProposedTokenBatch)
    (fun out _ => out.push { b with count := 1 })
  dsimp only [pure] at hfold
  rw [hfold]
  suffices ∀ (k s : Nat) (acc : Array ProposedTokenBatch),
      (List.range' s k 1).foldl (fun out _ => out.push { b with count := 1 }) acc =
        acc ++ Array.replicate k { b with count := 1 } by
    simpa using this b.count 0 #[]
  intro k
  induction k with
  | zero => intro s acc; simp [List.range']
  | succ k ih =>
    intro s acc
    simp only [List.range', List.foldl_cons]
    rw [ih (s + 1) (acc.push { b with count := 1 })]
    apply Array.ext'
    simp [List.replicate_succ]

/-- CR 702.163a / CR 614.1a: Expanding an empty replaced token batch list (e.g. a replacement
reducing created tokens to 0) yields `#[]`. -/
theorem expandTokenBatches_empty_fm : expandTokenBatches #[] = #[] := rfl

private theorem mem_putObject_objects_fm (g : Game) (o : GameObject) :
    o ∈ (g.putObject o).objects := by
  unfold Game.putObject
  let g0 : Game :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  change o ∈ (match h : g0.findObjectIdx? o.id with
    | some i =>
      have hi : i < g0.objects.size := g0.findObjectIdx?_lt o.id i h
      ({ g0 with
        objects := g0.objects.set i o hi
        stateIndex := g0.stateIndex.recordReplace (g0.objects[i]'hi) o i } : Game)
    | none =>
      { g0 with
        objects := g0.objects.push o
        stateIndex := g0.stateIndex.recordInsert o g0.objects.size (by
          dsimp only [g0]; split
          · rename_i hc; exact (beq_iff_eq.mp hc).symm
          · exact (StateIndex.rebuildObjects_objCount _ _).symm) }).objects
  split
  · rename_i i h
    have hi : i < g0.objects.size := g0.findObjectIdx?_lt o.id i h
    have hi' : i < (g0.objects.set i o hi).size := by simp [hi]
    have hmem : (g0.objects.set i o hi)[i]'hi' ∈ g0.objects.set i o hi := Array.getElem_mem hi'
    simpa [Array.getElem_set_self] using hmem
  · exact Array.mem_push_self

private theorem insertIntoZoneList_battlefield_fm (g : Game) (id : ObjectId)
    (libPos : Option LibraryPosition) :
    g.insertIntoZoneList id .battlefield libPos = g := rfl

/-- CR 702.163a / CR 105.1 / CR 105.2a / CR 111.1–111.3: Applying `applyZoneCreatedEvent` for a
For Mirrodin! Rebel token snapshot (`printed = some forMirrodinRebelPrinted`, `zone = .battlefield`,
`token = true`, untapped, face up, phased in, not attacking) materializes a battlefield `GameObject`
owned and controlled by `p` with `printed = forMirrodinRebelPrinted` (2/2 red Rebel creature token,
`isToken = true`, mana value 0), untapped and summoning sick. -/
theorem applyZoneCreatedEvent_forMirrodinRebel (g : Game) (eo : EventObject) (p : PlayerId)
    (evIdx? : Option Nat)
    (hprinted : eo.printed = some forMirrodinRebelPrinted)
    (hzone : eo.zone = .battlefield)
    (howner : eo.owner = p)
    (hctrl : eo.controller = some p)
    (hdefCtrl : eo.defaultController = some p)
    (htok : eo.token = true)
    (htapped : eo.tapped = false)
    (hphased : eo.phasedOut = false)
    (hfd : eo.faceDown = false)
    (hatk : eo.attackingTarget = none)
    (hcnts : eo.counters = #[]) :
    let g' := g.applyZoneCreatedEvent eo p evIdx?
    ∃ obj ∈ g'.objects,
      obj.id = eo.id.getD ⟨g.nextObjectId⟩ ∧
      obj.zone = .battlefield ∧
      obj.owner = p ∧
      obj.controller = some p ∧
      obj.defaultController = some p ∧
      obj.printed = forMirrodinRebelPrinted ∧
      obj.status.tapped = false ∧
      obj.status.summoningSick = true ∧
      obj.status.phasedOut = false ∧
      obj.status.faceDown = false ∧
      obj.status.attackingTarget = none := by
  intro g'
  dsimp only [g']
  unfold applyZoneCreatedEvent
  have hcard : adjustTokenCardDef true eo.toCardDef = forMirrodinRebelPrinted := by
    simp [EventObject.toCardDef, hprinted, adjustTokenCardDef, forMirrodinRebelPrinted]
  simp only [hzone, howner, hctrl, hdefCtrl, htok, htapped, hphased, hfd, hatk, hcnts,
    Zone.toOwnerZone_battlefield, Array.isEmpty_empty, ↓reduceIte, insertIntoZoneList_battlefield_fm]
  exact ⟨_, mem_putObject_objects_fm g _, rfl, rfl, rfl, rfl, rfl, hcard, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 603.3a / CR 702.163a: Putting a For Mirrodin! triggered ability onto the stack via
`applyTriggerQueueEvent` places a fresh stack object recording `controller = some controller`
(the entering Equipment's controller when it entered). -/
theorem applyTriggerQueueEvent_putOnStack_forMirrodin_controller (g : Game)
    (stackObj : ObjectId) (source : EventObject) (controller : PlayerId)
    (spec : StackTriggerSpec) (evIdx? : Option Nat)
    (hfresh : g.findObjectIdx? stackObj = none) :
    let g' := g.applyTriggerQueueEvent (.putOnStack stackObj source controller spec) evIdx?
    ∃ obj ∈ g'.objects,
      obj.id = stackObj ∧ obj.zone = .stack ∧ obj.controller = some controller := by
  intro g'
  dsimp only [g']
  unfold applyTriggerQueueEvent
  simp only [hfresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, mem_putObject_objects_fm g _, rfl, rfl, rfl⟩

/-- CR 111.7 / CR 704.5d: Applying `applyZoneCeasedEvent` for an off-battlefield token with
`eo.id = some tid` on a valid game state with distinct object IDs removes every object with id
`tid` from `g.objects`. -/
theorem applyZoneCeasedEvent_removes_token_fm (g : Game) (eo : EventObject) (tid : ObjectId)
    (hid : eo.id = some tid)
    (hval : g.stateIndex.ObjectsValid g.objects)
    (hdist : DistinctObjectIds g.objects) :
    ∀ o ∈ (g.applyZoneCeasedEvent eo).objects, o.id ≠ tid := by
  unfold applyZoneCeasedEvent
  rw [hid]
  dsimp only
  let g1 : Game :=
    ((match g.findObject? tid with
      | some cur => g.stripFromZoneList tid cur.zone
      | none => g).stripFromZoneList tid eo.zone).prunePerpetualEffects tid
  have hstrip : ∀ (s : Game) (z : Zone),
      (s.stripFromZoneList tid z).objects = s.objects ∧
      (s.stripFromZoneList tid z).stateIndex = s.stateIndex := by
    intro s z
    unfold stripFromZoneList modifyPlayer
    cases z <;> first | exact ⟨rfl, rfl⟩ | (dsimp only; split <;> exact ⟨rfl, rfl⟩)
  have hprune : ∀ (s : Game),
      (s.prunePerpetualEffects tid).objects = s.objects ∧
      (s.prunePerpetualEffects tid).stateIndex = s.stateIndex := by
    intro s
    unfold prunePerpetualEffects
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hg1 : g1.objects = g.objects ∧ g1.stateIndex = g.stateIndex := by
    dsimp only [g1]
    have hp := hprune ((match g.findObject? tid with
      | some cur => g.stripFromZoneList tid cur.zone
      | none => g).stripFromZoneList tid eo.zone)
    have hs2 := hstrip (match g.findObject? tid with
      | some cur => g.stripFromZoneList tid cur.zone
      | none => g) eo.zone
    rw [hp.1, hp.2, hs2.1, hs2.2]
    cases g.findObject? tid with
    | none => exact ⟨rfl, rfl⟩
    | some cur => exact hstrip g cur.zone
  have hval1 : g1.stateIndex.ObjectsValid g1.objects := by
    rw [hg1.1, hg1.2]; exact hval
  have hdist1 : DistinctObjectIds g1.objects := by
    rw [hg1.1]; exact hdist
  have hnot := removeObjectById_not_hasObject (g := g1) tid hval1 hdist1
  rw [hasObject_iff_mem (removeObjectById_preserves_objectsValid tid hval1 hdist1)
    (removeObjectById_preserves_distinctIds tid hdist1)] at hnot
  intro o ho hoid
  exact hnot ⟨o, ho, hoid⟩

/-- CR 702.163a: Resuming `.bindClose ⟨0⟩ startEventIdx stepEffectId forMirrodinAttachInstr override?`
in `stepInterpCont` summarizes the token-creation step outcome, binds it under `⟨0⟩`, updates
`oneShotEffectId`, and queues `#[KeywordAbility.forMirrodinAttachInstr]` for Step 2 (Equipment
attachment). -/
theorem stepInterpCont_forMirrodin_bindClose (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (startEventIdx : Nat) (stepEffectId : EffectId) (override? : Option StepOutcome) :
    stepInterpCont g ctx queue pc stack
        (.bindClose ⟨0⟩ startEventIdx stepEffectId KeywordAbility.forMirrodinAttachInstr override?) =
      let outcome := g.summarizeStepOutcome startEventIdx stepEffectId override? (controller? := some ctx.controller)
      let g := g.change (.bindStepOutcome ⟨0⟩ outcome)
      let (g, ctx) :=
        if g.currentResolvingContext?.isSome then
          let id : EffectId := ⟨max 1 g.nextEffectId⟩
          (g.change (.nextEffectId (id.raw + 1)), { ctx with oneShotEffectId := id })
        else (g, { ctx with oneShotEffectId := ⟨0⟩ })
      (g, { ctx, queue := #[KeywordAbility.forMirrodinAttachInstr], pc := 0, stack }) :=
  stepInterpCont_bindClose_permanent g ctx queue pc stack ⟨0⟩ startEventIdx stepEffectId
    (.attach .this (.stepObjects ⟨0⟩) true) override?

/-! ### 9. CR 702.163a / CR 115.10a / CR 301.5c / CR 400.7 / CR 609.3 / CR 613.7e / CR 700.7 / CR 701.3a–b / CR 702.16d / CR 702.26b / CR 702.151 / CR 800.4g — Resolution Step 2: Equipment Attachment Legality, Pool Selection & Attach Reducers -/

/-- CR 301.5c / CR 701.3a–b / CR 702.16d / CR 115.10a: Exact characterization of
`Game.canAttachSourceTo` for a non-battle, non-creature, non-Aura Equipment `src`: it can attach
to `host` iff both are phased in on the battlefield, `src.id ≠ host.id`, `host` is a creature, and
`host` does not have protection from `src` (completely independent of Shroud and Hexproof because
attachment from For Mirrodin! does not target). -/
theorem canAttachSourceTo_equipment_iff_fm (g : Game) (src host : GameObject)
    (hnotBattle : g.isBattle src = false)
    (hnotCreature : g.isCreature src = false)
    (hnotAura : g.isAura src = false)
    (hequip : g.isEquipment src = true)
    (hnotFort : g.isFortification src = false) :
    g.canAttachSourceTo src host = true ↔
      src.isOnBattlefield = true ∧
      host.isOnBattlefield = true ∧
      src.id ≠ host.id ∧
      g.isCreature host = true ∧
      g.protectedFrom host src = false := by
  unfold canAttachSourceTo
  simp only [hnotBattle, hnotCreature, hnotAura, hequip, hnotFort, Bool.false_eq_true, ↓reduceIte,
    Bool.or_false, Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true,
    Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', and_assoc]

/-- CR 301.5c / CR 301.6 / CR 701.3a–b / CR 702.16d / CR 702.151: Exact characterization of
`Game.canAttachSourceTo` for a non-battle creature `src` (such as an animated Equipment): it can
attach to `host` iff both are phased in on the battlefield, `src.id ≠ host.id`, `src` is a
non-Fortification Equipment with Reconfigure (`KeywordAbility.hasReconfigure`), `host` is a
creature, and `host` does not have protection from `src`. -/
theorem canAttachSourceTo_creature_equipment_iff_fm (g : Game) (src host : GameObject)
    (hnotBattle : g.isBattle src = false)
    (hcreature : g.isCreature src = true) :
    g.canAttachSourceTo src host = true ↔
      src.isOnBattlefield = true ∧
      host.isOnBattlefield = true ∧
      src.id ≠ host.id ∧
      g.isEquipment src = true ∧
      g.isFortification src = false ∧
      KeywordAbility.hasReconfigure (g.currentKeywords src) = true ∧
      g.isCreature host = true ∧
      g.protectedFrom host src = false := by
  unfold canAttachSourceTo
  simp only [hnotBattle, hcreature, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', and_assoc]

/-- CR 301.5c: An Equipment that is also a creature without Reconfigure cannot attach to any
creature. -/
theorem canAttachSourceTo_animated_equipment_noReconfigure_false_fm (g : Game)
    (src host : GameObject)
    (hcreature : g.isCreature src = true)
    (hnoReconf : KeywordAbility.hasReconfigure (g.currentKeywords src) = false) :
    g.canAttachSourceTo src host = false := by
  unfold canAttachSourceTo
  cases g.isBattle src <;> simp [hcreature, hnoReconf]

/-- CR 301.5c / CR 301.6 / CR 700.7 / CR 701.3b: A permanent that is neither an Equipment, a
Fortification, nor an Aura cannot attach to any object (so a non-Equipment permanent with For
Mirrodin! creates the Rebel token without attaching). -/
theorem canAttachSourceTo_nonEquipment_nonAura_false_fm (g : Game) (src host : GameObject)
    (hnotEquip : g.isEquipment src = false)
    (hnotFort : g.isFortification src = false)
    (hnotAura : g.isAura src = false) :
    g.canAttachSourceTo src host = false := by
  unfold canAttachSourceTo
  cases g.isBattle src <;> cases g.isCreature src <;>
    simp [hnotEquip, hnotFort, hnotAura]

/-- CR 702.16d / CR 701.3a–b: An Equipment or Fortification cannot attach to a permanent that has
protection from it (e.g., protection from artifacts, red, or Equipment). -/
theorem canAttachSourceTo_equipment_protected_false_fm (g : Game) (src host : GameObject)
    (hnotAura : g.isAura src = false)
    (hprot : g.protectedFrom host src = true) :
    g.canAttachSourceTo src host = false := by
  unfold canAttachSourceTo
  cases g.isBattle src <;> cases g.isCreature src <;> cases g.isEquipment src <;>
    cases g.isFortification src <;> simp [hnotAura, hprot]

/-- CR 301.5c: An Equipment (or any object) cannot attach to itself. -/
theorem canAttachSourceTo_self_false_fm (g : Game) (src : GameObject) :
    g.canAttachSourceTo src src = false := by
  unfold canAttachSourceTo
  simp

/-- CR 301.5c / CR 301.6 / CR 701.3a–b: A non-Aura, non-Fortification Equipment cannot attach to a
noncreature permanent (such as an extra Food or Treasure token created by a replacement effect). -/
theorem canAttachSourceTo_equipment_nonCreature_host_false_fm (g : Game) (src host : GameObject)
    (hnotAura : g.isAura src = false)
    (hnotFort : g.isFortification src = false)
    (hnotCrHost : g.isCreature host = false) :
    g.canAttachSourceTo src host = false := by
  unfold canAttachSourceTo
  cases g.isBattle src <;> cases g.isCreature src <;> cases g.isEquipment src <;>
    simp [hnotAura, hnotFort, hnotCrHost]

/-- CR 400.7 / CR 702.26b: An off-battlefield or phased-out object (`src.isOnBattlefield = false`)
cannot attach. -/
theorem canAttachSourceTo_offBattlefield_src_false_fm (g : Game) (src host : GameObject)
    (hoff : src.isOnBattlefield = false) :
    g.canAttachSourceTo src host = false := by
  unfold canAttachSourceTo
  simp [hoff]

/-- CR 400.7 / CR 702.26b: No object can attach to an off-battlefield or phased-out host
(`host.isOnBattlefield = false`). -/
theorem canAttachSourceTo_offBattlefield_host_false_fm (g : Game) (src host : GameObject)
    (hoff : host.isOnBattlefield = false) :
    g.canAttachSourceTo src host = false := by
  unfold canAttachSourceTo
  simp [hoff]

/-- CR 701.3b / CR 613.7e: If `src` is already attached to `host.id`, `attachSourceTo` does nothing
(preserving its existing attachment timestamp and emitting no event). -/
theorem attachSourceTo_alreadyAttached_noop_fm (g : Game) (src host : GameObject)
    (cause : Option EventCause := none)
    (hsrc : g.findObject? src.id = some src)
    (hhost : g.findObject? host.id = some host)
    (halready : src.attachedTo = some host.id) :
    g.attachSourceTo src host cause = g := by
  unfold attachSourceTo
  rw [hsrc, hhost]
  simp [halready]

/-- CR 701.3b: If `g.canAttachSourceTo src host = false`, `attachSourceTo` does nothing and the
Equipment does not move. -/
theorem attachSourceTo_illegal_noop_fm (g : Game) (src host : GameObject)
    (cause : Option EventCause := none)
    (hsrc : g.findObject? src.id = some src)
    (hhost : g.findObject? host.id = some host)
    (hill : g.canAttachSourceTo src host = false) :
    g.attachSourceTo src host cause = g := by
  unfold attachSourceTo
  rw [hsrc, hhost]
  simp [hill]

/-- CR 400.7 / CR 609.3: If `src` is no longer present in `g`, `attachSourceTo` leaves `g`
unchanged. -/
theorem attachSourceTo_missing_src_noop_fm (g : Game) (src host : GameObject)
    (cause : Option EventCause := none)
    (hmiss : g.findObject? src.id = none) :
    g.attachSourceTo src host cause = g := by
  unfold attachSourceTo
  rw [hmiss]

/-- CR 400.7 / CR 609.3: If `host` is no longer present in `g`, `attachSourceTo` leaves `g`
unchanged. -/
theorem attachSourceTo_missing_host_noop_fm (g : Game) (src host : GameObject)
    (cause : Option EventCause := none)
    (hmiss : g.findObject? host.id = none) :
    g.attachSourceTo src host cause = g := by
  unfold attachSourceTo
  rw [hmiss]
  cases g.findObject? src.id <;> rfl

/-- CR 701.3a / CR 702.163a: When both `src` and `host` are live in `g`, `src` is not already
attached to `host.id`, and `g.canAttachSourceTo src host = true`, `attachSourceTo` records
`GameEvent.attached g.turnNumber (g.snapshot src) host.id (previous := src.attachedTo)` and logs
the attachment message. -/
theorem attachSourceTo_legal_records_attached_fm (g : Game) (src host : GameObject)
    (cause : Option EventCause := none)
    (hsrc : g.findObject? src.id = some src)
    (hhost : g.findObject? host.id = some host)
    (hne : src.attachedTo ≠ some host.id)
    (hlegal : g.canAttachSourceTo src host = true)
    (hnoCraft : (((g.record (GameEvent.attached g.turnNumber (g.snapshot src) host.id
      (previous := src.attachedTo)
      (cause := g.resolveOptionalCause cause (fallbackSrc := some src.id) (fallbackCtrl := g.controllerOf src)))).findObject?
      src.id).getD src).status.craftedWith = #[])
    (hnoStat :
      let effCause := g.resolveOptionalCause cause (fallbackSrc := some src.id) (fallbackCtrl := g.controllerOf src)
      let g1 := g.record (GameEvent.attached g.turnNumber (g.snapshot src) host.id (previous := src.attachedTo) (cause := effCause))
      let srcObj := (g1.findObject? src.id).getD src
      let hostObj := (g1.findObject? host.id).getD host
      (g1.logMsg s!"{g1.name srcObj} attaches to {g1.name hostObj}").staticAbilities srcObj = #[]) :
    g.attachSourceTo src host cause =
      let effCause := g.resolveOptionalCause cause (fallbackSrc := some src.id) (fallbackCtrl := g.controllerOf src)
      let g1 := g.record (GameEvent.attached g.turnNumber (g.snapshot src) host.id (previous := src.attachedTo) (cause := effCause))
      let srcObj := (g1.findObject? src.id).getD src
      let hostObj := (g1.findObject? host.id).getD host
      g1.logMsg s!"{g1.name srcObj} attaches to {g1.name hostObj}" := by
  unfold attachSourceTo
  rw [hsrc, hhost]
  have hbeq : (src.attachedTo == some host.id) = false := by
    cases hat : src.attachedTo with
    | none => rfl
    | some aid =>
      apply Bool.eq_false_iff.mpr
      intro h
      have haid : aid = host.id := by
        cases h' : (aid == host.id) with
        | true => exact beq_iff_eq.mp h'
        | false =>
          change (aid == host.id) = true at h
          rw [h'] at h
          exact Bool.noConfusion h
      exact hne (by rw [hat, haid])
  dsimp only at hnoStat
  simp [hbeq, hlegal, hnoCraft, hnoStat]

/-- CR 609.3 / CR 702.163a: In For Mirrodin! Step 2, if no live battlefield hosts were bound in
`⟨0⟩` (e.g. token creation was replaced to zero or all created tokens left the battlefield),
`execPermanent` on `forMirrodinAttachInstr` is a clean no-op returning `(g, none, #[])`. -/
theorem execPermanent_forMirrodin_attach_noHosts_noop (g : Game) (ctx : InterpCtx)
    (hnoHosts : ((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield))[0]? = none) :
    execPermanent g ctx (.attach .this (.stepObjects ⟨0⟩) true) = (g, none, #[]) := by
  rw [execPermanent_attach_this_stepObjects_pool]
  simp [hnoHosts]

/-- CR 400.7 / CR 609.3 / CR 702.26b / CR 702.163a: In For Mirrodin! Step 2, if the Equipment is no
longer phased in on the battlefield (destroyed, bounced, exiled, blinked into a new object, or
phased out before resolution), `execPermanent` is a clean no-op returning `(g, none, #[])` (leaving
the already-created Rebel token on the battlefield unattached). -/
theorem execPermanent_forMirrodin_attach_noEquipment_noop (g : Game) (ctx : InterpCtx)
    (hnoAtt : ((resolveLiveObjects g (interpEnv g ctx) .this).filter (·.isOnBattlefield))[0]? = none) :
    execPermanent g ctx (.attach .this (.stepObjects ⟨0⟩) true) = (g, none, #[]) := by
  rw [execPermanent_attach_this_stepObjects_pool]
  dsimp only
  cases ((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield))[0]? with
  | none => rfl
  | some _ => simp [hnoAtt]

/-- CR 301.5c / CR 700.7 / CR 701.3b / CR 702.16d / CR 702.163a: In For Mirrodin! Step 2, if
created battlefield tokens exist and the Equipment is live on the battlefield, but ZERO created
tokens pass `Game.canAttachSourceTo att ·` (e.g. non-Equipment, animated creature-Equipment without
Reconfigure, noncreature replacement tokens, or hosts with protection from the Equipment),
`execPermanent` is a clean no-op with zero bogus prompt. -/
theorem execPermanent_forMirrodin_attach_noLegalHosts_noop (g : Game) (ctx : InterpCtx)
    (h0 att : GameObject)
    (hHost : ((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield))[0]? = some h0)
    (hAtt : ((resolveLiveObjects g (interpEnv g ctx) .this).filter (·.isOnBattlefield))[0]? = some att)
    (hNoLegal : (((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield)).filter (g.canAttachSourceTo att ·))[0]? = none) :
    execPermanent g ctx (.attach .this (.stepObjects ⟨0⟩) true) = (g, none, #[]) := by
  rw [execPermanent_attach_this_stepObjects_pool]
  dsimp only
  rw [hHost]
  dsimp only
  rw [hAtt]
  dsimp only
  rw [hNoLegal]

/-- CR 702.163a / CR 301.5c / CR 701.3a: In For Mirrodin! Step 2, when exactly one created token
passes `Game.canAttachSourceTo att ·` (`legalHosts = #[soleHost]`—covering both the normal single
Rebel token and replacement effects like an extra noncreature Food token filtered out by
`canAttachSourceTo`), `execPermanent` attaches immediately via `g.attachSourceToWithExpiry att soleHost` with
zero prompt and zero continuations. -/
theorem execPermanent_forMirrodin_attach_soleLegalHost (g : Game) (ctx : InterpCtx)
    (h0 att soleHost : GameObject)
    (hHost : ((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield))[0]? = some h0)
    (hAtt : ((resolveLiveObjects g (interpEnv g ctx) .this).filter (·.isOnBattlefield))[0]? = some att)
    (hSole : ((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield)).filter (g.canAttachSourceTo att ·) = #[soleHost]) :
    execPermanent g ctx (.attach .this (.stepObjects ⟨0⟩) true) =
      (g.attachSourceToWithExpiry att soleHost, none, #[]) := by
  rw [execPermanent_attach_this_stepObjects_pool]
  simp [hHost, hAtt, hSole]

/-- CR 301.5c / CR 702.163a: In For Mirrodin! Step 2, when multiple created tokens pass
`Game.canAttachSourceTo att ·` (e.g. a token doubler created two Rebel tokens) and the chooser
(the Equipment's current controller when `g.isEquipment att`, else `ctx.controller`) is still in
the game, `execPermanent` prompts that chooser to pick exactly one creature from `legalHosts` via
`Pending.chooseObjects` and pushes `.onObjectsChoice (.attachObjectToChosen att.id)`. -/
theorem execPermanent_forMirrodin_attach_multiLegalHosts_prompts (g : Game) (ctx : InterpCtx)
    (h0 att firstLegal : GameObject)
    (hHost : ((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield))[0]? = some h0)
    (hAtt : ((resolveLiveObjects g (interpEnv g ctx) .this).filter (·.isOnBattlefield))[0]? = some att)
    (hFirst : (((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield)).filter (g.canAttachSourceTo att ·))[0]? = some firstLegal)
    (hGt1 : (((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield)).filter (g.canAttachSourceTo att ·)).size > 1)
    (hLiveChooser : g.stillInGame (if g.isEquipment att || g.isFortification att then (g.controllerOf att).getD ctx.controller else ctx.controller) = true) :
    let hosts := (resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield)
    let legalHosts := hosts.filter (g.canAttachSourceTo att ·)
    let chooser := if g.isEquipment att || g.isFortification att then (g.controllerOf att).getD ctx.controller else ctx.controller
    let hostKind := if g.isFortification att && !g.isEquipment att then "land" else "creature"
    execPermanent g ctx (.attach .this (.stepObjects ⟨0⟩) true) =
      (g.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := legalHosts.map (·.id)
          prompt := s!"choose a {hostKind} to attach {g.name att} to"
          policy := .range 1 1 false
          defaultPick := .first 1
          action := .resumeInterp
          liveZone? := some .battlefield
        })
        s!"{g.playerName chooser} chooses a {hostKind} to attach {g.name att} to",
       none,
       #[.onObjectsChoice (.attachObjectToChosen att.id)]) := by
  dsimp only
  rw [execPermanent_attach_this_stepObjects_pool]
  dsimp only
  rw [hHost]
  dsimp only
  rw [hAtt]
  dsimp only
  rw [hFirst]
  dsimp only
  have hne1 : ((((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield)).filter (g.canAttachSourceTo att ·)).size == 1) = false :=
    beq_false_of_ne (Nat.ne_of_gt hGt1)
  rw [hne1, hLiveChooser]
  rfl

/-- CR 800.4g / CR 301.5c / CR 301.6 / CR 702.163a: When multiple legal hosts exist but the attachment
chooser has left the game (`g.stillInGame chooser = false`), `execPermanent` skips the prompt and
safely no-ops (reflecting the documented CR 800.4g gap where departed non-cost object choices are
skipped rather than handing the choice to a replacement player). -/
theorem execPermanent_forMirrodin_attach_multiLegalHosts_departed_noop (g : Game) (ctx : InterpCtx)
    (h0 att firstLegal : GameObject)
    (hHost : ((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield))[0]? = some h0)
    (hAtt : ((resolveLiveObjects g (interpEnv g ctx) .this).filter (·.isOnBattlefield))[0]? = some att)
    (hFirst : (((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield)).filter (g.canAttachSourceTo att ·))[0]? = some firstLegal)
    (hGt1 : (((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield)).filter (g.canAttachSourceTo att ·)).size > 1)
    (hDepChooser : g.stillInGame (if g.isEquipment att || g.isFortification att then (g.controllerOf att).getD ctx.controller else ctx.controller) = false) :
    execPermanent g ctx (.attach .this (.stepObjects ⟨0⟩) true) = (g, none, #[]) := by
  rw [execPermanent_attach_this_stepObjects_pool]
  dsimp only
  rw [hHost]
  dsimp only
  rw [hAtt]
  dsimp only
  rw [hFirst]
  dsimp only
  have hne1 : ((((resolveLiveObjects g (interpEnv g ctx) (.stepObjects ⟨0⟩)).filter (·.isOnBattlefield)).filter (g.canAttachSourceTo att ·)).size == 1) = false :=
    beq_false_of_ne (Nat.ne_of_gt hGt1)
  rw [hne1, hDepChooser]
  rfl

/-- CR 702.163a / CR 301.5c / CR 701.3a: Resuming `.onObjectsChoice (.attachObjectToChosen attId)`
with a chosen host ID `hostId` attaches `liveAtt` to `liveHost` via `g.attachSourceToWithExpiry` when both
objects remain phased in on the battlefield. -/
theorem stepInterpCont_forMirrodin_attachObjectToChosen_live (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (attId hostId : ObjectId) (liveAtt liveHost : GameObject) (extraIds : Array ObjectId)
    (hHost : g.findObject? hostId = some liveHost)
    (hAtt : g.findObject? attId = some liveAtt)
    (hAttBf : liveAtt.isOnBattlefield = true)
    (hHostBf : liveHost.isOnBattlefield = true) :
    stepInterpCont g ctx queue pc stack
        (.onObjectsChoice (.attachObjectToChosen attId) (some (#[hostId] ++ extraIds))) =
      (g.attachSourceToWithExpiry liveAtt liveHost, { ctx, queue, pc, stack }) := by
  rw [stepInterpCont_onObjectsChoice_attachObjectToChosen]
  have h0 : (#[hostId] ++ extraIds)[0]? = some hostId := by
    simp [Array.getElem?_append]
  simp [h0, hHost, hAtt, hAttBf, hHostBf]

/-- CR 400.7 / CR 702.26b: Resuming `.onObjectsChoice (.attachObjectToChosen attId)` when the
Equipment is absent or no longer phased in on the battlefield leaves `g` unchanged. -/
theorem stepInterpCont_forMirrodin_attachObjectToChosen_attDeparted_noop (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (attId : ObjectId) (chosen? : Option (Array ObjectId))
    (hDep : ∀ o, g.findObject? attId = some o → o.isOnBattlefield = false) :
    stepInterpCont g ctx queue pc stack
        (.onObjectsChoice (.attachObjectToChosen attId) chosen?) =
      (g, { ctx, queue, pc, stack }) := by
  rw [stepInterpCont_onObjectsChoice_attachObjectToChosen]
  dsimp only
  cases (chosen?.getD #[])[0]?.bind g.findObject? with
  | none => rfl
  | some liveHost =>
    cases hatt : g.findObject? attId with
    | none => rfl
    | some liveAtt =>
      simp [hDep liveAtt hatt]

/-- CR 701.3a / CR 613.7e / CR 702.163a: Applying `PermanentEvent.attached attachment host prev`
via `applyPermanentAttachEvent` when `findEventObjectIdx? g attachment.id = some i` sets
`attachedTo := some host`, clears `attachedToPlayer := none`, increments `timestamp := g.timestamp + 1`
(CR 613.7e), records `attachedEventIdx := evIdx?.map (host, ·)`, preserves the Equipment's other
fields (`id`, `zone`, `owner`, `controller`, `printed`, `status`), and leaves every other object
`j ≠ i` unchanged. -/
theorem applyPermanentAttachEvent_attached_updates_fm (g : Game) (attachment : EventObject)
    (host : ObjectId) (prev : Option ObjectId) (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g attachment.id = some i) :
    let g' := g.applyPermanentAttachEvent (.attached attachment host prev) evIdx?
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt attachment.id i hidx
    have hi' : i < g'.objects.size := by
      dsimp only [g']
      unfold applyPermanentAttachEvent
      dsimp only
      split
      · next j hj =>
        rw [hidx] at hj
        cases hj
        simp [Game.setObjectAt, hi]
      · next hnone =>
        rw [hidx] at hnone
        cases hnone
    g'.timestamp = g.timestamp + 1 ∧
    g'.objects.size = g.objects.size ∧
    (g'.objects[i]'hi').attachedTo = some host ∧
    (g'.objects[i]'hi').attachedToPlayer = none ∧
    (g'.objects[i]'hi').timestamp = g.timestamp + 1 ∧
    (g'.objects[i]'hi').attachedEventIdx = evIdx?.map (host, ·) ∧
    (g'.objects[i]'hi').id = (g.objects[i]'hi).id ∧
    (g'.objects[i]'hi').zone = (g.objects[i]'hi).zone ∧
    (g'.objects[i]'hi').owner = (g.objects[i]'hi).owner ∧
    (g'.objects[i]'hi').controller = (g.objects[i]'hi).controller ∧
    (g'.objects[i]'hi').printed = (g.objects[i]'hi).printed ∧
    (g'.objects[i]'hi').status = (g.objects[i]'hi).status ∧
    (∀ (j : Nat) (hj : j < g.objects.size) (hj' : j < g'.objects.size),
      j ≠ i → g'.objects[j]'hj' = g.objects[j]'hj) := by
  intro g' hi hi'
  have hg' : g' =
      { g.setObjectAt i { g.objects[i]'hi with
          attachedTo := some host
          attachedToPlayer := none
          timestamp := g.timestamp + 1
          attachedEventIdx := evIdx?.map (host, ·) } hi rfl rfl with
        timestamp := g.timestamp + 1 } := by
    dsimp only [g']
    unfold applyPermanentAttachEvent
    dsimp only
    split
    · next j hj =>
      rw [hidx] at hj
      cases hj
      rfl
    · next hnone =>
      rw [hidx] at hnone
      cases hnone
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg']
  · simp [hg', Game.setObjectAt]
  · simp [hg', Game.setObjectAt]
  · simp [hg', Game.setObjectAt]
  · simp [hg', Game.setObjectAt]
  · simp [hg', Game.setObjectAt]
  · simp [hg', Game.setObjectAt]
  · simp [hg', Game.setObjectAt]
  · simp [hg', Game.setObjectAt]
  · simp [hg', Game.setObjectAt]
  · simp [hg', Game.setObjectAt]
  · simp [hg', Game.setObjectAt]
  · intro j hj hj' hne
    simp [hg', Game.setObjectAt, Array.getElem_set_ne hi hj (Ne.symm hne)]

/-- CR 701.3a: Applying `PermanentEvent.attached` when `attachment.id` is not present in `g`
leaves `g` completely unchanged. -/
theorem applyPermanentAttachEvent_attached_missing_noop_fm (g : Game) (attachment : EventObject)
    (host : ObjectId) (prev : Option ObjectId) (evIdx? : Option Nat)
    (hmiss : findEventObjectIdx? g attachment.id = none) :
    g.applyPermanentAttachEvent (.attached attachment host prev) evIdx? = g := by
  unfold applyPermanentAttachEvent
  dsimp only
  split
  · next j hj =>
    rw [hmiss] at hj
    cases hj
  · rfl

end Game
end Mtg.Engine
