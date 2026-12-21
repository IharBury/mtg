import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.Interpreter.InstrStep
import Mtg.Engine.Proofs.StateIndex
import Mtg.Engine.Proofs.RulesAfterlifeLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.135 Afterlife Look-Back Dies Trigger, Doubling, Spirit Token & Resolution Proofs (`Mtg.Engine.Proofs.RulesAfterlife`)

Re-exports `Mtg.Engine.Proofs.RulesAfterlifeLayer6` (CR 702.135a AST / `CountedKeyword.afterlife`
& `ParamKeywordTag.counted .afterlife` metadata and parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `afterlifeTrigger n` / `TokenSpec.afterlifeSpirit` specification /
Layer-3 text-change invariance, CR 702.135b cumulative keyword multiplicity &
`expandedKeywordTriggers` bijection with `afterlifeValues`, CR 122.1b absence of afterlife keyword
counters, and CR 113.6 / 113.7a / 305.7 / 613.1f / 708.2a Layer-6 / LKI / face-down / snapshot
consistency) and proves the full CR 702.135a–b runtime look-back dies trigger, zone-move
exclusion, doubling, departed-player, printed Spirit token realization, resolution dispatch,
CR 616.1 token-creation replacement, and zone-reducer semantics (`Game/TriggerMatch/Patterns.lean`,
`Game/TriggerMatch/Match.lean`, `Game/State/ZoneReducers.lean`, `Game/Tokens.lean`,
`Game/Interpreter/Common.lean`, `Game/Interpreter/Permanent.lean`,
`Game/Interpreter/InstrStep.lean`):

- **CR 702.135a / CR 400.3 / CR 603.2 / CR 603.2c / CR 603.6c / CR 603.10a / CR 700.4 /
  CR 702.26b,d / CR 713.8 (Look-back dies trigger pattern matching & `BatchEventMask`)**:
  - `(afterlifeTrigger n).pattern.flattenDisjuncts` yields the single unconditional
    (`whenConds = #[]`), look-back (`usesLookBack = true`, CR 603.6c / 603.10a), non-attack
    (`isAttackTrigger = false`) atomic pattern
    `.zoneChange (.sameAs .this) .battlefield .graveyard`.
  - `patternCouldMatchMask` tests `m.hasZoneLeave`, and `(BatchEventMask.ofBatch batch hcl).hasZoneLeave = true`
    iff `batch` contains either a non-phased-out battlefield-leaving `.moved` event or a
    non-phased-out battlefield `.ceasedToExist` event—so phased-out leaves (CR 702.26b), phasing out
    (CR 702.26d), token creation, non-battlefield graveyard moves (discard / mill / countered spell),
    combat events, damage, life loss, and spell casting never activate `hasZoneLeave`.
  - Exact `zoneEndpointMatches` characterizations for `.battlefield` and `.graveyard` (matching any
    graveyard owner `gOwner`, honoring CR 400.3 when a stolen permanent goes to its owner's
    graveyard), `evalTriggerPred` evaluation of `.sameAs .this` (`src.id == target.id`), and
    `applyBatchGrouping .perOccurrence` identity (CR 603.2c).
  - Exact `matchAtomicPattern` / `matchZoneAndResourcePattern` characterizations:
    - Singleton `.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp false`
      with `before.phasedOut = false` and `(findTriggerEventObj pre before).id = src.id` produces
      an exact 1-element payload for ANY `n : Nat` (including `Afterlife 0`), ANY `evVerb`
      (`.destroy`, `.sacrifice`, `.put`, etc.), ANY graveyard owner `gOwner` (CR 400.3), and ANY
      permanent (creature, noncreature permanent, or token per CR 702.135a / 111.7 / 704.5d),
      recording look-back `cause := some (findTriggerEventObj pre before)` and
      `causeController` from `before` / `pre` (CR 603.10a).
    - Phased-out leaves (`before.phasedOut = true`, CR 702.26b), secondary meld split events
      (`meldSec = true`, CR 713.8), non-graveyard leaves (exile / hand / library / stack / command),
      non-battlefield origins (discard / mill / countered spell / exile→graveyard), other
      permanents dying (`(findTriggerEventObj pre before).id ≠ src.id`), `.created`,
      `.ceasedToExist` (including off-battlefield token SBA cessation per CR 704.5d / 111.7), and
      all non-zone events (including `.phasedOut` per CR 702.26d) produce `#[]`.
    - Across any arbitrary batch, `(matchAtomicPattern ...).size` equals the exact count of
      matching battlefield→graveyard `.moved` events for `src.id` (CR 603.2c).
- **CR 702.135a–b / CR 113.6 / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d
  (Zone scope, unconditional firing, trigger doubling, and departed-player filtering)**:
  - `(afterlifeTrigger n).activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4).
  - CR 603.2d `extraTriggerCopies` theorems on battlefield→graveyard `.moved` events:
    non-battlefield non-emblem sources receive `0` extra copies; attack-trigger-only doublers
    contribute `0` extra copies; dies-trigger doublers (`.permanentDied pred _`, e.g. *Teysa Karlov*)
    add `≥ extra` when `!before.phasedOut` and `pred` matches `lkiEventObjectAsGameObject before`
    and contribute `0` when `pred` is `false` (e.g. noncreature permanent with Afterlife under a
    creature-dies doubler); LTB doublers (`.permanentLeftBattlefield pred`), event-agnostic
    permanent doublers (`evPat? = none`), and active `.gameRule (.extraTrigger source.id extra) d`
    effects add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller is no longer in the
    game; CR 702.26b `battlefield` excludes phased-out permanents.
- **CR 702.135a / CR 105.2b / CR 111.1–111.3, 111.5 / CR 202.1b / CR 202.2e / CR 202.3a / CR 702.9
  (Printed Spirit token realization)**:
  - `afterlifeSpiritPrinted` is the exact `CardDef` produced unconditionally by
    `customTokenPrinted?`, `resolveCustomTokenPrinted`, and `resolveTokenPrinted?` for
    `TokenSpec.afterlifeSpirit`: `name = "Spirit"` (`buildCustomTokenPrinted`'s subtype-only
    default, not CR 111.4's `"Spirit Token"`), `types = #[.creature]`, `subtypes = #[.spirit]`,
    `power = some (.fixed 1)`, `toughness = some (.fixed 1)`,
    `colorIndicator = some { white := true, black := true }` (white and black multicolored,
    `colors.count = 2`), `keywords = #[Keyword.flying]`, `manaCost = ManaCost.empty` (`manaValue = 0`),
    `isToken = true`, `isInstantOrSorcery = false`, and not an Aura (`subtypes.contains .aura = false`).
- **CR 702.135a–b / CR 111.1–111.3, 111.7 / CR 113.7a / CR 603.3a / CR 614.1a / CR 616.1 /
  CR 704.5d / CR 800.4b (Resolution, token creation, CR 616.1 replacements & zone reducers)**:
  - `EvalExpr.evalValue` evaluates `.const (Int.ofNat n)` to `Int.ofNat n` and `EvalExpr.evalPlayer`
    evaluates `.you` under `interpEnv g ctx` to `#[ctx.controller]` when `g.stillInGame ctx.controller`
    and `#[]` otherwise, independently of `ctx.sourceId` (CR 113.7a / 603.3a / 800.4b).
  - `execCreate` / `stepInterpInstr` on `(afterlifeTrigger 0).effect.body` (`Afterlife 0`) and on
    departed controllers (`g.stillInGame ctx.controller = false`, CR 800.4b) return `(g, #[])`
    unchanged.
  - `execCreate` on live controller with `n > 0` dispatches directly to `makeTokenSpecBatched`
    with `TokenSpec.afterlifeSpirit` and `mods = {}`; `createKindTokens` resolves
    `TokenSpec.afterlifeSpirit` unconditionally to `afterlifeSpiritPrinted` and invokes
    `createToken`; `createToken` honors `count = 0`, `sbaPaused`, CR 800.4b departed-player
    suppression, CR 616.1 `Pending.chooseReplacement` pauses, and CR 614.1a / 616.1 replaced
    batches expanded via `expandTokenBatches` (whose singleton size equals `b.count` with each
    entry carrying `count := 1`).
  - `applyZoneCreatedEvent` on an Afterlife Spirit battlefield snapshot materializes a
    battlefield token object owned and controlled by `controller` with `printed = afterlifeSpiritPrinted`,
    untapped and summoning sick; `applyZoneCeasedEvent` removes an off-battlefield token cleanly
    (CR 111.7 / 704.5d).
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdAf : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdAf : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqZoneAf : LawfulBEq Zone where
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

private theorem forIn_list_foldl_id_af {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

namespace Game

/-! ### 5. CR 702.135a / CR 400.3 / CR 603.2 / CR 603.2c / CR 603.6c / CR 603.10a / CR 700.4 / CR 702.26b,d / CR 713.8 — Look-Back Dies Trigger Pattern Matching & `BatchEventMask` -/

/-- CR 702.135a / CR 603.6c / CR 603.10a: `(afterlifeTrigger n).pattern.flattenDisjuncts` produces a
single unconditional atomic dies disjunct whose `usesLookBack = true`. -/
theorem afterlifeTrigger_flattenDisjuncts (n : Nat) :
    (KeywordAbility.afterlifeTrigger n).pattern.flattenDisjuncts =
      #[(.zoneChange (.sameAs .this) .battlefield .graveyard, #[])] := rfl

/-- CR 702.135a / CR 603.6c / CR 603.10a: `patternCouldMatchMask` tests `m.hasZoneLeave` for
`Afterlife N`'s trigger pattern. -/
theorem patternCouldMatchMask_afterlife (m : BatchEventMask) (n : Nat) :
    patternCouldMatchMask m (KeywordAbility.afterlifeTrigger n).pattern = m.hasZoneLeave := by
  have hbf : ZoneEndpointSpec.battlefield.isBattlefieldOnly = true := by
    simp [ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
    rfl
  have hgy : ZoneEndpointSpec.graveyard.isBattlefieldOnly = false := by
    simp [ZoneEndpointSpec.graveyard, ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
    rfl
  unfold patternCouldMatchMask
  dsimp only [KeywordAbility.afterlifeTrigger]
  rw [hbf, hgy]
  rfl

private def maskAddZoneSpecAf (m : BatchEventMask) : ZoneEvent → BatchEventMask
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

private def maskAddPermanentSpecAf (m : BatchEventMask) : PermanentEvent → BatchEventMask
  | .tapped _ _ => { m with hasTap := true }
  | .untapped _ => { m with hasUntap := true }
  | .transformed _ _ => { m with hasTransform := true }
  | .exerted _ _ => { m with hasExert := true }
  | .connived _ _ => { m with hasConnive := true }
  | .evolved _ _ => { m with hasEvolve := true }
  | .trained _ _ => { m with hasTrain := true }
  | .mentored _ _ _ => { m with hasMentor := true }
  | .exploited _ _ _ => { m with hasExploit := true }
  | .phasedOut _ _ => { m with hasPhaseOut := true }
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

private def maskAddPlayerSpecAf (m : BatchEventMask) : PlayerEvent → BatchEventMask
  | .lost _ _ => { m with hasPlayerLost := true, hasPlayerAction := true }
  | .scried .. | .surveilled .. | .proliferated .. | .timeTraveled ..
  | .ringTempted .. | .manaAdded .. | .facedDilemma ..
  | .randomAction .. | .searched .. | .bent ..
  | .committedCrime .. | .becameMonarch .. | .coinFlipped ..
  | .manifestedDread .. | .schemeSetInMotion .. | .schemeAbandoned ..
  | .expended .. | .foraged .. | .collectedEvidence .. | .gaveGift .. =>
    { m with hasPlayerAction := true }
  | .manaSpent .. => { m with hasManaSpent := true }
  | .dieRolled .. => { m with hasDieRoll := true }
  | _ => m

private def maskAddRuleSpecAf (m : BatchEventMask) : RulesEvent → BatchEventMask
  | .zone z => maskAddZoneSpecAf m z
  | .permanent p => maskAddPermanentSpecAf m p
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
  | .player p => maskAddPlayerSpecAf m p
  | .turn (.stepBegan _ _) => { m with hasStep := true }
  | .turn _ => m
  | .stackObject (.resolved ..) => { m with hasStackResolve := true }
  | .stackObject (.copied ..) => { m with hasCopySpell := true }
  | .stackObject _ => m
  | .triggerQueue (.triggered ..) | .triggerQueue (.putOnStack ..) => { m with hasTriggered := true }
  | .triggerQueue _ => m
  | .continuousEffect _ | .delayedTrigger _ => m

private def maskStepSpecAf (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecAf m r

private theorem batchEventMask_ofBatch_eq_foldl_af (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecAf { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  congr 1
  funext m e
  unfold maskStepSpecAf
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

/-- Predicate on `RulesEvent` identifying events that activate `BatchEventMask.hasZoneLeave`. -/
def isZoneLeaveRulesEvent : RulesEvent → Prop
  | .zone (.moved before _ fromZ toZ _ _ _ _ _) =>
    fromZ = .battlefield ∧ toZ ≠ .battlefield ∧ before.phasedOut = false
  | .zone (.ceasedToExist snap) =>
    snap.zone = .battlefield ∧ snap.phasedOut = false
  | _ => False

private theorem maskAddPermanentSpecAf_preserves_hasZoneLeave (m : BatchEventMask)
    (p : PermanentEvent) : (maskAddPermanentSpecAf m p).hasZoneLeave = m.hasZoneLeave := by
  cases p with
  | attached _ _ prev => cases prev <;> rfl
  | _ => rfl

private theorem maskAddPlayerSpecAf_preserves_hasZoneLeave (m : BatchEventMask)
    (p : PlayerEvent) : (maskAddPlayerSpecAf m p).hasZoneLeave = m.hasZoneLeave := by
  cases p <;> rfl

private theorem maskAddRuleSpecAf_hasZoneLeave_iff (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecAf m r).hasZoneLeave = true ↔
      m.hasZoneLeave = true ∨ isZoneLeaveRulesEvent r := by
  cases r with
  | zone z =>
    cases z with
    | created obj ctrl =>
      unfold maskAddRuleSpecAf maskAddZoneSpecAf isZoneLeaveRulesEvent
      dsimp only
      split
      · exact ⟨Or.inl, fun h => h.elim id False.elim⟩
      · exact ⟨Or.inl, fun h => h.elim id False.elim⟩
    | moved before after fromZ toZ verb actor ew lp meldSec =>
      unfold maskAddRuleSpecAf maskAddZoneSpecAf isZoneLeaveRulesEvent
      dsimp only
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        beq_iff_eq, bne_iff_ne, Bool.not_eq_true', and_assoc]
    | ceasedToExist snap =>
      unfold maskAddRuleSpecAf maskAddZoneSpecAf isZoneLeaveRulesEvent
      dsimp only
      split
      · rename_i hc
        have ⟨hz, hph⟩ := Bool.and_eq_true_iff.mp hc
        have hph' : snap.phasedOut = false := by
          cases h : snap.phasedOut with
          | false => rfl
          | true => simp [h] at hph
        exact ⟨fun _ => Or.inr ⟨beq_iff_eq.mp hz, hph'⟩, fun _ => rfl⟩
      · rename_i hc
        constructor
        · exact Or.inl
        · rintro (hm | ⟨hz, hph⟩)
          · exact hm
          · exact absurd (by simp [hz, hph]) hc
  | permanent p =>
    rw [show (maskAddRuleSpecAf m (.permanent p)).hasZoneLeave = m.hasZoneLeave from
      maskAddPermanentSpecAf_preserves_hasZoneLeave m p]
    exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | player p =>
    rw [show (maskAddRuleSpecAf m (.player p)).hasZoneLeave = m.hasZoneLeave from
      maskAddPlayerSpecAf_preserves_hasZoneLeave m p]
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

/-- CR 702.135a / CR 700.4 / CR 702.26b,d: Exact iff characterization of
`(BatchEventMask.ofBatch batch hcl).hasZoneLeave` — true iff `batch` contains a non-phased-out
battlefield-leaving `.moved` event or a non-phased-out battlefield `.ceasedToExist` event. -/
theorem batchEventMask_ofBatch_hasZoneLeave_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasZoneLeave = true ↔
      ∃ e ∈ batch, ∃ r, e.change = .rules r ∧ isZoneLeaveRulesEvent r := by
  rw [batchEventMask_ofBatch_eq_foldl_af]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecAf m).hasZoneLeave = true ↔
        m.hasZoneLeave = true ∨ ∃ e ∈ xs, ∃ r, e.change = .rules r ∧ isZoneLeaveRulesEvent r by
    have h := this batch.toList { hasControlLost := hcl }
    simpa [Array.mem_toList_iff] using h
  intro xs
  induction xs with
  | nil => intro m; simp
  | cons e rest ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih]
    have hstep : (maskStepSpecAf m e).hasZoneLeave = true ↔
        m.hasZoneLeave = true ∨ ∃ r, e.change = .rules r ∧ isZoneLeaveRulesEvent r := by
      unfold maskStepSpecAf
      have hm : (if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m).hasZoneLeave =
          m.hasZoneLeave := by
        split <;> rfl
      cases hch : e.change with
      | engine _ =>
        dsimp only
        rw [hm]
        exact ⟨Or.inl, fun h => h.elim id (fun ⟨_, h, _⟩ => nomatch h)⟩
      | rules r =>
        dsimp only
        rw [maskAddRuleSpecAf_hasZoneLeave_iff, hm]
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

/-- CR 702.135a / CR 700.4: A non-phased-out battlefield-to-graveyard `.moved` event activates
`BatchEventMask.hasZoneLeave` and satisfies `patternCouldMatchMask` for `afterlifeTrigger n`. -/
theorem patternCouldMatchMask_afterlife_moved_bf_to_gy (turn : Nat) (before after : EventObject)
    (gOwner : PlayerId) (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (hcl : Bool) (n : Nat)
    (hph : before.phasedOut = false) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      (KeywordAbility.afterlifeTrigger n).pattern = true := by
  intro ev
  rw [patternCouldMatchMask_afterlife, batchEventMask_ofBatch_hasZoneLeave_iff]
  refine ⟨ev, by simp, _, rfl, rfl, ?_, hph⟩
  intro h
  cases h

/-- CR 702.26b: A phased-out permanent leaving the battlefield does not activate `hasZoneLeave`. -/
theorem patternCouldMatchMask_afterlife_moved_phasedOut_false (turn : Nat)
    (before after : EventObject) (gOwner : PlayerId) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (hcl : Bool) (n : Nat) (hph : before.phasedOut = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      (KeywordAbility.afterlifeTrigger n).pattern = false := by
  intro ev
  rw [patternCouldMatchMask_afterlife]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneLeave_iff] at h
  rcases h with ⟨e, he, r, hch, hlv⟩
  have heq : e = ev := by simpa using he
  subst heq
  dsimp only [ev] at hch
  cases hch
  rcases hlv with ⟨_, _, hfalse⟩
  rw [hph] at hfalse
  exact Bool.noConfusion hfalse

/-- CR 702.26d: Phasing out (`PermanentEvent.phasedOut`) does not activate `hasZoneLeave`. -/
theorem patternCouldMatchMask_afterlife_phasedOutEvent_false (turn : Nat) (eo : EventObject)
    (indirectly : Bool) (cause : EventCause) (hcl : Bool) (n : Nat) :
    patternCouldMatchMask (BatchEventMask.ofBatch #[GameEvent.phasedOut turn eo indirectly cause] hcl)
      (KeywordAbility.afterlifeTrigger n).pattern = false := by
  rw [patternCouldMatchMask_afterlife]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneLeave_iff] at h
  rcases h with ⟨e, he, r, hch, hlv⟩
  have heq : e = GameEvent.phasedOut turn eo indirectly cause := by simpa using he
  subst heq
  cases hch
  exact hlv

/-- CR 702.135a / CR 700.4: Moving a card into a graveyard from a non-battlefield zone (e.g.
discard from hand, mill from library, countered from stack, or moved from exile) does not activate
`hasZoneLeave`. -/
theorem patternCouldMatchMask_afterlife_nonBattlefield_move_false (turn : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (hcl : Bool) (n : Nat) (hnotBf : fromZ ≠ .battlefield) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after fromZ toZ evVerb evActor ew lp meldSec)) cause
    patternCouldMatchMask (BatchEventMask.ofBatch #[ev] hcl)
      (KeywordAbility.afterlifeTrigger n).pattern = false := by
  intro ev
  rw [patternCouldMatchMask_afterlife]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneLeave_iff] at h
  rcases h with ⟨e, he, r, hch, hlv⟩
  have heq : e = ev := by simpa using he
  subst heq
  dsimp only [ev] at hch
  cases hch
  exact hnotBf hlv.1

/-- CR 702.135a / CR 111.7 / CR 704.5d: A token ceasing to exist outside the battlefield (e.g. in a
graveyard under CR 704.5d) does not activate `hasZoneLeave`. -/
theorem patternCouldMatchMask_afterlife_ceasedOffBattlefield_false (turn : Nat) (snap : EventObject)
    (cause : EventCause) (hcl : Bool) (n : Nat) (hnotBf : snap.zone ≠ .battlefield) :
    patternCouldMatchMask (BatchEventMask.ofBatch #[GameEvent.ceasedToExist turn snap cause] hcl)
      (KeywordAbility.afterlifeTrigger n).pattern = false := by
  rw [patternCouldMatchMask_afterlife]
  apply Bool.eq_false_iff.mpr
  intro h
  rw [batchEventMask_ofBatch_hasZoneLeave_iff] at h
  rcases h with ⟨e, he, r, hch, hlv⟩
  have heq : e = GameEvent.ceasedToExist turn snap cause := by simpa using he
  subst heq
  cases hch
  exact hnotBf hlv.1

/-- Exact characterization of `zoneEndpointMatches` for `ZoneEndpointSpec.battlefield`. -/
theorem zoneEndpointMatches_battlefield_iff (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl .battlefield z matchCtx? = true ↔ z = .battlefield := by
  unfold zoneEndpointMatches ZoneEndpointSpec.battlefield ZoneEndpointSpec.ofZone Array.contains
  cases z <;> simp <;> decide

/-- CR 400.3 / CR 702.135a: `zoneEndpointMatches` for `ZoneEndpointSpec.graveyard` matches any
player's graveyard `.graveyard gOwner` regardless of whether `gOwner` is the permanent's controller
(so a stolen permanent put into its owner's graveyard still matches). -/
theorem zoneEndpointMatches_graveyard_iff (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) :
    zoneEndpointMatches board src srcCtrl .graveyard z matchCtx? = true ↔
      ∃ gOwner, z = .graveyard gOwner := by
  unfold zoneEndpointMatches ZoneEndpointSpec.graveyard ZoneEndpointSpec.ofZone Array.contains
  cases z with
  | graveyard gOwner =>
    constructor
    · intro _; exact ⟨gOwner, rfl⟩
    · intro _; simp; decide
  | _ =>
    constructor
    · intro h
      simp at h
      exact absurd h (by decide)
    · rintro ⟨_, h⟩; cases h

private theorem array_singleton_contains_objId_af (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

/-- CR 702.135a: Evaluating Afterlife's trigger subject predicate `.sameAs .this` in
`evalTriggerPred` checks `src.id == target.id` for both `matchCtx? = none` and `some mc`. -/
theorem evalTriggerPred_afterlife_sameAs_this (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_af src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_af src.id target.id

/-- CR 603.2c / CR 702.135a: `applyBatchGrouping .perOccurrence` leaves trigger hits unchanged. -/
theorem applyBatchGrouping_perOccurrence_af (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.135a: `matchAtomicPattern` on `afterlifeTrigger n` delegates directly to
`matchZoneAndResourcePattern` with `.perOccurrence` grouping. -/
theorem matchAtomicPattern_afterlife_eq_matchZoneAndResourcePattern (pre : GameSnapshot)
    (post : Game) (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (n : Nat) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl
        (KeywordAbility.afterlifeTrigger n) (KeywordAbility.afterlifeTrigger n).pattern
        controlLostList matchCtx? =
      matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        (KeywordAbility.afterlifeTrigger n).pattern .unlimited matchCtx? := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.afterlifeTrigger]
  exact applyBatchGrouping_perOccurrence_af _

/-- Exact per-event matching specification for `afterlifeTrigger n` on event `e` at index `eIdx`. -/
def afterlifeDiesHitAt (pre : GameSnapshot) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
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

private theorem afterlife_usesLookBack :
    (TriggerPattern.zoneChange (.sameAs .this) .battlefield .graveyard).usesLookBack = true := by
  simp [TriggerPattern.usesLookBack, ZoneEndpointSpec.battlefield, ZoneEndpointSpec.graveyard,
    ZoneEndpointSpec.ofZone, ZoneEndpointSpec.isBattlefieldOnly]
  decide

private theorem matchZoneAndResourcePattern_afterlife_eq_foldl (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (matchCtx? : Option TriggerMatchCtx) :
    matchZoneAndResourcePattern pre post batch board src srcCtrl .perOccurrence
        (KeywordAbility.afterlifeTrigger n).pattern .unlimited matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]?.bind (afterlifeDiesHitAt pre src i) with
        | some h => hits.push h
        | none => hits) #[] := by
  unfold matchZoneAndResourcePattern
  dsimp only [KeywordAbility.afterlifeTrigger, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_af (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]?.bind (afterlifeDiesHitAt pre src i) with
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
            if obj.zone == .battlefield && !obj.phasedOut && !post.eventSuppressedByKarn e then
              let enterCtrl := obj.controller.getD ctrl
              let zOk :=
                zoneEndpointMatches board src srcCtrl .battlefield (.outside ctrl) matchCtx? &&
                  zoneEndpointMatches board src srcCtrl .graveyard .battlefield matchCtx?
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
            let suppressed := isEnter && (after.phasedOut || post.eventSuppressedByKarn e)
            let phasedLeave := isLeaveBf && before.phasedOut
            let skipMeldLookBack := meldSec &&
              (TriggerPattern.zoneChange (.sameAs .this) .battlefield .graveyard).usesLookBack
            if !suppressed && !phasedLeave && !skipMeldLookBack then
              let zOk :=
                (ZoneEndpointSpec.battlefield != .any || evFrom != evTo) &&
                zoneEndpointMatches board src srcCtrl .battlefield evFrom matchCtx? &&
                  zoneEndpointMatches board src srcCtrl .graveyard evTo matchCtx?
              if zOk && true && true && true then
                let subjObj :=
                  if (TriggerPattern.zoneChange (.sameAs .this) .battlefield .graveyard).usesLookBack then
                    findTriggerEventObj pre before
                  else if isEnter then findTriggerEventObj post after
                  else findTriggerEventObj board after
                let subjCtrl :=
                  if (TriggerPattern.zoneChange (.sameAs .this) .battlefield .graveyard).usesLookBack then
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
                zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? &&
                  zoneEndpointMatches board src srcCtrl .graveyard (.outside snap.owner) matchCtx?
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
          | _ => none) = afterlifeDiesHitAt pre src eIdx e := by
        unfold afterlifeDiesHitAt
        cases hch : e.change with
        | engine _ => rfl
        | rules r =>
          cases r with
          | zone z =>
            cases z with
            | created obj ctrl =>
              have hzo : zoneEndpointMatches board src srcCtrl .battlefield (.outside ctrl) matchCtx? = false := by
                apply Bool.eq_false_iff.mpr
                intro h
                rw [zoneEndpointMatches_battlefield_iff board src srcCtrl (.outside ctrl) matchCtx?] at h
                cases h
              simp [hzo]
            | moved before after evFrom evTo evVerb evActor ew lp meldSec =>
              rw [afterlife_usesLookBack]
              cases evFrom with
              | battlefield =>
                cases evTo with
                | graveyard gOwner =>
                  have hzBf : zoneEndpointMatches board src srcCtrl .battlefield .battlefield matchCtx? = true :=
                    (zoneEndpointMatches_battlefield_iff board src srcCtrl .battlefield matchCtx?).mpr rfl
                  have hzGy : zoneEndpointMatches board src srcCtrl .graveyard (.graveyard gOwner) matchCtx? = true :=
                    (zoneEndpointMatches_graveyard_iff board src srcCtrl (.graveyard gOwner) matchCtx?).mpr ⟨gOwner, rfl⟩
                  cases meldSec with
                  | true =>
                    simp
                  | false =>
                    cases hph : before.phasedOut with
                    | true =>
                      simp [hph]
                    | false =>
                      have hpred := evalTriggerPred_afterlife_sameAs_this board src srcCtrl
                        (findTriggerEventObj pre before) none matchCtx?
                      have hneAny : (ZoneEndpointSpec.battlefield != ZoneEndpointSpec.any) = true := by decide
                      simp [hzBf, hzGy, hpred, hneAny, hph]
                | _ =>
                  simp
                  intro _ _ _ hgy
                  rw [zoneEndpointMatches_graveyard_iff board src srcCtrl _ matchCtx?] at hgy
                  rcases hgy with ⟨_, h⟩
                  cases h
              | _ =>
                simp
                intro _ _ _ hbf _
                rw [zoneEndpointMatches_battlefield_iff board src srcCtrl _ matchCtx?] at hbf
                cases hbf
            | ceasedToExist snap =>
              have hnotGy : zoneEndpointMatches board src srcCtrl .graveyard (.outside snap.owner) matchCtx? = false := by
                apply Bool.eq_false_iff.mpr
                intro h
                rw [zoneEndpointMatches_graveyard_iff board src srcCtrl (.outside snap.owner) matchCtx?] at h
                rcases h with ⟨_, h⟩; cases h
              simp [hnotGy]
          | _ => rfl
      dsimp only
      have hyield : ∀ (a b : Option TriggerMatchPayload), a = b →
          (if let some h := a then ForInStep.yield (hits.push h) else ForInStep.yield hits) =
            ForInStep.yield (match b with | some h => hits.push h | none => hits) := by
        intro a b hab
        subst hab
        cases a <;> rfl
      exact hyield _ _ hhit

/-- CR 702.135a / CR 400.3 / CR 603.6c / CR 603.10a / CR 700.4: A singleton battlefield-to-graveyard
`.moved` event for `src` (with `before.phasedOut = false` and `meldSec = false`) matches
`afterlifeTrigger n` with an exact 1-element payload carrying `pre`-snapshot look-back cause and
controller, uniformly for ANY `n : Nat` (including `Afterlife 0`), ANY `ZoneVerb`, ANY graveyard
owner `gOwner` (CR 400.3), and ANY permanent kind (creature, noncreature permanent, or token per
CR 702.135a / CR 111.7 / CR 704.5d). -/
theorem matchAtomicPattern_afterlife_dies_hit (pre : GameSnapshot) (post : Game) (board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (n : Nat) (turn : Nat) (before after : EventObject)
    (gOwner : PlayerId) (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag)
    (lp : Option LibraryPosition) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hph : before.phasedOut = false)
    (hid : (findTriggerEventObj pre before).id = src.id) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp false)) cause
    let subjObj := findTriggerEventObj pre before
    let subjCtrl := (before.controller.orElse (fun _ => pre.controllerOf subjObj)).getD before.owner
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.afterlifeTrigger n) (KeywordAbility.afterlifeTrigger n).pattern
        controlLostList matchCtx? =
      #[{ eventIdx := 0
          cause := some subjObj
          causeIds := #[]
          causeController := some subjCtrl
          lastKnownPower := some (pre.snapshotPower subjObj)
          groupPlayer? := some subjCtrl
          groupSourceId? := some subjObj.id }] := by
  dsimp only
  rw [matchAtomicPattern_afterlife_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_afterlife_eq_foldl]
  simp [afterlifeDiesHitAt, GameEvent.change, hph, hid]

/-- CR 702.26b: A phased-out permanent (`before.phasedOut = true`) produces `#[]` under
`matchAtomicPattern` for `afterlifeTrigger n`. -/
theorem matchAtomicPattern_afterlife_phasedOut_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat) (turn : Nat)
    (before after : EventObject) (gOwner : PlayerId) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) (hph : before.phasedOut = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.afterlifeTrigger n) (KeywordAbility.afterlifeTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_afterlife_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_afterlife_eq_foldl]
  cases meldSec <;> simp [afterlifeDiesHitAt, GameEvent.change, hph]

/-- CR 713.8: The secondary card event (`meldSec = true`) emitted when a melded permanent splits on
leaving the battlefield produces `#[]` under `matchAtomicPattern` for `afterlifeTrigger n`, so a
melded permanent with Afterlife triggers once rather than twice. -/
theorem matchAtomicPattern_afterlife_meldSecondary_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat) (turn : Nat)
    (before after : EventObject) (gOwner : PlayerId) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp true)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.afterlifeTrigger n) (KeywordAbility.afterlifeTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_afterlife_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_afterlife_eq_foldl]
  simp [afterlifeDiesHitAt, GameEvent.change]

/-- CR 702.135a / CR 700.4: Moving a permanent from the battlefield to any non-graveyard zone
(exile, hand, library, stack, command, etc.—including exile replacements such as Rest in Peace or
finality counters) produces `#[]` for `afterlifeTrigger n`. -/
theorem matchAtomicPattern_afterlife_nonGraveyardDest_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat) (turn : Nat)
    (before after : EventObject) (evTo : Zone) (evVerb : ZoneVerb) (evActor : Option PlayerId)
    (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx)
    (hnotGy : ∀ p, evTo ≠ .graveyard p) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield evTo evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.afterlifeTrigger n) (KeywordAbility.afterlifeTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_afterlife_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_afterlife_eq_foldl]
  cases evTo with
  | graveyard p => exact absurd rfl (hnotGy p)
  | _ => simp [afterlifeDiesHitAt, GameEvent.change]

/-- CR 702.135a / CR 700.4: Moving an object into a graveyard from any non-battlefield zone
(discard from hand, mill from library, countered on stack, moved from exile) produces `#[]` for
`afterlifeTrigger n`. -/
theorem matchAtomicPattern_afterlife_nonBattlefieldOrigin_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat) (turn : Nat)
    (before after : EventObject) (evFrom evTo : Zone) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) (hnotBf : evFrom ≠ .battlefield) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after evFrom evTo evVerb evActor ew lp meldSec)) cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.afterlifeTrigger n) (KeywordAbility.afterlifeTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_afterlife_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_afterlife_eq_foldl]
  cases evFrom with
  | battlefield => exact absurd rfl hnotBf
  | _ => simp [afterlifeDiesHitAt, GameEvent.change]

/-- CR 702.135a: Another permanent dying (`(findTriggerEventObj pre before).id ≠ src.id`) produces
`#[]` for `afterlifeTrigger n`. -/
theorem matchAtomicPattern_afterlife_otherPermanent_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat) (turn : Nat)
    (before after : EventObject) (gOwner : PlayerId) (evVerb : ZoneVerb)
    (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition) (meldSec : Bool)
    (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hne : (findTriggerEventObj pre before).id ≠ src.id) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    matchAtomicPattern pre post #[ev] board src srcCtrl
        (KeywordAbility.afterlifeTrigger n) (KeywordAbility.afterlifeTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  dsimp only
  rw [matchAtomicPattern_afterlife_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_afterlife_eq_foldl]
  have hbeq : (src.id == (findTriggerEventObj pre before).id) = false :=
    beq_false_of_ne (Ne.symm hne)
  cases meldSec <;> cases hph : before.phasedOut <;>
    simp [afterlifeDiesHitAt, GameEvent.change, hph, hbeq]

/-- CR 702.135a / CR 111.7 / CR 704.5d: A `.ceasedToExist` event (such as a token ceasing to exist
in a graveyard as an SBA after dying) produces `#[]` for `afterlifeTrigger n`. -/
theorem matchAtomicPattern_afterlife_ceasedToExist_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat) (turn : Nat)
    (snap : EventObject) (cause : EventCause) (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[GameEvent.ceasedToExist turn snap cause] board src srcCtrl
        (KeywordAbility.afterlifeTrigger n) (KeywordAbility.afterlifeTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_afterlife_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_afterlife_eq_foldl]
  simp [afterlifeDiesHitAt, GameEvent.ceasedToExist, GameEvent.change]

/-- CR 702.26d: A `PermanentEvent.phasedOut` event produces `#[]` for `afterlifeTrigger n`. -/
theorem matchAtomicPattern_afterlife_phasedOutEvent_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat) (turn : Nat)
    (eo : EventObject) (indirectly : Bool) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[GameEvent.phasedOut turn eo indirectly cause] board src srcCtrl
        (KeywordAbility.afterlifeTrigger n) (KeywordAbility.afterlifeTrigger n).pattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_afterlife_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_afterlife_eq_foldl]
  simp [afterlifeDiesHitAt, GameEvent.phasedOut, GameEvent.change]

/-- CR 702.135a / CR 603.2c: Across any event batch, the number of `afterlifeTrigger n` hits equals
the exact number of matching non-phased-out, non-meld-secondary battlefield→graveyard `.moved`
events for `src.id`. -/
theorem matchAtomicPattern_afterlife_size (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId) (n : Nat)
    (controlLostList : Array (GameObject × PlayerId)) (matchCtx? : Option TriggerMatchCtx) :
    (matchAtomicPattern pre post batch board src srcCtrl
        (KeywordAbility.afterlifeTrigger n) (KeywordAbility.afterlifeTrigger n).pattern
        controlLostList matchCtx?).size =
      (List.range' 0 batch.size 1).foldl (fun acc i =>
        if (batch[i]?.bind (afterlifeDiesHitAt pre src i)).isSome then acc + 1 else acc) 0 := by
  rw [matchAtomicPattern_afterlife_eq_matchZoneAndResourcePattern,
    matchZoneAndResourcePattern_afterlife_eq_foldl]
  suffices ∀ (idxs : List Nat) (hits : Array TriggerMatchPayload),
      (idxs.foldl (fun hs i =>
        match batch[i]?.bind (afterlifeDiesHitAt pre src i) with
        | some h => hs.push h
        | none => hs) hits).size =
      idxs.foldl (fun acc i =>
        if (batch[i]?.bind (afterlifeDiesHitAt pre src i)).isSome then acc + 1 else acc)
        hits.size by
    exact this (List.range' 0 batch.size 1) #[]
  intro idxs
  induction idxs with
  | nil => intro hits; rfl
  | cons i rest ih =>
    intro hits
    simp only [List.foldl_cons]
    cases h : batch[i]?.bind (afterlifeDiesHitAt pre src i) with
    | none => simpa using ih hits
    | some p => simpa [Array.size_push] using ih (hits.push p)

/-! ### 6. CR 702.135a–b / CR 113.6 / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Trigger Doubling & Departed-Player Filtering -/

/-- CR 113.6 / CR 702.135a: `afterlifeTrigger n` is active exclusively on the battlefield. -/
theorem afterlifeTrigger_activeZones_contains_iff (n : Nat) (zk : ZoneKind) :
    (KeywordAbility.afterlifeTrigger n).activeZones.contains zk = true ↔ zk = .battlefield := by
  unfold KeywordAbility.afterlifeTrigger Array.contains
  dsimp only
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases zk <;> decide

/-- CR 603.4 / CR 702.135a: `afterlifeTrigger n` has no intervening-if clause, no outer `whenCond`,
and no optional-once-per-turn cap, so `triggerConditionHolds` is unconditionally `true`. -/
theorem triggerConditionHolds_afterlife (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller (KeywordAbility.afterlifeTrigger n) cause source
      causeController = true := by
  simp [triggerConditionHolds, KeywordAbility.afterlifeTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.135a: `extraTriggerCopies` returns `0` for any non-battlefield, non-emblem
source. -/
theorem extraTriggerCopies_nonBattlefield_zero_af (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source causeEv?
    matchedPat? hnotBf hnotEmb hnotSpell

/-- CR 603.2d / CR 702.135a: An attack-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb)`)
contributes `0` extra trigger copies on a dies `.moved` event—Afterlife is not an attack trigger. -/
theorem extraTriggerCopies_afterlife_attackDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (before after : EventObject) (gOwner : PlayerId)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (thisCombatOnly : Bool) (incEmb : Bool) (n : Nat)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount thisCombatOnly)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d', p.2 ≠ .gameRule (.extraTrigger oid ex) d') :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.afterlifeTrigger n).pattern) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause))
    (some (KeywordAbility.afterlifeTrigger n).pattern)
    sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb hsrcBf hperms hstat
    (by simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change])
    hnoEff

/-- CR 603.2d / CR 702.135a: A death-trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.permanentDied pred minCount)) incEmb)`, e.g.
*Teysa Karlov*) adds at least `extra` extra copies to Afterlife when `!before.phasedOut`,
`pred` holds on `lkiEventObjectAsGameObject before`, and `source` matches `sc`. -/
theorem extraTriggerCopies_afterlife_diedDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (before after : EventObject) (gOwner : PlayerId)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (incEmb : Bool) (n : Nat)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentDied pred minCount)) incEmb))])
    (hph : before.phasedOut = false)
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject before) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.afterlifeTrigger n).pattern) ≥ extra := by
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.permanentDied pred minCount))
      (some (GameEvent.rules turn
        (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
        cause))
      (some (KeywordAbility.afterlifeTrigger n).pattern) = true := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change, KeywordAbility.afterlifeTrigger,
      hph, hpred]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source
    doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause))
    (some (KeywordAbility.afterlifeTrigger n).pattern)
    sc extra (some (.permanentDied pred minCount)) incEmb hsrcBf hnotEmb hperms hstat hev hscope

/-- CR 603.2d / CR 702.135a: When a death-trigger doubler's subject predicate `pred` does not hold
on the dying permanent (for example, a creature-dies doubler when a noncreature permanent with
Afterlife dies), that doubler contributes `0` extra copies. -/
theorem extraTriggerCopies_afterlife_diedDoubler_predFalse_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (before after : EventObject) (gOwner : PlayerId)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (incEmb : Bool) (n : Nat)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentDied pred minCount)) incEmb))])
    (hpredFalse : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject before) pred = false)
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d', p.2 ≠ .gameRule (.extraTrigger oid ex) d') :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.afterlifeTrigger n).pattern) = 0 := by
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.permanentDied pred minCount))
      (some (GameEvent.rules turn
        (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
        cause))
      (some (KeywordAbility.afterlifeTrigger n).pattern) = false := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change, KeywordAbility.afterlifeTrigger,
      hpredFalse]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source
    doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause))
    (some (KeywordAbility.afterlifeTrigger n).pattern)
    sc extra (some (.permanentDied pred minCount)) incEmb hsrcBf hperms hstat hev hnoEff

/-- CR 603.2d / CR 702.135a: A leaves-the-battlefield trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.permanentLeftBattlefield pred)) incEmb)`) adds at least
`extra` extra copies to Afterlife when `!before.phasedOut` and `pred` holds on `before`. -/
theorem extraTriggerCopies_afterlife_ltbDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (before after : EventObject) (gOwner : PlayerId)
    (evVerb : ZoneVerb) (evActor : Option PlayerId) (ew : CounterBag) (lp : Option LibraryPosition)
    (meldSec : Bool) (cause : EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (incEmb : Bool) (n : Nat)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.permanentLeftBattlefield pred)) incEmb))])
    (hph : before.phasedOut = false)
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject before) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    let ev := GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause
    g.extraTriggerCopies controller source (causeEv? := some ev)
      (matchedPat? := some (KeywordAbility.afterlifeTrigger n).pattern) ≥ extra := by
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.permanentLeftBattlefield pred))
      (some (GameEvent.rules turn
        (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
        cause))
      (some (KeywordAbility.afterlifeTrigger n).pattern) = true := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.change, hph, hpred]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source
    doubler
    (some (GameEvent.rules turn
      (.zone (.moved before after .battlefield (.graveyard gOwner) evVerb evActor ew lp meldSec))
      cause))
    (some (KeywordAbility.afterlifeTrigger n).pattern)
    sc extra (some (.permanentLeftBattlefield pred)) incEmb hsrcBf hnotEmb hperms hstat hev hscope

/-- CR 603.2d / CR 702.135a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) adds at least `extra` extra copies for Afterlife. -/
theorem extraTriggerCopies_afterlife_unfilteredDoubler_adds (g : Game) (controller : PlayerId)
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

/-- CR 603.2d / CR 702.135a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies` for
a battlefield permanent `source`. -/
theorem extraTriggerCopies_afterlife_activeEffect_adds (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥
      extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source causeEv?
    matchedPat? eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.135a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when all
candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_af (g : Game) (wts : Array WaitingTrigger)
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
theorem mem_battlefield_iff_af (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_af (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_af]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

/-! ### 7. CR 702.135a / CR 105.2b / CR 111.1–111.3, 111.5 / CR 202.1b / CR 202.2e / CR 202.3a / CR 702.9 — Printed Spirit Token Realization -/

/-- Exact `CustomTokenSpec` record underlying `TokenSpec.afterlifeSpirit`. -/
def afterlifeSpiritCustomSpec : CustomTokenSpec :=
  { name? := none
    supertypes := #[]
    types := #[.creature]
    subtypes := #[.spirit]
    colors := { white := true, black := true }
    power? := some (.const 1)
    toughness? := some (.const 1)
    loyalty? := none
    keywords := #[Keyword.flying]
    abilities := #[] }

/-- Exact printed `CardDef` produced when realizing `TokenSpec.afterlifeSpirit`: a 1/1 white and
black Spirit creature token with flying, no mana cost (`ManaCost.empty`, mana value 0), and
`isToken = true` (CR 702.135a / CR 111.1 / CR 111.3 / CR 202.1b / CR 202.2e / CR 202.3a /
CR 702.9). Note: `name = "Spirit"` reflects `buildCustomTokenPrinted`'s subtype-only default rather
than CR 111.4's `"Spirit Token"` naming rule. -/
def afterlifeSpiritPrinted : CardDef :=
  { name := "Spirit"
    supertypes := #[]
    types := #[.creature]
    subtypes := #[.spirit]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    loyalty := none
    colorIndicator := some { white := true, black := true }
    keywords := #[Keyword.flying]
    isToken := true }

private theorem aura_englishName_af : CardSubtype.aura.englishName = "Aura" :=
  CardSubtype.ofName_englishName "Aura"
    ((CardSubtype.isCanonicalName_iff_mem_chunks "Aura").mpr
      ⟨_, List.mem_of_getElem? (i := 1) rfl, List.mem_of_getElem? (i := 0) rfl⟩)

private theorem spirit_englishName_af : CardSubtype.spirit.englishName = "Spirit" :=
  CardSubtype.ofName_englishName "Spirit"
    ((CardSubtype.isCanonicalName_iff_mem_chunks "Spirit").mpr
      ⟨_, List.mem_of_getElem? (i := 18) rfl, List.mem_of_getElem? (i := 11) rfl⟩)

/-- CR 702.135a / CR 105.2b / CR 111.1–111.3, 111.5 / CR 202.1b / CR 202.2e / CR 202.3a / CR 702.9:
Exact characteristics of `afterlifeSpiritPrinted` (`name = "Spirit"` is `buildCustomTokenPrinted`'s
subtype-only default, not CR 111.4's `"Spirit Token"`). -/
theorem afterlifeSpiritPrinted_characteristics :
    afterlifeSpiritPrinted.name = "Spirit" ∧
    afterlifeSpiritPrinted.supertypes = #[] ∧
    afterlifeSpiritPrinted.types = #[.creature] ∧
    afterlifeSpiritPrinted.subtypes = #[.spirit] ∧
    afterlifeSpiritPrinted.power = some (.fixed 1) ∧
    afterlifeSpiritPrinted.toughness = some (.fixed 1) ∧
    afterlifeSpiritPrinted.loyalty = none ∧
    afterlifeSpiritPrinted.colorIndicator = some { white := true, black := true } ∧
    afterlifeSpiritPrinted.colors = { white := true, black := true } ∧
    afterlifeSpiritPrinted.colors.count = 2 ∧
    afterlifeSpiritPrinted.keywords = #[Keyword.flying] ∧
    afterlifeSpiritPrinted.manaCost = ManaCost.empty ∧
    afterlifeSpiritPrinted.manaCost.manaValue = 0 ∧
    afterlifeSpiritPrinted.isToken = true ∧
    afterlifeSpiritPrinted.isInstantOrSorcery = false ∧
    afterlifeSpiritPrinted.subtypes.contains .aura = false := by
  have hcols : afterlifeSpiritPrinted.colors = { white := true, black := true } := by
    unfold CardDef.colors afterlifeSpiritPrinted KeywordAbility.hasDevoid KeywordAbility.hasSimple
    have hneq : (KeywordAbility.simple (.mechanic .devoid) == KeywordAbility.simple .flying) = false :=
      rfl
    simp [Keyword.flying, hneq]
    rfl
  have hcnt : afterlifeSpiritPrinted.colors.count = 2 := by
    rw [hcols]; decide
  have his : afterlifeSpiritPrinted.isInstantOrSorcery = false := by
    unfold CardDef.isInstantOrSorcery afterlifeSpiritPrinted
    simp [CardType.isInstantOrSorcery]
  have haura : afterlifeSpiritPrinted.subtypes.contains .aura = false := by
    unfold afterlifeSpiritPrinted Array.contains
    rw [← Array.any_toList]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    cases h : (CardSubtype.aura == CardSubtype.spirit) with
    | false => rfl
    | true =>
      have heq : CardSubtype.aura = CardSubtype.spirit := by
        cases ha : CardSubtype.aura with
        | mk ia =>
          cases hs : CardSubtype.spirit with
          | mk is_ =>
            rw [ha, hs] at h
            exact congrArg CardSubtype.mk (eq_of_beq h)
      have hna : CardSubtype.aura.englishName = "Aura" := aura_englishName_af
      have hns : CardSubtype.spirit.englishName = "Spirit" := spirit_englishName_af
      rw [heq, hns] at hna
      exact absurd hna (by decide)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcols, hcnt, rfl, rfl, rfl, rfl, his, haura⟩

/-- `buildCustomTokenPrinted afterlifeSpiritCustomSpec (some 1) (some 1)` equals
`afterlifeSpiritPrinted`. -/
theorem buildCustomTokenPrinted_afterlifeSpirit :
    buildCustomTokenPrinted afterlifeSpiritCustomSpec (some 1) (some 1) =
      afterlifeSpiritPrinted := by
  unfold buildCustomTokenPrinted afterlifeSpiritCustomSpec afterlifeSpiritPrinted
  have hneq : (#[CardSubtype.spirit] == #[CardSubtype.sculpture, CardSubtype.treasure]) = false := by
    change Array.isEqv #[CardSubtype.spirit] #[CardSubtype.sculpture, CardSubtype.treasure] (· == ·) = false
    unfold Array.isEqv
    have hsz : ¬ (#[CardSubtype.spirit].size = #[CardSubtype.sculpture, CardSubtype.treasure].size) := by
      simp
    simp only [hsz, ↓reduceDIte]
  have hname : CardSubtype.spirit.englishName = "Spirit" := spirit_englishName_af
  have hcol : ({ white := true, black := true } : ColorSet).isColorless = false := by decide
  simp [hneq, hname, hcol]

/-- Context-independent `customTokenPrinted?` realizes `afterlifeSpiritCustomSpec` to
`some afterlifeSpiritPrinted` for any `x`. -/
theorem customTokenPrinted?_afterlifeSpirit (x : Nat) :
    customTokenPrinted? afterlifeSpiritCustomSpec x = some afterlifeSpiritPrinted := by
  unfold customTokenPrinted?
  exact congrArg some buildCustomTokenPrinted_afterlifeSpirit

/-- `EvalExpr.evalValue` evaluates any constant `.const k` directly to `k`. -/
theorem evalValue_const_af (g : Game) (env : EvalEnv) (k : Int) :
    EvalExpr.evalValue g env (.const k) = k := by
  unfold EvalExpr.evalValue EvalExpr.evalValueWith EvalExpr.defaultEvalFuel
  rw [EvalExpr.evalValueFuel.eq_def]
  rfl

/-- `resolveCustomTokenPrinted` realizes `afterlifeSpiritCustomSpec` to `afterlifeSpiritPrinted`
independently of `g` and `env`. -/
theorem resolveCustomTokenPrinted_afterlifeSpirit (g : Game) (env : EvalEnv) :
    resolveCustomTokenPrinted g env afterlifeSpiritCustomSpec = afterlifeSpiritPrinted := by
  unfold resolveCustomTokenPrinted
  have h1 : (afterlifeSpiritCustomSpec.power?.map (EvalExpr.evalValue g env)) = some 1 := by
    simp [afterlifeSpiritCustomSpec, evalValue_const_af]
  have h2 : (afterlifeSpiritCustomSpec.toughness?.map (EvalExpr.evalValue g env)) = some 1 := by
    simp [afterlifeSpiritCustomSpec, evalValue_const_af]
  rw [h1, h2]
  exact buildCustomTokenPrinted_afterlifeSpirit

/-- CR 702.135a / CR 111.5: `Game.resolveTokenPrinted?` unconditionally resolves
`TokenSpec.afterlifeSpirit` to `some afterlifeSpiritPrinted` for any game state `g`, `x`,
`copyEnv`, and `controller`. -/
theorem resolveTokenPrinted?_afterlifeSpirit (g : Game) (x : Nat) (copyEnv : StoredEvalEnv)
    (controller : PlayerId) :
    g.resolveTokenPrinted? TokenSpec.afterlifeSpirit x copyEnv controller =
      some afterlifeSpiritPrinted := by
  unfold Game.resolveTokenPrinted?
  dsimp only [TokenSpec.afterlifeSpirit, TokenSpec.creature]
  change (let printed := resolveCustomTokenPrinted g _ afterlifeSpiritCustomSpec
    if cardFaceIsInstantOrSorcery printed then none else some printed) = some afterlifeSpiritPrinted
  rw [resolveCustomTokenPrinted_afterlifeSpirit]
  simp [cardFaceIsInstantOrSorcery, CardDef.isInstantOrSorcery, CardDef.splitFaces,
    CardType.isInstantOrSorcery, afterlifeSpiritPrinted]

/-! ### 8. CR 702.135a–b / CR 111.1–111.3, 111.7 / CR 113.7a / CR 603.3a / CR 614.1a / CR 616.1 / CR 704.5d / CR 800.4b — Resolution, Token Creation, Replacements & Zone Reducers -/

/-- CR 113.7a / CR 603.3a / CR 800.4b: Evaluating `PlayerExpr.you` under `interpEnv g ctx`
returns `#[ctx.controller]` when `ctx.controller` is still in the game and `#[]` otherwise,
completely independently of `ctx.sourceId` (even after the Afterlife permanent has left the
battlefield). -/
theorem evalPlayer_you_interpEnv_af (g : Game) (ctx : InterpCtx) :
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

/-- CR 702.135a: Resolving `Afterlife 0` (`n = 0`) in `execCreate` creates zero tokens and leaves
`g` completely unchanged (no events, no replacement prompts, no continuations). -/
theorem execCreate_afterlife_zero (g : Game) (ctx : InterpCtx) :
    execCreate g ctx (.tokens .you (.const (Int.ofNat 0)) TokenSpec.afterlifeSpirit {}) =
      (g, #[]) := by
  unfold execCreate
  simp [evalValue_const_af]

/-- CR 702.135a: Stepping `(afterlifeTrigger 0).effect.body` in `stepInterpInstr` leaves `g`
unchanged and advances with no continuations. -/
theorem stepInterpInstr_afterlife_zero (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) :
    stepInterpInstr g ctx queue pc stack (KeywordAbility.afterlifeTrigger 0).effect.body =
      (g, { ctx, queue, pc, stack }, false) := by
  change (let (g1, conts) :=
      execCreate g ctx (.tokens .you (.const (Int.ofNat 0)) TokenSpec.afterlifeSpirit {})
    if !conts.isEmpty then
      let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack) ++ conts
      (g1, ({ ctx, queue := #[], pc := 0, stack } : InterpState), false)
    else (g1, ({ ctx, queue, pc, stack } : InterpState), false)) = _
  rw [execCreate_afterlife_zero]
  rfl

/-- CR 800.4b / CR 702.135a: When `ctx.controller` has already left the game
(`g.stillInGame ctx.controller = false`), resolving `(afterlifeTrigger n).effect.body` in
`execCreate` creates zero tokens and leaves `g` completely unchanged. -/
theorem execCreate_afterlife_departed (g : Game) (ctx : InterpCtx) (n : Nat)
    (hdep : g.stillInGame ctx.controller = false) :
    execCreate g ctx (.tokens .you (.const (Int.ofNat n)) TokenSpec.afterlifeSpirit {}) =
      (g, #[]) := by
  cases n with
  | zero => exact execCreate_afterlife_zero g ctx
  | succ k =>
    unfold execCreate
    dsimp only
    have hval : (EvalExpr.evalValue g (interpEnv g ctx) (.const (Int.ofNat (k + 1)))).toNat = k + 1 := by
      rw [evalValue_const_af]; rfl
    have hne : (k + 1 == 0) = false := by simp
    rw [hval]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, evalPlayer_you_interpEnv_af, hdep]
    unfold execCreateTokensLoop
    dsimp only [Id.run]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl

private theorem execCreateTokensLoop_afterlife_singleton (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (p : PlayerId) (n : Nat) (copyEnv : StoredEvalEnv) (cause : EventCause)
    (hlive : g.stillInGame p = true) :
    execCreateTokensLoop g env ctx #[p] n TokenSpec.afterlifeSpirit {} #[] copyEnv cause =
      let g1 := g.makeTokenSpecBatched p TokenSpec.afterlifeSpirit n ctx.chosenX #[] (some cause)
        copyEnv none none (isEmbalmed := false)
      let g2 := if TokenSpec.afterlifeSpirit == .clue && n == 1
        then g1.logMsg s!"{g1.playerName p} investigates" else g1
      if g2.sbaPaused || g2.pending != .none then
        (g2, #[])
      else
        (applyAfterTokensEnter g2 env ctx g.events.size p {} cause, #[]) := by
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
  generalize g.makeTokenSpecBatched p TokenSpec.afterlifeSpirit n ctx.chosenX #[] (some cause)
    copyEnv none none false = g1
  cases hclue : (TokenSpec.afterlifeSpirit == TokenSpec.clue && n == 1) with
  | true =>
    simp only [↓reduceIte]
    by_cases hp : ((g1.logMsg s!"{g1.playerName p} investigates").sbaPaused ||
        (g1.logMsg s!"{g1.playerName p} investigates").pending != .none) = true <;> simp [hp]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hp : (g1.sbaPaused || g1.pending != .none) = true <;> simp [hp]

/-- CR 702.135a / CR 113.7a / CR 603.3a: For a live controller `ctx.controller` and any `n > 0`,
`execCreate` on `(afterlifeTrigger n).effect.body` delegates directly to `makeTokenSpecBatched`
with `TokenSpec.afterlifeSpirit`, `count = n`, empty `EnterMods`, and empty `extraCounters`,
followed (when not paused) by `applyAfterTokensEnter` with empty `EnterMods`.
(The `== .clue && n == 1` branch only emits a log message; `TokenSpec`'s mutually-derived `BEq`
is opaque to the Lean kernel, so for `n > 1` see `execCreate_afterlife_live_gt_one`, which
simplifies the guard away unconditionally.) -/
theorem execCreate_afterlife_live (g : Game) (ctx : InterpCtx) (n : Nat)
    (hpos : 0 < n) (hlive : g.stillInGame ctx.controller = true) :
    execCreate g ctx (.tokens .you (.const (Int.ofNat n)) TokenSpec.afterlifeSpirit {}) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let g1 := g.makeTokenSpecBatched ctx.controller TokenSpec.afterlifeSpirit n ctx.chosenX #[]
        (some cause) env.toStored none none (isEmbalmed := false)
      let g2 := if TokenSpec.afterlifeSpirit == .clue && n == 1
        then g1.logMsg s!"{g1.playerName ctx.controller} investigates" else g1
      if g2.sbaPaused || g2.pending != .none then
        (g2, #[])
      else
        (applyAfterTokensEnter g2 env ctx g.events.size ctx.controller {} cause, #[]) := by
  unfold execCreate
  dsimp only
  have hval : (EvalExpr.evalValue g (interpEnv g ctx) (.const (Int.ofNat n))).toNat = n := by
    rw [evalValue_const_af]; rfl
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  rw [hval]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, evalPlayer_you_interpEnv_af, hlive]
  exact execCreateTokensLoop_afterlife_singleton g (interpEnv g ctx) ctx ctx.controller n
    (interpEnv g ctx).toStored (interpCause g ctx) hlive

/-- CR 702.135a / CR 113.7a / CR 603.3a: For a live controller `ctx.controller` and `n > 1`,
`execCreate` on `(afterlifeTrigger n).effect.body` reduces directly to `makeTokenSpecBatched`
(with no Clue-investigate log branch) followed by `applyAfterTokensEnter` when unpaused. -/
theorem execCreate_afterlife_live_gt_one (g : Game) (ctx : InterpCtx) (n : Nat)
    (hgt : 1 < n) (hlive : g.stillInGame ctx.controller = true) :
    execCreate g ctx (.tokens .you (.const (Int.ofNat n)) TokenSpec.afterlifeSpirit {}) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let g1 := g.makeTokenSpecBatched ctx.controller TokenSpec.afterlifeSpirit n ctx.chosenX #[]
        (some cause) env.toStored none none (isEmbalmed := false)
      if g1.sbaPaused || g1.pending != .none then
        (g1, #[])
      else
        (applyAfterTokensEnter g1 env ctx g.events.size ctx.controller {} cause, #[]) := by
  rw [execCreate_afterlife_live g ctx n (Nat.lt_trans Nat.zero_lt_one hgt) hlive]
  have hne1 : (n == 1) = false := beq_false_of_ne (Nat.ne_of_gt hgt)
  simp only [hne1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem foldl_fst_preserved_af {α β γ : Type} (xs : Array α) (init : β × γ)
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

/-- With empty `EnterMods` (`{}`), `applyAfterTokensEnter` performs no post-entry mutations
(no keyword grants, goading, attachments, or delayed triggers); when a batch is still open or
`pending ≠ .none`, it is the exact identity on `g`. -/
theorem applyAfterTokensEnter_emptyMods_of_batch_or_pending (g : Game) (env : EvalEnv)
    (ctx : InterpCtx) (startEventIdx : Nat) (p : PlayerId) (cause : EventCause)
    (hguard : g.currentBatch.isSome = true ∨ g.pending ≠ .none) :
    applyAfterTokensEnter g env ctx startEventIdx p {} cause = g := by
  unfold applyAfterTokensEnter
  dsimp only
  rw [foldl_fst_preserved_af (g.tokensCreatedSince startEventIdx) (g, false) _ (fun ⟨g0, b0⟩ tid => by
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

/-- CR 702.135a: `makeTokenSpecBatched` with `n = 0` clears `recentTokenIds` and creates no
tokens when not `sbaPaused` (and is a no-op when `sbaPaused`). -/
theorem makeTokenSpecBatched_afterlife_zero (g : Game) (p : PlayerId) (x : Nat)
    (cause : Option EventCause) (copyEnv : StoredEvalEnv) :
    g.makeTokenSpecBatched p TokenSpec.afterlifeSpirit 0 x #[] cause copyEnv none none false =
      if g.sbaPaused then g else g.change (.recentTokenIds #[]) := by
  unfold makeTokenSpecBatched
  cases g.sbaPaused <;> simp

/-- CR 800.4b / CR 702.135a: `makeTokenSpecBatched` creates no tokens when `p` has left the game
(`g.stillInGame p = false`). -/
theorem makeTokenSpecBatched_afterlife_departed (g : Game) (p : PlayerId) (n x : Nat)
    (cause : Option EventCause) (copyEnv : StoredEvalEnv) (hdep : g.stillInGame p = false) :
    g.makeTokenSpecBatched p TokenSpec.afterlifeSpirit n x #[] cause copyEnv none none false =
      if g.sbaPaused then g else g.change (.recentTokenIds #[]) := by
  unfold makeTokenSpecBatched
  cases g.sbaPaused <;> simp [hdep]

/-- CR 702.135a / CR 111.5: For a live controller `p`, `n > 0`, and `sbaPaused = false`,
`createKindTokens` on `TokenSpec.afterlifeSpirit` unconditionally resolves `afterlifeSpiritPrinted`
and delegates directly to `createToken` with `count := n`, `tapped := false`, `attacking := false`,
and `extraCounters := #[]`. -/
theorem createKindTokens_afterlife_live (g : Game) (p : PlayerId) (n x : Nat)
    (resetRecent : Bool) (cause : Option EventCause) (copyEnv : StoredEvalEnv)
    (hnotPaused : g.sbaPaused = false) (hlive : g.stillInGame p = true) (hpos : 0 < n) :
    g.createKindTokens p TokenSpec.afterlifeSpirit n (tapped := false) (attacking := false)
        (attackingTarget := none) (resetRecent := resetRecent) (cause := cause)
        (copyEnv := copyEnv) (x := x) (extraCounters := #[]) (attachToPlayer := none)
        (attachToHost := none) (isEmbalmed := false) =
      let g0 := if resetRecent then g.change (.recentTokenIds #[]) else g
      (g0.createToken p afterlifeSpiritPrinted (tapped := false) (attacking := false)
        (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
        (cause := cause) (count := n) (attachToPlayer := none) (attachToHost := none)
        (isEmbalmed := false)).1 := by
  unfold createKindTokens
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp only [hnotPaused, hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne]
  have hres := resolveTokenPrinted?_afterlifeSpirit
    (if resetRecent then g.change (.recentTokenIds #[]) else g) x
    (if x > 0 then { copyEnv with chosenX := x } else copyEnv) p
  change (match (if resetRecent then g.change (.recentTokenIds #[]) else g).resolveTokenPrinted?
      TokenSpec.afterlifeSpirit x (if x > 0 then { copyEnv with chosenX := x } else copyEnv)
      (controller := p) with
    | none => _
    | some printed => _) = _
  rw [hres]
  rfl

/-- CR 702.135a: `createToken` with `count = 0` leaves `g` unchanged. -/
theorem createToken_afterlife_zero (g : Game) (p : PlayerId) (cause : Option EventCause) :
    (g.createToken p afterlifeSpiritPrinted (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := 0) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)).1 = g := by
  unfold createToken
  rfl

/-- CR 800.4b / CR 702.135a: `createToken` with `g.stillInGame p = false` creates no tokens (only
logs the CR 800.4b message, leaving `g.objects` unchanged). -/
theorem createToken_afterlife_departed (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause) (hpos : 0 < n) (hnotPaused : g.sbaPaused = false)
    (hdep : g.stillInGame p = false) :
    (g.createToken p afterlifeSpiritPrinted (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := n) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)).1 = g.logMsg "no token is created (CR 800.4b)" := by
  unfold createToken
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp [hne, hnotPaused, hdep]

/-- Initial `ProposedTokenBatch` constructed by `createToken` for `Afterlife n`. -/
def afterlifeProposedBatch (p : PlayerId) (n : Nat) (cause : Option EventCause) :
    ProposedTokenBatch :=
  { controller := p
    printed := afterlifeSpiritPrinted
    count := n
    tapped := false
    attacking := false
    attackingTarget := none
    extraCounters := #[]
    attachToPlayer := none
    attachToHost := none
    cause := cause
    isEmbalmed := false }

/-- CR 616.1 / CR 702.135a: When non-commuting token-creation replacements require an affected-player
choice (`replaceTokenBatchesChoice` returns `some (chooser, choices)`), `createToken` pauses via
`promptChooseReplacement` without prematurely creating tokens. -/
theorem createToken_afterlife_replacement_pause (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause) (batches : Array ProposedTokenBatch)
    (applied : Array ReplacementId) (chooser : PlayerId) (choices : Array ReplacementId)
    (hpos : 0 < n) (hnotPaused : g.sbaPaused = false) (hlive : g.stillInGame p = true)
    (hrep : g.replaceTokenBatchesChoice #[afterlifeProposedBatch p n cause] (applyFoodBonus := true) =
      (batches, applied, some (chooser, choices))) :
    (g.createToken p afterlifeSpiritPrinted (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := n) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)).1 =
      g.promptChooseReplacement chooser choices
        (.createToken p afterlifeSpiritPrinted false false none true #[] true cause n none none false) := by
  unfold createToken
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hproh : g.tokenProhibited p afterlifeSpiritPrinted = false := by
    simp [tokenProhibited, effectiveEnteringFace, enteringBackFaceUpTarget?,
      canEnterTransformedFace, cardFaceIsInstantOrSorcery, CardDef.isInstantOrSorcery,
      CardDef.splitFaces, CardType.isInstantOrSorcery, afterlifeSpiritPrinted]
  simp only [hne, hnotPaused, hlive, hproh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold afterlifeProposedBatch at hrep
  simp only [hrep]

/-- CR 614.1a / CR 616.1 / CR 702.135a: When `replaceTokenBatchesChoice` resolves without pausing
(returning `(batches, applied, none)`—covering both unmodified `#[afterlifeProposedBatch p n cause]`
and token-doubling / replacement-modified `batches`), `createToken` consumes `applied` and
delegates to `createTokenBatches (expandTokenBatches batches)`. -/
theorem createToken_afterlife_replacement_applied (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause) (batches : Array ProposedTokenBatch)
    (applied : Array ReplacementId)
    (hpos : 0 < n) (hnotPaused : g.sbaPaused = false) (hlive : g.stillInGame p = true)
    (hrep : g.replaceTokenBatchesChoice #[afterlifeProposedBatch p n cause] (applyFoodBonus := true) =
      (batches, applied, none)) :
    (g.createToken p afterlifeSpiritPrinted (tapped := false) (attacking := false)
      (attackingTarget := none) (extraCounters := #[]) (recordRecent := true)
      (cause := cause) (count := n) (attachToPlayer := none) (attachToHost := none)
      (isEmbalmed := false)) =
      (g.consumeReplacementOrder applied).createTokenBatches (expandTokenBatches batches)
        (attacking := false) (attackingTarget := none) (extraCounters := #[])
        (recordRecent := true) (cause := cause) := by
  unfold createToken
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hproh : g.tokenProhibited p afterlifeSpiritPrinted = false := by
    simp [tokenProhibited, effectiveEnteringFace, enteringBackFaceUpTarget?,
      canEnterTransformedFace, cardFaceIsInstantOrSorcery, CardDef.isInstantOrSorcery,
      CardDef.splitFaces, CardType.isInstantOrSorcery, afterlifeSpiritPrinted]
  simp only [hne, hnotPaused, hlive, hproh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold afterlifeProposedBatch at hrep
  simp only [hrep]

/-- CR 702.135a / CR 614.1a / CR 616.1: Expanding a singleton `ProposedTokenBatch` `#[b]` via
`expandTokenBatches` yields `Array.replicate b.count { b with count := 1 }` — so an unreplaced
`Afterlife n` batch expands to exactly `n` unit Spirit batches, and a doubled batch (`2 * n`)
expands to `2 * n` unit Spirit batches. -/
theorem expandTokenBatches_singleton (b : ProposedTokenBatch) :
    expandTokenBatches #[b] = Array.replicate b.count { b with count := 1 } := by
  unfold expandTokenBatches
  dsimp only [Id.run]
  rw [← Array.forIn_toList]
  have htoList : (#[b] : Array ProposedTokenBatch).toList = [b] := rfl
  rw [htoList]
  simp only [List.forIn_cons, List.forIn_nil, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure, bind]
  have hfold := forIn_list_foldl_id_af (List.range' 0 b.count 1) (#[] : Array ProposedTokenBatch)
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

/-- CR 702.135a / CR 614.1a: Expanding an empty replaced token batch list (e.g. replacement reducing
created tokens to 0) yields `#[]`. -/
theorem expandTokenBatches_empty : expandTokenBatches #[] = #[] := rfl

private theorem mem_putObject_objects_af (g : Game) (o : GameObject) :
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

private theorem insertIntoZoneList_battlefield_af (g : Game) (id : ObjectId)
    (libPos : Option LibraryPosition) :
    g.insertIntoZoneList id .battlefield libPos = g := rfl

/-- CR 702.135a / CR 111.1–111.3 / CR 702.9: Applying `applyZoneCreatedEvent` for an Afterlife
Spirit token snapshot (`printed = some afterlifeSpiritPrinted`, `zone = .battlefield`, `token = true`,
untapped, face up, phased in, not attacking) materializes a battlefield `GameObject` owned and
controlled by `p` with `printed = afterlifeSpiritPrinted` (1/1 white and black Spirit creature
token with flying, `isToken = true`, mana value 0), untapped and summoning sick. -/
theorem applyZoneCreatedEvent_afterlifeSpirit (g : Game) (eo : EventObject) (p : PlayerId)
    (evIdx? : Option Nat)
    (hprinted : eo.printed = some afterlifeSpiritPrinted)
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
      obj.printed = afterlifeSpiritPrinted ∧
      obj.status.tapped = false ∧
      obj.status.summoningSick = true ∧
      obj.status.phasedOut = false ∧
      obj.status.faceDown = false ∧
      obj.status.attackingTarget = none := by
  intro g'
  dsimp only [g']
  unfold applyZoneCreatedEvent
  have hcard : adjustTokenCardDef true eo.toCardDef = afterlifeSpiritPrinted := by
    simp [EventObject.toCardDef, hprinted, adjustTokenCardDef, afterlifeSpiritPrinted]
  simp only [hzone, howner, hctrl, hdefCtrl, htok, htapped, hphased, hfd, hatk, hcnts,
    Array.isEmpty_empty, ↓reduceIte, insertIntoZoneList_battlefield_af]
  exact ⟨_, mem_putObject_objects_af g _, rfl, rfl, rfl, rfl, rfl, hcard, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 603.3a / CR 702.135a: Putting an Afterlife triggered ability onto the stack via
`applyTriggerQueueEvent` places a fresh stack object recording `controller = some controller`
(the permanent's controller when it died, not necessarily its owner when stolen). -/
theorem applyTriggerQueueEvent_putOnStack_afterlife_controller (g : Game)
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
  exact ⟨_, mem_putObject_objects_af g _, rfl, rfl, rfl⟩

/-- CR 111.7 / CR 704.5d: Applying `applyZoneCeasedEvent` for an off-battlefield token with
`eo.id = some tid` on a valid game state with distinct object IDs removes every object with id
`tid` from `g.objects`. -/
theorem applyZoneCeasedEvent_removes_token_af (g : Game) (eo : EventObject) (tid : ObjectId)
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

end Game
end Mtg.Engine
