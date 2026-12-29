import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Deck
import Mtg.Engine.Game.ManaAbilities.Defs
import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.OptionalStep
import Mtg.Engine.Game.Interpreter.ContStep
import Mtg.Engine.Proofs.RulesRecoverLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.59 Recover Rendering, Color Identity, Look-Back Trigger, Life-Payment, & Optional Resolution Proofs (`Mtg.Engine.Proofs.RulesRecover`)

Re-exports `Mtg.Engine.Proofs.RulesRecoverLayer6` (AST, `AstFold`, `AstTransform`, Layer-3
`HasTextChange` functoriality, `KeywordAbility.expand`, `recoverTrigger` structural properties &
injectivity, CR 113.2c cumulativity & `expandedKeywordTriggers`, CR 122.1b counter absence,
CR 113.6 / 702.178b graveyard-only `keywordFunctionsInZone`, and CR 613.1f Layer-6 removal &
agreement) and proves the complete CR 702.59a runtime semantics:

- **Canonical `ToOracle` rendering & CR 903.4 Commander color identity** (`Card/CostManaPrint.lean`,
  `Deck.lean`): mana-only, non-mana em-dash (including *Garza's Assassin*'s
  `"Recover—Pay half your life, rounded up."`), wildcard empty-cost rendering, and
  `keywordColors (.recover c) = costSpecColors c`.
- **CR 702.59a / CR 603.6c / CR 603.10a / CR 603.2c / CR 603.2d / CR 713.8 look-back graveyard
  trigger matching** (`Game/TriggerMatch/Patterns.lean`, `RulesTriggerCombatShared.lean`):
  `patternCouldMatchMask`, `BatchEventMask.ofBatch`, exact `zoneEndpointMatches` characterization
  for `.battlefield` and `.yourGraveyard` (owner-graveyard isolation), positive match on creature
  dying to your graveyard, negative exclusions for exile replacement (*Rest in Peace*), hand
  discard, library mill, opponent's graveyard, phased-out permanents, and CR 713.8 melded
  secondary events, plus permanent-only `extraTriggerCopies` exclusion for graveyard objects.
- **CR 107.1b / CR 119.4 / CR 119.8 / CR 605.3a / CR 608.2g life payment & mana-ability timing**
  (`Card/ExprTypes.lean`, `Game/Layers/Layer7.lean`, `Game/ManaAbilities/Defs.lean`): exact
  closed-form half-life-rounded-up arithmetic (even, odd, zero, and negative life clamping),
  0-life payability even under `playerLifeTotalCantChange`, positive-life unpayability under
  `playerCantLoseLife` / `playerLifeTotalCantChange`, and mana-ability activation permission
  during mana vs. non-mana Recover prompts.
- **CR 702.59a / CR 400.7 optional resolution continuation dispatch** (`Game/Interpreter/ContStep.lean`):
  `.afterOptionalCost` queues `#[recoverReturnInstr]` when paid (`accepted? = some true`) and
  `#[recoverExileInstr]` when declined (`accepted? = some false` or `none`).
-/

namespace Mtg.Engine

private local instance instLawfulBEqPlayerIdRec : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

/-! ### 1. Canonical `ToOracle` Rendering & CR 903.4 Commander Color Identity -/

/-- CR 903.4: Mana symbols inside `Recover [cost]` contribute to Commander color identity via
`keywordColors`. -/
theorem keywordColors_recover (c : CostSpec) :
    keywordColors (.recover c) = costSpecColors c := rfl

/-- Wildcard empty-cost `.recover {}` renders as bare `"recover"` (for `"loses recover"`). -/
theorem toOracleStr_recover_empty :
    KeywordAbility.toOracleStr { capitalize := false } (.recover {}) = "recover" := rfl

/-- Non-empty pure mana `CostSpec.ofMana mc` is mana-only, non-empty, and recovers `mc` via
`CostSpec.manaCost`. -/
theorem costSpec_ofMana_recover_props (mc : ManaCost) (hne : mc.symbols.isEmpty = false) :
    (CostSpec.ofMana mc).isManaOnly = true ∧
    (CostSpec.ofMana mc).isEmpty = false ∧
    (CostSpec.ofMana mc).manaCost = mc := by
  have hneArr : mc.symbols ≠ #[] := by
    intro h; simp [h] at hne
  refine ⟨?_, ?_, ?_⟩
  · simp [CostSpec.ofMana, CostSpec.isManaOnly, hneArr]
  · simp [CostSpec.ofMana, CostSpec.isEmpty, hneArr]
  · cases mc with
    | mk syms =>
      simp only [CostSpec.ofMana, CostSpec.manaCost, Array.isEmpty_iff] at *
      simp [hneArr]

/-! ### 2. CR 702.59a / CR 603.6c / CR 603.10a / CR 603.2d Trigger Matching & Look-Back -/

/-- CR 603.6c / 603.10a: `patternCouldMatchMask` for Recover's pattern depends exclusively on
`m.hasZoneLeave`. -/
theorem patternCouldMatchMask_recover (m : Game.BatchEventMask) :
    Game.patternCouldMatchMask m KeywordAbility.recoverPattern = m.hasZoneLeave := by
  have hbf : ZoneEndpointSpec.battlefield.isBattlefieldOnly = true := by
    simp [ZoneEndpointSpec.isBattlefieldOnly, ZoneEndpointSpec.battlefield, ZoneEndpointSpec.ofZone]
    decide
  have hgy : ZoneEndpointSpec.yourGraveyard.isBattlefieldOnly = false := by
    simp [ZoneEndpointSpec.isBattlefieldOnly, ZoneEndpointSpec.yourGraveyard, ZoneEndpointSpec.ofOwnedZone]
    decide
  simp [Game.patternCouldMatchMask, KeywordAbility.recoverPattern, hbf, hgy]

/-- A non-phased-out permanent moving from `.battlefield` to `.graveyard owner` sets
`hasZoneLeave = true` in `BatchEventMask.ofBatch`. -/
theorem batchEventMask_ofBatch_singleton_bf_to_gy (turn : Nat) (before after : EventObject)
    (owner : PlayerId) (verb : ZoneVerb) (actor : Option PlayerId) (meldSec : Bool)
    (cause : EventCause) (hph : before.phasedOut = false) :
    (Game.BatchEventMask.ofBatch
      #[GameEvent.rules turn (.zone (.moved before after .battlefield (.graveyard owner) verb actor #[] none meldSec)) cause]
      false).hasZoneLeave = true := by
  have hstep :
      (Game.BatchEventMask.ofBatch
        #[GameEvent.rules turn (.zone (.moved before after .battlefield (.graveyard owner) verb actor #[] none meldSec)) cause]
        false).hasZoneLeave =
        (false || (Zone.battlefield == Zone.battlefield && Zone.graveyard owner != Zone.battlefield && !before.phasedOut)) := by
    rfl
  rw [hstep, hph]
  rfl

/-- Exact characterization of `ZoneEndpointSpec.battlefield` in `zoneEndpointMatches`:
matches if and only if `z = .battlefield`. -/
theorem zoneEndpointMatches_battlefield_iff (board : Game) (src : GameObject)
    (srcCtrl : PlayerId) (z : Zone) :
    Game.zoneEndpointMatches board src srcCtrl .battlefield z none = true ↔ z = .battlefield := by
  unfold Game.zoneEndpointMatches ZoneEndpointSpec.battlefield ZoneEndpointSpec.ofZone Array.contains
  cases z <;> simp <;> decide

/-- Exact characterization of `ZoneEndpointSpec.yourGraveyard` in `zoneEndpointMatches`:
matches if and only if `z = .graveyard srcCtrl` and `srcCtrl` is still in the game
(owner-graveyard isolation & departed-player exclusion, CR 400.3 / 702.59a / 800.4a / 810.5). -/
theorem zoneEndpointMatches_yourGraveyard_iff (board : Game) (src : GameObject)
    (srcCtrl : PlayerId) (z : Zone) :
    Game.zoneEndpointMatches board src srcCtrl .yourGraveyard z none = true ↔
      z = .graveyard srcCtrl ∧ board.stillInGame srcCtrl = true := by
  unfold Game.zoneEndpointMatches ZoneEndpointSpec.yourGraveyard ZoneEndpointSpec.ofOwnedZone
    Array.contains
  cases z with
  | graveyard p =>
    have hpf : board.matchTriggerPlayerFilter src srcCtrl PlayerFilter.you p none =
        (board.stillInGame p && (p == srcCtrl)) := by
      unfold Game.matchTriggerPlayerFilter Game.matchStaticPlayerFilterL5
        Game.matchStaticPlayerFilterCore EvalExpr.matchesPlayerFilterWith EvalExpr.defaultEvalFuel
      rw [EvalExpr.matchesPlayerFilterFuel.eq_def]
      dsimp only [PlayerFilter.you]
      have hpred : ∀ (ops : EvalExpr.CharacteristicOps) (env : EvalEnv),
          EvalExpr.boardState board env = board →
          EvalExpr.evalPlayerPredFuel ops board env p .any false 4095 =
            (if !false && !board.stillInGame p then false else true) := by
        intro ops env hst
        rw [EvalExpr.evalPlayerPredFuel.eq_def]
        dsimp only
        rw [hst]
        rfl
      rw [hpred _ _ rfl]
      have hst : ∀ (env : EvalEnv), env.lookBackState? = none → EvalExpr.boardState board env = board := by
        intro env h; unfold EvalExpr.boardState; simp [h]
      rw [hst _ rfl]
      unfold EvalExpr.matchesPlayerRelation
      dsimp only
      cases board.stillInGame p <;> simp <;> rfl
    simp [hpf]
    constructor
    · rintro ⟨_, hstill, rfl⟩
      exact ⟨rfl, hstill⟩
    · rintro ⟨heq, hstill⟩
      cases heq
      exact ⟨rfl, hstill, rfl⟩
  | library _ | hand _ | outside _ =>
    constructor
    · intro h
      simp at h
      exact absurd h.1 (by decide)
    · rintro ⟨h, _⟩; cases h
  | battlefield | stack | exile | command | ante =>
    simp

private theorem recover_usesLookBack :
    KeywordAbility.recoverPattern.usesLookBack = true :=
  (KeywordAbility.recoverTrigger_properties {}).2.2.2.2.2.2.1

private theorem zoneEndpointMatches_battlefield_false_of_ne (board : Game) (src : GameObject)
    (srcCtrl : PlayerId) (z : Zone) (hne : z ≠ .battlefield) :
    Game.zoneEndpointMatches board src srcCtrl .battlefield z none = false :=
  Bool.eq_false_iff.mpr fun h => hne ((zoneEndpointMatches_battlefield_iff board src srcCtrl z).mp h)

private theorem zoneEndpointMatches_yourGraveyard_false_of_ne (board : Game) (src : GameObject)
    (srcCtrl : PlayerId) (z : Zone) (hne : z ≠ .graveyard srcCtrl) :
    Game.zoneEndpointMatches board src srcCtrl .yourGraveyard z none = false :=
  Bool.eq_false_iff.mpr fun h => hne ((zoneEndpointMatches_yourGraveyard_iff board src srcCtrl z).mp h).1

private theorem forIn_singleton_eq_rec {α β : Type} (x : α) (init : β)
    (f : α → β → Id (ForInStep β)) (res : β)
    (h : f x init = pure (ForInStep.yield res)) :
    Id.run (forIn [x] init f) = res := by
  simp only [List.forIn_cons, List.forIn_nil, h, Id.run, pure, bind]

private theorem matchZoneAndResourcePattern_recover_singleton_moved (pre : GameSnapshot)
    (post board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (evFrom evTo : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (meldSec : Bool) (cause : EventCause) :
    Game.matchZoneAndResourcePattern pre post
      #[GameEvent.rules turn (.zone (.moved before after evFrom evTo verb actor #[] none meldSec)) cause]
      board src srcCtrl .perOccurrence KeywordAbility.recoverPattern .unlimited none =
      (let isEnter := evFrom != .battlefield && evTo == .battlefield
       let isLeaveBf := evFrom == .battlefield && evTo != .battlefield
       let suppressed := isEnter && (after.phasedOut || post.eventSuppressedByKarn
         (GameEvent.rules turn (.zone (.moved before after evFrom evTo verb actor #[] none meldSec)) cause) (some src))
       let phasedLeave := isLeaveBf && before.phasedOut
       let skipMeldLookBack := meldSec && KeywordAbility.recoverPattern.usesLookBack
       let hit? : Option Game.TriggerMatchPayload :=
         if !suppressed && !phasedLeave && !skipMeldLookBack then
           let zOk :=
             (ZoneEndpointSpec.battlefield != .any || evFrom != evTo) &&
             Game.zoneEndpointMatches board src srcCtrl .battlefield evFrom none &&
               Game.zoneEndpointMatches board src srcCtrl .yourGraveyard evTo none
           if zOk && true && true && true then
             let subjObj :=
               if KeywordAbility.recoverPattern.usesLookBack then Game.findTriggerEventObj pre before
               else if isEnter then Game.findTriggerEventObj post after
               else Game.findTriggerEventObj board after
             let subjCtrl :=
               if KeywordAbility.recoverPattern.usesLookBack then
                 (before.controller.orElse (fun _ => pre.controllerOf subjObj)).getD before.owner
               else
                 (after.controller.orElse (fun _ => board.controllerOf subjObj)).getD after.owner
             if board.evalTriggerPred src srcCtrl subjObj (.hasType .creature) none then
               let lkp := if isLeaveBf then some (pre.snapshotPower subjObj) else none
               some {
                 eventIdx := 0, cause := some subjObj, causeIds := #[],
                 causeController := some subjCtrl,
                 lastKnownPower := lkp, groupPlayer? := some subjCtrl,
                 groupSourceId? := some subjObj.id }
             else none
           else none
         else none
       match hit? with
       | some h => #[h]
       | none => #[]) := by
  unfold Game.matchZoneAndResourcePattern
  dsimp only [KeywordAbility.recoverPattern]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrange : [0 : (#[GameEvent.rules turn (.zone (.moved before after evFrom evTo verb actor #[] none meldSec)) cause]).size].size = 1 := by
    simp [Std.Legacy.Range.size]
  have hlist : List.range' 0 ([0 : (#[GameEvent.rules turn (.zone (.moved before after evFrom evTo verb actor #[] none meldSec)) cause]).size].size) 1 = [0] := by
    rw [hrange]; rfl
  rw [hlist]
  apply forIn_singleton_eq_rec
  have hget :
      (#[GameEvent.rules turn (.zone (.moved before after evFrom evTo verb actor #[] none meldSec)) cause])[0]? =
      some (GameEvent.rules turn (.zone (.moved before after evFrom evTo verb actor #[] none meldSec)) cause) := rfl
  dsimp only [pure, bind]
  rw [hget]
  dsimp only
  let hit? : Option Game.TriggerMatchPayload :=
    let isEnter := evFrom != .battlefield && evTo == .battlefield
    let isLeaveBf := evFrom == .battlefield && evTo != .battlefield
    let suppressed := isEnter && (after.phasedOut || post.eventSuppressedByKarn
      (GameEvent.rules turn (.zone (.moved before after evFrom evTo verb actor #[] none meldSec)) cause) (some src))
    let phasedLeave := isLeaveBf && before.phasedOut
    let skipMeldLookBack := meldSec && KeywordAbility.recoverPattern.usesLookBack
    if !suppressed && !phasedLeave && !skipMeldLookBack then
      let zOk :=
        (ZoneEndpointSpec.battlefield != .any || evFrom != evTo) &&
        Game.zoneEndpointMatches board src srcCtrl .battlefield evFrom none &&
          Game.zoneEndpointMatches board src srcCtrl .yourGraveyard evTo none
      if zOk && true && true && true then
        let subjObj :=
          if KeywordAbility.recoverPattern.usesLookBack then Game.findTriggerEventObj pre before
          else if isEnter then Game.findTriggerEventObj post after
          else Game.findTriggerEventObj board after
        let subjCtrl :=
          if KeywordAbility.recoverPattern.usesLookBack then
            (before.controller.orElse (fun _ => pre.controllerOf subjObj)).getD before.owner
          else
            (after.controller.orElse (fun _ => board.controllerOf subjObj)).getD after.owner
        if board.evalTriggerPred src srcCtrl subjObj (.hasType .creature) none then
          let lkp := if isLeaveBf then some (pre.snapshotPower subjObj) else none
          some {
            eventIdx := 0, cause := some subjObj, causeIds := #[],
            causeController := some subjCtrl,
            lastKnownPower := lkp, groupPlayer? := some subjCtrl,
            groupSourceId? := some subjObj.id }
        else none
      else none
    else none
  have hyield : ∀ (a b : Option Game.TriggerMatchPayload), a = b →
      (if let some h := a then ForInStep.yield (#[].push h) else ForInStep.yield #[]) =
        ForInStep.yield (match b with | some h => #[h] | none => #[]) := by
    intro a b hab
    subst hab
    cases a <;> rfl
  exact hyield hit? hit? rfl

/-- CR 702.59a / 614.6: A creature exiled instead of going to a graveyard (e.g., *Rest in Peace*)
never matches Recover's trigger pattern. -/
theorem matchZoneAndResourcePattern_recover_exile_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (verb : ZoneVerb) (actor : Option PlayerId) (cause : EventCause) :
    Game.matchZoneAndResourcePattern pre post
      #[GameEvent.rules turn (.zone (.moved before after .battlefield .exile verb actor #[] none false)) cause]
      board src srcCtrl .perOccurrence KeywordAbility.recoverPattern .unlimited none = #[] := by
  rw [matchZoneAndResourcePattern_recover_singleton_moved]
  have hto := zoneEndpointMatches_yourGraveyard_false_of_ne board src srcCtrl .exile (by intro h; cases h)
  simp [hto]

/-- CR 702.59a: A creature card discarded from hand to your graveyard never matches Recover's
trigger pattern (`fromZ = .battlefield`). -/
theorem matchZoneAndResourcePattern_recover_hand_to_gy_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (handOwner gyOwner : PlayerId) (verb : ZoneVerb)
    (actor : Option PlayerId) (cause : EventCause) :
    Game.matchZoneAndResourcePattern pre post
      #[GameEvent.rules turn (.zone (.moved before after (.hand handOwner) (.graveyard gyOwner) verb actor #[] none false)) cause]
      board src srcCtrl .perOccurrence KeywordAbility.recoverPattern .unlimited none = #[] := by
  rw [matchZoneAndResourcePattern_recover_singleton_moved]
  have hfrom := zoneEndpointMatches_battlefield_false_of_ne board src srcCtrl (.hand handOwner) (by intro h; cases h)
  simp [hfrom]

/-- CR 702.59a: A creature card milled from library to your graveyard never matches Recover's
trigger pattern (`fromZ = .battlefield`). -/
theorem matchZoneAndResourcePattern_recover_library_to_gy_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (libOwner gyOwner : PlayerId) (verb : ZoneVerb)
    (actor : Option PlayerId) (cause : EventCause) :
    Game.matchZoneAndResourcePattern pre post
      #[GameEvent.rules turn (.zone (.moved before after (.library libOwner) (.graveyard gyOwner) verb actor #[] none false)) cause]
      board src srcCtrl .perOccurrence KeywordAbility.recoverPattern .unlimited none = #[] := by
  rw [matchZoneAndResourcePattern_recover_singleton_moved]
  have hfrom := zoneEndpointMatches_battlefield_false_of_ne board src srcCtrl (.library libOwner) (by intro h; cases h)
  simp [hfrom]

/-- CR 702.59a / CR 400.3 / CR 810.5: A creature put into another player's graveyard (`gyOwner ≠ srcCtrl`)
never matches `srcCtrl`'s Recover trigger pattern. -/
theorem matchZoneAndResourcePattern_recover_other_graveyard_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl gyOwner : PlayerId) (turn : Nat)
    (before after : EventObject) (verb : ZoneVerb) (actor : Option PlayerId) (cause : EventCause)
    (hne : gyOwner ≠ srcCtrl) :
    Game.matchZoneAndResourcePattern pre post
      #[GameEvent.rules turn (.zone (.moved before after .battlefield (.graveyard gyOwner) verb actor #[] none false)) cause]
      board src srcCtrl .perOccurrence KeywordAbility.recoverPattern .unlimited none = #[] := by
  rw [matchZoneAndResourcePattern_recover_singleton_moved]
  have hto := zoneEndpointMatches_yourGraveyard_false_of_ne board src srcCtrl (.graveyard gyOwner)
    (fun h => hne (Zone.graveyard.inj h))
  simp [hto]

/-- CR 702.26b / 702.59a: A phased-out permanent leaving the battlefield never matches Recover's
trigger pattern. -/
theorem matchZoneAndResourcePattern_recover_phasedOut_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (verb : ZoneVerb) (actor : Option PlayerId) (cause : EventCause)
    (hph : before.phasedOut = true) :
    Game.matchZoneAndResourcePattern pre post
      #[GameEvent.rules turn (.zone (.moved before after .battlefield (.graveyard srcCtrl) verb actor #[] none false)) cause]
      board src srcCtrl .perOccurrence KeywordAbility.recoverPattern .unlimited none = #[] := by
  rw [matchZoneAndResourcePattern_recover_singleton_moved]
  have hne : (Zone.graveyard srcCtrl != Zone.battlefield) = true := rfl
  have hbf : (Zone.battlefield == Zone.battlefield) = true := rfl
  simp [hph, hne, hbf]

/-- CR 713.8 / 702.59a: The secondary half of a melded permanent dying (`meldSecondary = true`)
is skipped for look-back triggers, so a melded creature dying triggers Recover at most once. -/
theorem matchZoneAndResourcePattern_recover_meldSecondary_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (verb : ZoneVerb) (actor : Option PlayerId) (cause : EventCause) :
    Game.matchZoneAndResourcePattern pre post
      #[GameEvent.rules turn (.zone (.moved before after .battlefield (.graveyard srcCtrl) verb actor #[] none true)) cause]
      board src srcCtrl .perOccurrence KeywordAbility.recoverPattern .unlimited none = #[] := by
  rw [matchZoneAndResourcePattern_recover_singleton_moved]
  simp [recover_usesLookBack]

/-- CR 702.59a / CR 603.6c / CR 603.10a / CR 800.4a: A non-phased-out creature (per look-back
evaluation in `pre`) put into living `srcCtrl`'s graveyard from the battlefield produces a
Recover trigger match hit. -/
theorem matchZoneAndResourcePattern_recover_hit (pre : GameSnapshot) (post : Game)
    (board : Game) (src : GameObject) (srcCtrl : PlayerId) (turn : Nat)
    (before after : EventObject) (verb : ZoneVerb) (actor : Option PlayerId) (cause : EventCause)
    (hph : before.phasedOut = false)
    (hstill : board.stillInGame srcCtrl = true)
    (hcrea : board.evalTriggerPred src srcCtrl (Game.findTriggerEventObj pre before)
      (.hasType .creature) none = true) :
    (Game.matchZoneAndResourcePattern pre post
      #[GameEvent.rules turn (.zone (.moved before after .battlefield (.graveyard srcCtrl) verb actor #[] none false)) cause]
      board src srcCtrl .perOccurrence KeywordAbility.recoverPattern .unlimited none).size = 1 := by
  rw [matchZoneAndResourcePattern_recover_singleton_moved]
  have hfrom : Game.zoneEndpointMatches board src srcCtrl .battlefield .battlefield none = true :=
    (zoneEndpointMatches_battlefield_iff board src srcCtrl .battlefield).mpr rfl
  have hto : Game.zoneEndpointMatches board src srcCtrl .yourGraveyard (.graveyard srcCtrl) none = true :=
    (zoneEndpointMatches_yourGraveyard_iff board src srcCtrl (.graveyard srcCtrl)).mpr ⟨rfl, hstill⟩
  have hne : (Zone.graveyard srcCtrl != Zone.battlefield) = true := rfl
  have hbfNe : (Zone.battlefield != Zone.battlefield) = false := rfl
  have hbfNeAny : (ZoneEndpointSpec.battlefield != ZoneEndpointSpec.any) = true := by
    decide
  simp [hph, hfrom, hto, hne, hbfNe, hbfNeAny, recover_usesLookBack, hcrea]

/-- CR 110.1 / CR 603.2d / CR 702.59a: A card in a graveyard is not a permanent, emblem, or spell,
so permanent-only death-trigger doublers (`Game.extraTriggerCopies`, e.g. *Teysa Karlov*) add `0`
extra copies to Recover triggers. -/
theorem extraTriggerCopies_graveyard_zero (g : Game) (controller owner : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hgy : source.zone = .graveyard owner) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 := by
  apply Game.TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem
  · simp [GameObject.isOnBattlefield, hgy]
    exact fun h => Bool.noConfusion h
  · simp [hgy]
    exact fun h => Bool.noConfusion h
  · simp [hgy]
    exact fun h => Bool.noConfusion h

/-! ### 3. CR 107.1b / CR 119.4 / CR 119.8 / CR 608.2g Life Payment & Mana-Ability Timing -/

/-- Exact arithmetic for *Garza's Assassin*'s `"Pay half your life, rounded up"`:
even non-negative life `2 * k` yields `k`. -/
theorem halfLifeRoundUp_even (k : Nat) :
    (ArithOp.eval .divCeil (Int.ofNat (2 * k)) 2).toNat = k := by
  simp only [ArithOp.eval, show ((2 : Int) == 0) = false from rfl,
    show ((2 : Int) > 0) = true from by decide, Bool.false_eq_true, ↓reduceIte]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  simp only [Int.ofNat_eq_natCast]
  omega

/-- Exact arithmetic for *Garza's Assassin*'s `"Pay half your life, rounded up"`:
odd non-negative life `2 * k + 1` yields `k + 1`. -/
theorem halfLifeRoundUp_odd (k : Nat) :
    (ArithOp.eval .divCeil (Int.ofNat (2 * k + 1)) 2).toNat = k + 1 := by
  simp only [ArithOp.eval, show ((2 : Int) == 0) = false from rfl,
    show ((2 : Int) > 0) = true from by decide, Bool.false_eq_true, ↓reduceIte]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  simp only [Int.ofNat_eq_natCast]
  omega

/-- CR 107.1b: At zero or negative life (`life ≤ 0`), `"half your life, rounded up"` clamps to `0`. -/
theorem halfLifeRoundUp_nonpos (life : Int) (hle : life ≤ 0) :
    (ArithOp.eval .divCeil life 2).toNat = 0 := by
  simp only [ArithOp.eval, show ((2 : Int) == 0) = false from rfl,
    show ((2 : Int) > 0) = true from by decide, Bool.false_eq_true, ↓reduceIte]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  omega

/-- CR 119.4 / 119.8: Paying `0` life is always legal for any player still in the game, even when
their life total is `≤ 0` or `"Your life total can't change"` applies. -/
theorem canPayLife_zero_of_stillInGame (g : Game) (p : PlayerId)
    (h : g.stillInGame p = true) :
    g.canPayLife p 0 = true := by
  unfold Game.canPayLife
  simp [h]

/-- CR 119.8: Paying positive life (`n > 0`) is illegal whenever `playerCantLoseLife` holds
(including *Platinum Emperion*'s `"Your life total can't change"`). -/
theorem canPayLife_false_of_cantLoseLife (g : Game) (p : PlayerId) (n : Nat)
    (hn : n > 0) (hcant : g.playerCantLoseLife p = true) :
    g.canPayLife p n = false := by
  unfold Game.canPayLife
  have hne : (n == 0) = false := by
    cases n with
    | zero => omega
    | succ _ => rfl
  by_cases hs : g.stillInGame p = true
  · simp [hs, hne, hcant]
  · simp [hs]

/-- CR 119.8: Paying positive life (`n > 0`) is illegal whenever `playerLifeTotalCantChange` holds. -/
theorem canPayLife_false_of_lifeTotalCantChange (g : Game) (p : PlayerId) (n : Nat)
    (hn : n > 0) (hcant : g.playerLifeTotalCantChange p = true) :
    g.canPayLife p n = false := by
  apply canPayLife_false_of_cantLoseLife g p n hn
  unfold Game.playerCantLoseLife
  simp [hcant]

/-- CR 605.3a / CR 608.2g: While a Recover `chooseBool` prompt with a mana cost is pending for
player `p` (and the game is not over), `p` may activate mana abilities to pay the Recover cost. -/
theorem canActivateManaAbility_chooseBool_recover_mana (g : Game) (p : PlayerId)
    (prompt : String) (cost : CostSpec) (maxTimes : Nat) (defAns : BoolDefault)
    (kind : BoolChoiceKind) (srcId : Option ObjectId) (guard : BoolChoiceGuard)
    (hnotOver : g.over = false)
    (hpend : g.pending = .resolutionChoice p (.chooseBool prompt (some cost) maxTimes defAns kind srcId guard))
    (hmana : cost.hasMana = true) :
    g.canActivateManaAbility p = true := by
  unfold Game.canActivateManaAbility
  by_cases hp : g.hasPriority p = true
  · simp [hnotOver, hp]
  · simp [hnotOver, hp, hpend, hmana]

/-- CR 605.3a / CR 608.2g: While a non-mana Recover `chooseBool` prompt (e.g., *Garza's Assassin*'s
half-life payment) is pending and `p` does not have priority, `p` may NOT activate mana abilities. -/
theorem canActivateManaAbility_chooseBool_recover_nonMana (g : Game) (p : PlayerId)
    (prompt : String) (cost : CostSpec) (maxTimes : Nat) (defAns : BoolDefault)
    (kind : BoolChoiceKind) (srcId : Option ObjectId) (guard : BoolChoiceGuard)
    (hnotOver : g.over = false) (hnoPrio : g.hasPriority p = false)
    (hpend : g.pending = .resolutionChoice p (.chooseBool prompt (some cost) maxTimes defAns kind srcId guard))
    (hnoMana : cost.hasMana = false) :
    g.canActivateManaAbility p = false := by
  unfold Game.canActivateManaAbility
  simp [hnotOver, hnoPrio, hpend, hnoMana]

/-! ### 4. CR 702.59a Optional-Cost Continuation Dispatch (`returnToHand` vs. `exile`) -/

/-- CR 702.59a: When the player pays Recover's cost (`accepted? = some true`), `.afterOptionalCost`
queues `#[KeywordAbility.recoverReturnInstr]` (`"return this card from your graveyard to your hand"`). -/
theorem stepInterpCont_afterOptionalCost_recover_accepted (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (cost : CostSpec) (startIdx : Nat) :
    (Game.stepInterpCont g ctx queue pc stack
      (.afterOptionalCost .you cost KeywordAbility.recoverReturnInstr
        KeywordAbility.recoverExileInstr startIdx 0 (some true) 1)).2.queue =
      #[KeywordAbility.recoverReturnInstr] :=
  Game.stepInterpCont_afterOptionalCost_accepted_queue g ctx queue pc stack .you cost
    KeywordAbility.recoverReturnInstr KeywordAbility.recoverExileInstr startIdx

/-- CR 702.59a: When the player declines Recover's cost (`accepted? = some false`),
`.afterOptionalCost` queues `#[KeywordAbility.recoverExileInstr]` (`"Otherwise, exile this card."`). -/
theorem stepInterpCont_afterOptionalCost_recover_declined (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (cost : CostSpec) (startIdx : Nat) :
    Game.stepInterpCont g ctx queue pc stack
      (.afterOptionalCost .you cost KeywordAbility.recoverReturnInstr
        KeywordAbility.recoverExileInstr startIdx 0 (some false) 0) =
      (g, { ctx, queue := #[KeywordAbility.recoverExileInstr], pc := 0, stack }) :=
  Game.stepInterpCont_afterOptionalCost_declined g ctx queue pc stack .you cost
    KeywordAbility.recoverReturnInstr KeywordAbility.recoverExileInstr startIdx 0 (some false) 0
    rfl (by intro h; cases h)

/-- CR 702.59a: When `accepted? = none`, `.afterOptionalCost` defaults to declined and queues
`#[KeywordAbility.recoverExileInstr]` (`"Otherwise, exile this card."`). -/
theorem stepInterpCont_afterOptionalCost_recover_none (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (cost : CostSpec) (startIdx : Nat) :
    Game.stepInterpCont g ctx queue pc stack
      (.afterOptionalCost .you cost KeywordAbility.recoverReturnInstr
        KeywordAbility.recoverExileInstr startIdx 0 none 0) =
      (g, { ctx, queue := #[KeywordAbility.recoverExileInstr], pc := 0, stack }) :=
  Game.stepInterpCont_afterOptionalCost_declined g ctx queue pc stack .you cost
    KeywordAbility.recoverReturnInstr KeywordAbility.recoverExileInstr startIdx 0 none 0
    rfl (by intro h; cases h)

end Mtg.Engine
