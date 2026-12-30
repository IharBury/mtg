import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.Combat
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesIndestructible
import Mtg.Engine.Proofs.RulesDeathtouch
import Mtg.Engine.Proofs.RulesTriggerCombatShared
import Mtg.Engine.Proofs.RulesInfectLayer6

/-!
# CR 702.90 Infect Multi-Zone, LKI, Player-Poison, Creature-Counter, Layer-7 & SBA Proofs (`Mtg.Engine.Proofs.RulesInfect`)

Re-exports `Mtg.Engine.Proofs.RulesInfectLayer6` (CR 702.90a AST / `MechanicKeyword.infect` &
`SimpleKeyword.mechanic .infect` canonical name & parsing / `KeywordTag` matching / empty
`KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change invariance / `EventObject`
and `viewHasKeywordWith` LKI consistency, CR 702.90f redundancy & single-instance deduplication
across `add`/`merge`/`mergeAll` and full Layer 6, CR 122.1b absence of infect keyword counters,
and CR 113.6 / 613.1f / 702.90a,d–f Layer-6 / multi-zone / face-down / snapshot consistency) and
proves the complete runtime CR 702.90a–f & CR 120.3b,d semantics (`Game/Damage.lean`,
`Game/Combat.lean`, `Game/Expiry.lean`, `Game/Layers/Layer7.lean`,
`Game/State/PermanentReducers.lean`, `Game/State/PlayerReducers.lean`,
`Game/StateBasedActions.lean`):

- **CR 702.90a,d–f / CR 113.7a / CR 400.7 / CR 608.2h / CR 613.1f / CR 702.26b
  (Multi-zone & LKI `damageSourceHasInfect`)**:
  - Exact `Game.damageSourceHasInfect` characterizations across every zone and lifecycle state:
    - Live battlefield permanent (`liveSrc.isOnBattlefield = true`) → live Layer-6 `g.hasInfect liveSrc` (CR 702.90a / 613.1f).
    - Live spell on the stack (`liveSrc.zone = .stack`) → live Layer-6 `g.hasInfect liveSrc` (CR 702.90e / 613.1f).
    - Live card in any other zone (graveyard, hand, exile, library, command, ante, outside) → `g.hasInfect s || KeywordAbility.hasInfect srcEvent.keywords` (CR 702.90e / 613.1f).
    - Departed / zone-changed or phased-out source (`damageSourceFromSnapshot` / `damageSourceById?` / `snapshotDamageSource` / `src? = none`) → exact LKI `KeywordAbility.hasInfect eo.keywords` (CR 702.90d / 113.7a / 400.7 / 608.2h / 702.26b).
    - Redundancy of duplicate infect entries in LKI keywords (CR 702.90f).
- **CR 702.90a,c,e / CR 108.4a / CR 120.3c–e,h / CR 120.8 / CR 101.2 / CR 122.1c / CR 615.1 /
  CR 616.1 (Creature, planeswalker & battle damage dealing — `-1 / -1` counters)**:
  - Zero damage (`amt = 0`, CR 120.8) is an exact no-op in `applyMarkedDamage`.
  - Creature damage with infect (`infect = true`) records `GameEvent.damaged` (the damage-dealt
    event observed by downstream results such as lifelink CR 120.3f / 702.15, deathtouch CR 702.2b,
    and damage triggers) and calls `recordPutCounters o.id .minusOneMinusOne amt` attributed to the
    source's controller (or its owner when the source has no controller in a non-battlefield,
    non-stack zone per CR 108.4a / 702.90c,e) without ever emitting `GameEvent.damageMarked`
    (CR 702.90c / 120.3d), in contrast with non-infect/non-wither creature damage emitting
    `GameEvent.damageMarked` without `-1 / -1` counters (CR 120.3e).
  - Noncreature permanents (pure planeswalkers CR 120.3c and pure battles CR 120.3h) are strictly
    invariant under infect; creature planeswalkers and creature battles both receive `-1 / -1`
    counters and lose loyalty/defense counters (CR 120.3c–d,h).
  - `cantHaveCountersPutOn` (CR 101.2 / 120.3d, e.g. *Solemnity* / *Melira*) makes `recordPutCounters`
    a no-op while still recording `GameEvent.damaged` and still marking zero damage; CR 616.1
    counter-put replacements record exact modified `n'` `-1 / -1` counters with `byPlayer` = source's
    controller.
  - End-to-end `markDamageOn` connects `damageSourceHasInfect` directly into `applyMarkedDamage`
    (with `infect || wither` avoiding double-application per CR 120.3d), while prevented damage
    (CR 615.1 / 615.6) and shield-counter prevention (CR 122.1c) place zero `-1 / -1` counters.
  - Combat creature damage (`dealCombatStepToCreature`), noncombat permanent damage
    (`dealDamageToPermanent` / `dealDamageFrom` / `dealDamageToPermanentCore`), and fight damage
    (`dealFightDamage`, CR 701.14a) all route through `markDamageOn`.
- **CR 702.90b,d–e / CR 108.4a / CR 120.3b,f–g / CR 120.8 / CR 122.1f / CR 122.6 /
  CR 614.1a / CR 615.1 (Player damage — poison counters instead of life loss)**:
  - Combat player damage (`dealCombatStepToPlayerDealt`) with `damageSourceHasInfect = true` and
    `rep.amount > 0` records `GameEvent.damagedPlayer ... true` followed by `GameEvent.poisoned`
    (modified by `modifyPlayerCountersToPut`, attributed to the source's controller or owner per
    CR 108.4a) and ZERO `GameEvent.life` events—even when `playerLifeTotalCantChange`,
    `playerCantLoseLife` (CR 119.8), or `damageReducesLifeToAtLeastOne` holds (CR 702.90b /
    120.3b)—while composing additively with Toxic (`srcEvent.toxic > 0`, CR 120.3g / 702.164c),
    no-oping on `rep.amount ≤ 0` (CR 120.8), and placing zero poison counters when prevented in
    `dealCombatStepToPlayerPrevented` (CR 615.1).
  - Noncombat player damage (`dealDamageToPlayer`) with `damageSourceHasInfect = true` and
    `rep.amount > 0` records `GameEvent.damagedPlayer ... false` followed by `GameEvent.poisoned`
    (modified by `modifyPlayerCountersToPut`, attributed to the source's controller or owner per
    CR 108.4a / 702.90b,e) and ZERO `GameEvent.life` events—even under `playerLifeTotalCantChange`
    / `playerCantLoseLife` / `damageReducesLifeToAtLeastOne`—while still calling `Game.gainLife`
    when the source also has Lifelink (`suppressLifelink = false`, CR 120.3f / 702.15b), and
    placing zero poison counters when prevented (CR 615.1).
  - Deferred clamped life loss (`applyDeferredClampedDamageLossSince`) skips every damage packet
    whose source has Infect (CR 702.90b / 120.3b).
- **CR 702.90b–c / CR 104.3d / CR 120.3b,d–e / CR 120.6 / CR 122.1a,f / CR 514.2 / CR 613.4c–d /
  CR 702.2b / CR 702.12b / CR 704.5c,f,g,h,q / CR 704.6b / CR 810.8a,d / CR 810.10
  (State reducers, Layer 7c–7d P/T, cleanup persistence, team poison & SBAs)**:
  - Creature `-1 / -1` counter reducer (`applyPermanentCounterEvent`), additive multi-hit
    accumulation, contrast with normal `DamageEvent.marked`, Infect + Deathtouch
    `deathtouchDealtSinceLastSba` (CR 702.2b / 704.5h), Layer 7c–7d P/T evaluation
    (`snapshotPT_infect_layer7c_7d`), cleanup persistence (`DamageEvent.markedCleared` and effect
    expiry), CR 704.5f zero-toughness SBA bypassing Indestructible (`verb = some .put`), surviving
    zero-damage SBA exclusion (CR 704.5f–h), and CR 704.5q `+1/+1` / `-1 / -1` counter annihilation.
  - Player poison counter reducer (`applyChange` / `applyPermanentCounterEvent` on
    `GameEvent.poisoned`), additive multi-hit accumulation, strict life-total invariance across all
    players, `teamPoison` solo and Two-Headed Giant updates (CR 810.10), CR 104.3d / 704.5c
    solo/FFA 10-poison SBA loss & survival below `10`, and CR 704.6b / 810.8a,d / 810.10
    Two-Headed Giant 15-poison team SBA loss (both teammates) & survival below `15`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqPlayerIdInf : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

namespace Game

/-! ### 6. CR 702.90a,d–f / CR 113.7a / CR 400.7 / CR 608.2h / CR 613.1f / CR 702.26b — Multi-Zone & LKI `damageSourceHasInfect` -/

/-- CR 702.90a / 613.1f: When the damage source is live on the battlefield
(`liveSrc.isOnBattlefield = true`), `Game.damageSourceHasInfect` evaluates live Layer-6
`g.hasInfect liveSrc` (ignoring stale snapshot keywords). -/
theorem damageSourceHasInfect_live_battlefield (g : Game) (s liveSrc : GameObject)
    (srcEvent : EventObject)
    (hfind : g.findObject? s.id = some liveSrc)
    (hbf : liveSrc.isOnBattlefield = true) :
    g.damageSourceHasInfect (some s) srcEvent = g.hasInfect liveSrc := by
  unfold damageSourceHasInfect
  simp [Option.filter, hfind, hbf]

/-- CR 702.90e / 613.1f: When the damage source is live on the stack (`liveSrc.zone = .stack`),
`Game.damageSourceHasInfect` evaluates live Layer-6 `g.hasInfect liveSrc`. -/
theorem damageSourceHasInfect_live_stack (g : Game) (s liveSrc : GameObject)
    (srcEvent : EventObject)
    (hfind : g.findObject? s.id = some liveSrc)
    (hstk : liveSrc.zone = .stack) :
    g.damageSourceHasInfect (some s) srcEvent = g.hasInfect liveSrc := by
  unfold damageSourceHasInfect
  have hz : (Zone.stack == Zone.stack) = true := rfl
  simp [Option.filter, hfind, hstk, hz]

/-- CR 702.90e / 613.1f: When a damage source `s` resides in any zone outside the battlefield and
stack (graveyard, hand, exile, library, command, ante, outside), `Game.damageSourceHasInfect
(some s) srcEvent` evaluates `g.hasInfect s || KeywordAbility.hasInfect srcEvent.keywords`—so
infect functions no matter what zone an object with infect deals damage from. -/
theorem damageSourceHasInfect_live_other_zone (g : Game) (s liveObj : GameObject)
    (srcEvent : EventObject)
    (hfind : g.findObject? s.id = some liveObj)
    (hnotBf : liveObj.isOnBattlefield = false)
    (hnotStk : liveObj.zone ≠ .stack) :
    g.damageSourceHasInfect (some s) srcEvent =
      (g.hasInfect s || KeywordAbility.hasInfect srcEvent.keywords) := by
  unfold damageSourceHasInfect
  have hne : (liveObj.zone == .stack) = false := by
    cases hz : liveObj.zone with
    | stack => exact absurd hz hnotStk
    | _ => rfl
  simp only [Option.bind_some, hfind, Option.filter, hnotBf, hne,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, Option.any_some]
  rfl

/-- CR 702.90e / 613.1f: Any object `s` in a non-battlefield, non-stack zone (graveyard, hand,
exile, library, command, etc.) with `g.hasInfect s = true` satisfies
`g.damageSourceHasInfect (some s) srcEvent = true`. -/
theorem damageSourceHasInfect_true_of_other_zone_hasInfect (g : Game) (s liveObj : GameObject)
    (srcEvent : EventObject)
    (hfind : g.findObject? s.id = some liveObj)
    (hnotBf : liveObj.isOnBattlefield = false)
    (hnotStk : liveObj.zone ≠ .stack)
    (hinf : g.hasInfect s = true) :
    g.damageSourceHasInfect (some s) srcEvent = true := by
  rw [damageSourceHasInfect_live_other_zone g s liveObj srcEvent hfind hnotBf hnotStk, hinf]
  rfl

/-- CR 702.90d / 113.7a: When no live `GameObject` is supplied (`src? = none`),
`Game.damageSourceHasInfect` uses the frozen LKI snapshot keywords
`KeywordAbility.hasInfect srcEvent.keywords`. -/
theorem damageSourceHasInfect_none_src (g : Game) (srcEvent : EventObject) :
    g.damageSourceHasInfect none srcEvent = KeywordAbility.hasInfect srcEvent.keywords := by
  unfold damageSourceHasInfect
  simp [KeywordAbility.hasInfect]

/-- CR 702.90d / 113.7a / 608.2h: When the damage source recorded in `eo` is no longer live
(having changed zones per CR 400.7 or phased out per CR 702.26b), `Game.damageSourceFromSnapshot`
reconstructs an LKI `GameObject` whose `hasInfect` equals `KeywordAbility.hasInfect eo.keywords`. -/
theorem hasInfect_damageSourceFromSnapshot_departed (g : Game) (eo : EventObject)
    (hdep : eo.id.bind g.findLiveSourceObject? = none) :
    g.hasInfect (g.damageSourceFromSnapshot eo) = KeywordAbility.hasInfect eo.keywords := by
  unfold damageSourceFromSnapshot
  rw [hdep]
  exact hasInfect_damageSourceObjectFromLki g eo _

/-- CR 702.90d / 113.7a / 608.2h: When `sid` is no longer live (`findLiveSourceObject? sid = none`)
and `g.lastKnownBefore? sid = some eo`, `Game.damageSourceById? g sid` yields an LKI `GameObject`
whose `hasInfect` equals `KeywordAbility.hasInfect eo.keywords`. -/
theorem hasInfect_damageSourceById?_departed (g : Game) (sid : ObjectId) (eo : EventObject)
    (hdep : g.findLiveSourceObject? sid = none)
    (hlki : g.lastKnownBefore? sid = some eo) :
    ∃ s, g.damageSourceById? sid = some s ∧
      g.hasInfect s = KeywordAbility.hasInfect eo.keywords := by
  unfold damageSourceById?
  rw [hdep, hlki]
  exact ⟨_, rfl, hasInfect_damageSourceObjectFromLki g eo _⟩

/-- CR 702.90d / 113.7a / 608.2h: When `src` is no longer live at `src.id` and
`g.lastKnownBefore? src.id = some eo`, `Game.snapshotDamageSource g src` returns `eo`, preserving
its frozen pre-departure infect status. -/
theorem snapshotDamageSource_departed_hasInfect (g : Game) (src : GameObject) (eo : EventObject)
    (hdep : g.findLiveSourceObject? src.id = none)
    (hlki : g.lastKnownBefore? src.id = some eo) :
    KeywordAbility.hasInfect (g.snapshotDamageSource src).keywords =
      KeywordAbility.hasInfect eo.keywords := by
  unfold snapshotDamageSource
  rw [hdep, hlki]
  rfl

private theorem lkiEventObjectAsGameObject_id_inf (eo : EventObject) (prepared : Option Bool) :
    (lkiEventObjectAsGameObject eo prepared).id = eo.id.getD noSourceSentinelId := rfl

/-- CR 702.90d / 113.7a / 400.7 / 608.2h / 702.26b: When a damage source has left its zone
(`g.findObject? sid = none`) or phased out (`liveObj.isOnBattlefield = false ∧ liveObj.zone ≠ .stack`)
and is resolved via `Game.damageSourceFromSnapshot g eo`, `Game.damageSourceHasInfect` evaluates to
the exact LKI value `KeywordAbility.hasInfect eo.keywords` (both when it had infect and when it had
lost infect prior to departure). -/
theorem damageSourceHasInfect_departed_lki (g : Game) (eo : EventObject)
    (hdep : eo.id.bind g.findLiveSourceObject? = none)
    (hnoLive : (g.findObject? (eo.id.getD noSourceSentinelId)).filter (fun o => o.isOnBattlefield || o.zone == .stack) = none) :
    g.damageSourceHasInfect (some (g.damageSourceFromSnapshot eo)) eo =
      KeywordAbility.hasInfect eo.keywords := by
  have hid : (g.damageSourceFromSnapshot eo).id = eo.id.getD noSourceSentinelId := by
    unfold damageSourceFromSnapshot
    rw [hdep]
    exact lkiEventObjectAsGameObject_id_inf eo _
  unfold damageSourceHasInfect
  simp only [Option.bind_some, hid, hnoLive, Option.any_some]
  rw [hasInfect_damageSourceFromSnapshot_departed g eo hdep]
  change (KeywordAbility.hasInfect eo.keywords || KeywordAbility.hasInfect eo.keywords) =
    KeywordAbility.hasInfect eo.keywords
  exact Bool.or_self _

/-- CR 702.90f: Multiple instances of infect on an LKI damage source are redundant in
`Game.damageSourceHasInfect`—adding a duplicate `Keyword.infect` leaves the result identical. -/
theorem damageSourceHasInfect_redundant_lki (g : Game) (srcEvent : EventObject)
    (hhas : KeywordAbility.hasInfect srcEvent.keywords = true) :
    g.damageSourceHasInfect none
        { srcEvent with keywords := KeywordAbility.add srcEvent.keywords Keyword.infect } =
      g.damageSourceHasInfect none srcEvent := by
  rw [KeywordAbility.add_infect_of_hasInfect hhas]

/-! ### 7. CR 702.90a,c,e / CR 108.4a / CR 120.3c–e,h / CR 120.8 / CR 101.2 / CR 122.1c / CR 615.1 / CR 616.1 — Creature, Planeswalker & Battle Damage -/

private theorem applyChange_damage_dealt_inf (g : Game) (pkts : Array DamagePacket)
    (evIdx? : Option Nat) :
    g.applyChange (.rules (.damage (.dealt pkts))) evIdx? = g := by
  unfold applyChange
  rfl

private theorem applySingleRulesEventInBatch_damaged_objects_inf (g : Game) (batchId : BatchId)
    (turn : Nat) (srcEo oSnap : EventObject) (amt : Nat) (combat : Bool) (dmgCause : EventCause) :
    let res := g.applySingleRulesEventInBatch batchId
      (GameEvent.damaged turn srcEo oSnap amt combat (cause := dmgCause))
    res.1.objects = g.objects ∧
    res.1.players = g.players ∧
    res.1.activeEffects = g.activeEffects ∧
    res.1.sbaPaused = g.sbaPaused ∧
    res.1.stateIndex.objCount = g.stateIndex.objCount ∧
    res.1.stateIndex.objSlots = g.stateIndex.objSlots ∧
    res.1.stateIndex.objOverflow = g.stateIndex.objOverflow ∧
    res.1.findObject? = g.findObject? ∧
    res.1.events = g.events.push res.2 ∧
    res.2.change = .rules (.damage (.dealt #[{
      source := srcEo
      recipient := .permanent oSnap
      amount := amt
      combat := combat
    }])) := by
  unfold applySingleRulesEventInBatch GameEvent.damaged
  dsimp only [GameEvent.change]
  rw [applyChange_damage_dealt_inf]
  have hpush : ∀ (e' : GameEvent),
      (g.pushEvent e').objects = g.objects ∧
      (g.pushEvent e').players = g.players ∧
      (g.pushEvent e').activeEffects = g.activeEffects ∧
      (g.pushEvent e').sbaPaused = g.sbaPaused ∧
      (g.pushEvent e').stateIndex.objCount = g.stateIndex.objCount ∧
      (g.pushEvent e').stateIndex.objSlots = g.stateIndex.objSlots ∧
      (g.pushEvent e').stateIndex.objOverflow = g.stateIndex.objOverflow ∧
      (g.pushEvent e').events = g.events.push e' := by
    intro e'
    unfold pushEvent
    dsimp only
    split
    · have h := StateIndex.recordEvent_objFields g.stateIndex e' g.events.size
      exact ⟨rfl, rfl, rfl, rfl, h.1, h.2.1, h.2.2, rfl⟩
    · have h := StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push e')
      exact ⟨rfl, rfl, rfl, rfl, h.1, h.2.1, h.2.2, rfl⟩
  let e' : GameEvent :=
    GameEvent.rules turn
      (.damage (.dealt #[{ source := srcEo, recipient := .permanent oSnap, amount := amt, combat := combat }]))
      (g.resolveCauseInBatch (g.currentBatch.map Prod.snd).join dmgCause).1
      (some batchId)
  rcases hpush e' with ⟨h1, h2, h3, h4, h5, h6, h7, h9⟩
  cases hbump : (g.resolveCauseInBatch (g.currentBatch.map Prod.snd).join dmgCause).2.1 with
  | none =>
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, rfl⟩
    funext id
    unfold findObject? findObjectIdx? StateIndex.findObjIdx?
    dsimp only
    rw [h1, h5, h6, h7]
  | some actualId =>
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, rfl⟩
    funext id
    unfold findObject? findObjectIdx? StateIndex.findObjIdx?
    dsimp only
    rw [h1, h5, h6, h7]

/-- CR 120.8 / 702.90c: Dealing `0` damage in `Game.applyMarkedDamage` is an exact no-op
regardless of `infect`, combat flag, or log message—neither damage events, marked damage, nor
`-1 / -1` counters are recorded. -/
theorem applyMarkedDamage_infect_zero (g : Game) (o : GameObject) (srcEvent : EventObject)
    (combat : Bool) (dmgCause : EventCause) (msg : String) (infect : Bool) :
    g.applyMarkedDamage o srcEvent 0 combat dmgCause msg infect = g := by
  unfold applyMarkedDamage
  simp

private theorem array_any_eq_false_of_forall_inf {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = false) : xs.any p = false := by
  rw [← Array.any_toList]
  exact Bool.eq_false_iff.mpr fun h1 => by
    rcases List.any_eq_true.mp h1 with ⟨x, hx, hpx⟩
    rw [h x (Array.mem_toList_iff.mp hx)] at hpx
    cases hpx

private theorem findObject?_getD_idem_inf (g : Game) (o : GameObject) :
    (g.findObject? ((g.findObject? o.id).getD o).id).getD ((g.findObject? o.id).getD o) =
      (g.findObject? o.id).getD o := by
  cases h : g.findObject? o.id with
  | none => simp [h]
  | some cur =>
    have hid : cur.id = o.id := g.findObject?_get_id o.id cur h
    simp [hid, h]

private theorem anyReplacement_eq_false_of_no_heal_inf (ab : StaticAbility)
    (p : Option Condition → StaticReplacementSpec → Bool)
    (hp : ∀ cond? sp, sp ≠ .healOtherDamageWhenDealt .self → p cond? sp = false)
    (hnoHeal : ∀ cond? spec, ab = .replacement cond? spec →
      StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten) :
    ab.anyReplacement p = false := by
  unfold StaticAbility.anyReplacement
  cases ab with
  | replacement cond? spec =>
    apply array_any_eq_false_of_forall_inf
    intro sp hsp
    by_cases heq : sp = .healOtherDamageWhenDealt .self
    · subst heq; exact absurd hsp (hnoHeal cond? spec rfl)
    · exact hp cond? sp heq
  | _ => rfl

/-- CR 702.90c / 120.3c / 120.3h: When the damaged permanent `o` is NOT a creature (for example, a
noncreature planeswalker or a battle), `Game.applyMarkedDamage` behaves identically with
`infect = true` and `infect = false`—infect never places `-1 / -1` counters on noncreature
permanents while still removing planeswalker loyalty counters (CR 120.3c) and battle defense
counters (CR 120.3h). -/
private def damageExcessInf (g : Game) (o : GameObject) (srcEvent : EventObject)
    (amt : Nat) (deathtouch : Bool := false) : Nat :=
  g.computeDamageExcess o srcEvent amt deathtouch

private theorem damageExcessInf_eq (g : Game) (o : GameObject) (srcEvent : EventObject) (amt : Nat) :
    g.computeDamageExcess o srcEvent amt false = damageExcessInf g o srcEvent amt := rfl

theorem applyMarkedDamage_nonCreature_independent_of_infect (g : Game) (o : GameObject)
    (srcEvent : EventObject) (amt : Nat) (combat : Bool) (dmgCause : EventCause) (msg : String)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec → StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hnonCr :
      (g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))).isCreature o = false) :
    g.applyMarkedDamage o srcEvent amt combat dmgCause msg true =
      g.applyMarkedDamage o srcEvent amt combat dmgCause msg false := by
  unfold applyMarkedDamage
  by_cases hpos : amt > 0
  · simp only [hpos, ↓reduceIte]
    rw [array_any_eq_false_of_forall_inf (g.staticAbilities o) _ (fun ab hab =>
      anyReplacement_eq_false_of_no_heal_inf ab _
        (fun cond? sp hne => by cases sp with | healOtherDamageWhenDealt sc => (cases sc with | self => exact absurd rfl hne | _ => rfl) | _ => rfl)
        (hnoHeal ab hab))]
    simp only [Bool.false_eq_true, ↓reduceIte, hfind, Option.getD_some]
    rw [damageExcessInf_eq, hnonCr]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · simp [hpos]

/-- CR 702.90c / 120.3d / 108.4a: For a creature permanent `o` with `amt > 0`, no
`healOtherDamageWhenDealt` static replacement, and not a planeswalker or battle after counter
placement, `Game.applyMarkedDamage ... (infect := true)` records `GameEvent.damaged` and invokes
`recordPutCounters o.id .minusOneMinusOne amt` (with `byPlayer` set to the source's controller, or
its owner when controllerless per CR 108.4a) WITHOUT recording `GameEvent.damageMarked`. -/
theorem applyMarkedDamage_infect_creature_eq (g : Game) (o : GameObject) (srcEvent : EventObject)
    (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (hpos : amt > 0)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec → StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hcr :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      g1.isCreature o = true)
    (hnotPwB :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      (∀ cur, g2.findObject? o.id = some cur →
        (cur.isOnBattlefield && g2.isPlaneswalker cur) = false ∧
        (cur.isOnBattlefield && g2.isBattle cur) = false)) :
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    g.applyMarkedDamage o srcEvent amt combat dmgCause "" true =
      (g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))).recordPutCounters
        o.id .minusOneMinusOne amt (byPlayer := putter) (cause := some dmgCause) := by
  unfold applyMarkedDamage
  have hmsg : ("" : String).isEmpty = true := rfl
  simp only [hmsg, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hpos]
  rw [array_any_eq_false_of_forall_inf (g.staticAbilities o) _ (fun ab hab =>
    anyReplacement_eq_false_of_no_heal_inf ab _
      (fun cond? sp hne => by cases sp with | healOtherDamageWhenDealt sc => (cases sc with | self => exact absurd rfl hne | _ => rfl) | _ => rfl)
      (hnoHeal ab hab))]
  simp only [Bool.false_eq_true, ↓reduceIte, hfind, Option.getD_some]
  rw [damageExcessInf_eq]
  simp only [hcr, ↓reduceIte]
  cases hf2 : ((g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
      (excess := damageExcessInf g o srcEvent amt))).recordPutCounters
      o.id .minusOneMinusOne amt
      (byPlayer := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner))
      (cause := some dmgCause)).findObject? o.id with
  | none => rfl
  | some cur =>
    rcases hnotPwB cur hf2 with ⟨hnpw, hnb⟩
    simp only [hnpw, Bool.false_eq_true, ↓reduceIte]
    simp only [hf2, hnb, Bool.false_eq_true, ↓reduceIte]

/-- CR 108.4a / 120.3d / 702.90c,e: When a controllerless source in a non-battlefield, non-stack
zone (e.g. graveyard, exile, hand, or library: `srcEvent.controller = none`, `srcEvent.id = some sid`)
deals infect damage to creature `o`, `Game.applyMarkedDamage` attributes the `-1 / -1` counter
placement to `some srcEvent.owner`. -/
theorem applyMarkedDamage_infect_creature_otherZone_owner_eq (g : Game) (o : GameObject)
    (srcEvent : EventObject) (sid : ObjectId) (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (hnoCtrl : srcEvent.controller = none)
    (hsid : srcEvent.id = some sid)
    (hpos : amt > 0)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec → StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hcr :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      g1.isCreature o = true)
    (hnotPwB :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := some srcEvent.owner) (cause := some dmgCause)
      (∀ cur, g2.findObject? o.id = some cur →
        (cur.isOnBattlefield && g2.isPlaneswalker cur) = false ∧
        (cur.isOnBattlefield && g2.isBattle cur) = false)) :
    g.applyMarkedDamage o srcEvent amt combat dmgCause "" true =
      (g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))).recordPutCounters
        o.id .minusOneMinusOne amt (byPlayer := some srcEvent.owner) (cause := some dmgCause) := by
  have hput : srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner) =
      some srcEvent.owner := by
    simp [hnoCtrl, hsid]
  have h := applyMarkedDamage_infect_creature_eq g o srcEvent amt combat dmgCause hpos hnoHeal
    hfind hcr (by dsimp only; rw [hput]; exact hnotPwB)
  dsimp only at h
  rw [hput] at h
  exact h

/-- CR 120.3e (contrast with CR 702.90c / 120.3d): Under the same hypotheses with `infect = false`
(neither infect nor wither), `Game.applyMarkedDamage` records `GameEvent.damaged` followed by
`GameEvent.damageMarked` instead of putting `-1 / -1` counters. -/
theorem applyMarkedDamage_nonInfect_creature_eq (g : Game) (o : GameObject) (srcEvent : EventObject)
    (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (hpos : amt > 0)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec → StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hcr :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      g1.isCreature o = true)
    (hnotPwB :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      let g2 := g1.record (GameEvent.damageMarked g1.turnNumber o.id amt (cause := dmgCause))
      (∀ cur, g2.findObject? o.id = some cur →
        (cur.isOnBattlefield && g2.isPlaneswalker cur) = false ∧
        (cur.isOnBattlefield && g2.isBattle cur) = false)) :
    g.applyMarkedDamage o srcEvent amt combat dmgCause "" false =
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      g1.record (GameEvent.damageMarked g1.turnNumber o.id amt (cause := dmgCause)) := by
  unfold applyMarkedDamage
  have hmsg : ("" : String).isEmpty = true := rfl
  simp only [hmsg, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hpos]
  rw [array_any_eq_false_of_forall_inf (g.staticAbilities o) _ (fun ab hab =>
    anyReplacement_eq_false_of_no_heal_inf ab _
      (fun cond? sp hne => by cases sp with | healOtherDamageWhenDealt sc => (cases sc with | self => exact absurd rfl hne | _ => rfl) | _ => rfl)
      (hnoHeal ab hab))]
  simp only [Bool.false_eq_true, ↓reduceIte, hfind, Option.getD_some]
  rw [damageExcessInf_eq]
  simp only [hcr, ↓reduceIte]
  cases hf2 : ((g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
      (excess := damageExcessInf g o srcEvent amt))).record
      (GameEvent.damageMarked (g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))).turnNumber
        o.id amt (cause := dmgCause))).findObject? o.id with
  | none => rfl
  | some cur =>
    rcases hnotPwB cur hf2 with ⟨hnpw, hnb⟩
    simp only [hnpw, Bool.false_eq_true, ↓reduceIte]
    simp only [hf2, hnb, Bool.false_eq_true, ↓reduceIte]

/-- CR 120.3c–d / 702.90c: When a permanent `o` is BOTH a creature AND a planeswalker (e.g. an
animated planeswalker), infect damage BOTH calls `recordPutCounters ... .minusOneMinusOne amt`
(no marked damage) AND removes `min amt loyalty` loyalty counters when `min amt loyalty > 0`. -/
theorem applyMarkedDamage_infect_creature_planeswalker_removes_loyalty (g : Game) (o : GameObject)
    (srcEvent : EventObject) (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (hpos : amt > 0)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec → StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hcr :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      g1.isCreature o = true)
    (cur : GameObject)
    (hf2 :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.findObject? o.id = some cur)
    (hcurBf : cur.isOnBattlefield = true)
    (hcurPw :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.isPlaneswalker cur = true)
    (hloyPos : min amt (cur.status.counterCount .loyalty) > 0)
    (hnoKeepOne :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.keepOneLoyaltyOnFatalDamage cur = false)
    (hnotBattle :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      let g3 := g2.recordRemoveCounters cur.id .loyalty (min amt (cur.status.counterCount .loyalty))
        (noActor := true) (cause := some dmgCause)
      ∀ curB, g3.findObject? o.id = some curB → (curB.isOnBattlefield && g3.isBattle curB) = false) :
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    g.applyMarkedDamage o srcEvent amt combat dmgCause "" true =
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.recordRemoveCounters cur.id .loyalty (min amt (cur.status.counterCount .loyalty))
        (noActor := true) (cause := some dmgCause) := by
  unfold applyMarkedDamage
  have hmsg : ("" : String).isEmpty = true := rfl
  simp only [hmsg, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hpos]
  rw [array_any_eq_false_of_forall_inf (g.staticAbilities o) _ (fun ab hab =>
    anyReplacement_eq_false_of_no_heal_inf ab _
      (fun cond? sp hne => by cases sp with | healOtherDamageWhenDealt sc => (cases sc with | self => exact absurd rfl hne | _ => rfl) | _ => rfl)
      (hnoHeal ab hab))]
  simp only [Bool.false_eq_true, ↓reduceIte, hfind, Option.getD_some]
  rw [damageExcessInf_eq]
  simp only [hcr, ↓reduceIte, hf2, hcurBf, hcurPw, hnoKeepOne, Bool.and_false, Bool.false_eq_true, Bool.and_self, hloyPos]
  cases hf3 : (((g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
      (excess := damageExcessInf g o srcEvent amt))).recordPutCounters
      o.id .minusOneMinusOne amt
      (byPlayer := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner))
      (cause := some dmgCause)).recordRemoveCounters cur.id .loyalty
      (min amt (cur.status.counterCount .loyalty)) (noActor := true) (cause := some dmgCause)).findObject? o.id with
  | none => rfl
  | some curB =>
    have hnb := hnotBattle curB hf3
    simp only [hnb, Bool.false_eq_true, ↓reduceIte]

/-- CR 120.3d / 120.3h / 702.90c: When a permanent `o` is BOTH a creature AND a battle (and not a
planeswalker), infect damage BOTH calls `recordPutCounters ... .minusOneMinusOne amt` (no marked
damage) AND removes `min amt defense` defense counters when `min amt defense > 0`. -/
theorem applyMarkedDamage_infect_creature_battle_removes_defense (g : Game) (o : GameObject)
    (srcEvent : EventObject) (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (hpos : amt > 0)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec → StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hcr :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      g1.isCreature o = true)
    (cur : GameObject)
    (hf2 :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.findObject? o.id = some cur)
    (hcurBf : cur.isOnBattlefield = true)
    (hnotPw :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.isPlaneswalker cur = false)
    (hcurBattle :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.isBattle cur = true)
    (hdefPos : min amt (cur.status.counterCount .defense) > 0) :
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    g.applyMarkedDamage o srcEvent amt combat dmgCause "" true =
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessInf g o srcEvent amt))
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.recordRemoveCounters cur.id .defense (min amt (cur.status.counterCount .defense))
        (noActor := true) (cause := some dmgCause) := by
  unfold applyMarkedDamage
  have hmsg : ("" : String).isEmpty = true := rfl
  simp only [hmsg, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hpos]
  rw [array_any_eq_false_of_forall_inf (g.staticAbilities o) _ (fun ab hab =>
    anyReplacement_eq_false_of_no_heal_inf ab _
      (fun cond? sp hne => by cases sp with | healOtherDamageWhenDealt sc => (cases sc with | self => exact absurd rfl hne | _ => rfl) | _ => rfl)
      (hnoHeal ab hab))]
  simp only [Bool.false_eq_true, ↓reduceIte, hfind, Option.getD_some]
  rw [damageExcessInf_eq]
  simp only [hcr, ↓reduceIte, hf2, hcurBf, hnotPw, Bool.and_false, Bool.false_eq_true]
  simp only [hcurBattle, Bool.and_self, hdefPos, ↓reduceIte]

/-- CR 101.2 / 120.3d / 702.90c: When a creature cannot have `-1 / -1` counters put on it
(`g.cantHaveCountersPutOn o .minusOneMinusOne = true`, e.g. *Solemnity* / *Melira*),
`replaceCountersPutChoice` produces count `0` with no interactive choice. -/
theorem replaceCountersPutChoice_cantHaveMinusOne_infect (g : Game) (o : GameObject) (n : Nat)
    (putter : Option PlayerId) (entersWith : Bool) (entering : Option GameObject)
    (applied : Array ReplacementId) (cause : Option EventCause) (order : Array ReplacementId)
    (preBf : Option (Array GameObject)) (originStackId? : Option ObjectId)
    (hcant : g.cantHaveCountersPutOn o .minusOneMinusOne = true) :
    g.replaceCountersPutChoice o .minusOneMinusOne n putter entersWith entering applied cause
        order preBf originStackId? =
      (0, applied, cause, none, order) := by
  unfold replaceCountersPutChoice
  simp [hcant]

/-- CR 101.2 / 120.3d / 702.90c: When `g.sbaPaused = false`, `g.findObject? o.id = some o`, and
`g.cantHaveCountersPutOn o .minusOneMinusOne = true`, `recordPutCounters o.id .minusOneMinusOne n`
is an exact no-op (zero `-1 / -1` counters placed, and `applyMarkedDamage` still records
`GameEvent.damaged` without marking any damage on the creature). -/
theorem recordPutCounters_minusOneMinusOne_cantHave_noop_infect (g : Game) (o : GameObject) (n : Nat)
    (byPlayer : Option PlayerId) (cause : Option EventCause)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? o.id = some o)
    (hcant : g.cantHaveCountersPutOn o .minusOneMinusOne = true) :
    g.recordPutCounters o.id .minusOneMinusOne n byPlayer cause = g := by
  unfold recordPutCounters putCountersCore
  by_cases hn0 : n = 0
  · simp [hn0]
  · have hne : (n == 0) = false := beq_false_of_ne hn0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hnotPaused, hfind, Bool.false_and]
    rw [replaceCountersPutChoice_cantHaveMinusOne_infect g o n _ false none #[] cause g.replacementOrder none none hcant]
    simp [consumeReplacementOrder]

private theorem counterKind_beq_minusOne_false_inf (k : CounterKind)
    (h : k ≠ .minusOneMinusOne) : (k == .minusOneMinusOne) = false := by
  cases k <;> first | exact absurd rfl h | rfl

/-- CR 702.90c / 120.3d / 616.1: When `n > 0`, `g.sbaPaused = false`, `g.findObject? o.id = some o`,
`replaceCountersPutChoice` yields modified count `n' > 0` with no interactive choice and no
remaining order-consuming replacements (`applied = #[]`), and no `.whileSourceHasCounter`
control/copy effect watches `(o.id, .minusOneMinusOne)`, `recordPutCounters` records exact
`GameEvent.counters g.turnNumber (some srcCtrl) (g.snapshot o) .minusOneMinusOne n' (cause := finalCause)`
attributed to `some srcCtrl` (CR 702.90c: "causes that source's controller to put that many -1 / -1
counters on that creature"). -/
theorem recordPutCounters_minusOneMinusOne_direct_infect (g : Game) (o : GameObject) (n n' : Nat)
    (srcCtrl : PlayerId) (cause cause' : Option EventCause) (remOrder : Array ReplacementId)
    (hn : n > 0) (hn' : n' > 0)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? o.id = some o)
    (hrep : g.replaceCountersPutChoice o .minusOneMinusOne n
        (putter := some srcCtrl) (entersWith := false) (cause := cause) =
      (n', #[], cause', none, remOrder))
    (hnoWhile : ∀ p ∈ g.activeEffects,
      (∀ sc pl s, p.2 ≠ .layered sc (.control pl) (.whileSourceHasCounter s .minusOneMinusOne)) ∧
      (∀ sc vals s, p.2 ≠ .layered sc (.copy vals) (.whileSourceHasCounter s .minusOneMinusOne))) :
    g.recordPutCounters o.id .minusOneMinusOne n (byPlayer := some srcCtrl) (cause := cause) =
      g.record (GameEvent.counters g.turnNumber (some srcCtrl) (g.snapshot o) .minusOneMinusOne n'
        (cause := g.resolveOptionalCause cause' (fallbackCtrl := some srcCtrl))) := by
  unfold recordPutCounters putCountersCore
  have hne : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  have hne' : (n' == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn')
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hnotPaused, hfind, Bool.false_and,
    Option.orElse_some]
  rw [hrep]
  simp only [consumeReplacementOrder, Array.isEmpty_empty, Bool.or_true, ↓reduceIte, hne',
    Bool.false_eq_true]
  unfold recordCounterPutAndReconcile
  dsimp only
  rw [array_any_eq_false_of_forall_inf g.activeEffects _ (fun p hp => by
    rcases hnoWhile p hp with ⟨hnc, hncp⟩
    cases he : p.2 with
    | layered sc eff dur =>
      cases eff with
      | control pl =>
        cases dur with
        | whileSourceHasCounter s k =>
          by_cases hk : k = .minusOneMinusOne
          · subst hk; exact absurd he (hnc sc pl s)
          · have hk' := counterKind_beq_minusOne_false_inf k hk
            simp [hk']
        | _ => rfl
      | copy vals =>
        cases dur with
        | whileSourceHasCounter s k =>
          by_cases hk : k = .minusOneMinusOne
          · subst hk; exact absurd he (hncp sc vals s)
          · have hk' := counterKind_beq_minusOne_false_inf k hk
            simp [hk']
        | _ => rfl
      | _ => rfl
    | _ => rfl)]
  have hnotTime : (CounterKind.minusOneMinusOne == CounterKind.time) = false := rfl
  simp [hnotTime]

/-- CR 702.90c / 120.3d: Inside `Game.markDamageOn` (for both combat `combat = true` and noncombat
`combat = false` damage), when `o.isOnBattlefield = true`, `replaced = some rep` has no choice,
no prevention, no shield removal, no redirection, no counter riders, and `damageSourceHasInfect = true`
(whether or not the source also has Wither—combining infect and wither via `||` without doubling,
CR 120.3d), `markDamageOn` calls `applyMarkedDamage` with `infect := true` inside `g.withBatch`. -/
theorem markDamageOn_infect_calls_applyMarkedDamage (g : Game) (o : GameObject) (n : Int)
    (msg : String) (deathtouch combat unpreventable : Bool)
    (srcSnap : EventObject) (srcObj? : Option GameObject) (rep : DamageReplacementResult)
    (cause : Option EventCause)
    (hbf : o.isOnBattlefield = true)
    (hchoice : rep.choice? = none)
    (hnoPrev : rep.prevented = false)
    (hnoPrevAmt : rep.preventedAmount = 0)
    (hnoShield : rep.shieldRemoved = false)
    (hnoRedir : rep.redirectedTo? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hnoSplitRedir : rep.splitRedirectSpecs = #[])
    (hnoPut : rep.putCounters = #[])
    (hnoPutSrc : rep.putCountersOnSource = #[])
    (hnoRem : rep.removeCounters = #[])
    (hnoRemCnt : rep.removeCounterCounts = #[])
    (hinfect :
      let resolvedSnap := g.refreshOrKeepDamageSnapshot srcSnap
      let resolvedSrc? := srcObj?.orElse (fun _ => g.damageSourceObjFromSnapshot? (some resolvedSnap))
        |>.orElse (fun _ => g.resolvingMovedDamageSource?)
      let srcEvent : EventObject :=
        { resolvedSnap with
          keywords := if deathtouch then KeywordAbility.add resolvedSnap.keywords Keyword.deathtouch
                      else resolvedSnap.keywords }
      g.damageSourceHasInfect resolvedSrc? srcEvent = true) :
    g.markDamageOn o n msg deathtouch combat unpreventable (source := some srcSnap)
        (sourceObj := srcObj?) (replaced := some rep) (consumeOrder := false) (cause := cause)
        (skipReplace := false) =
      let resolvedSnap := g.refreshOrKeepDamageSnapshot srcSnap
      let resolvedSrc? := srcObj?.orElse (fun _ => g.damageSourceObjFromSnapshot? (some resolvedSnap))
        |>.orElse (fun _ => g.resolvingMovedDamageSource?)
      let srcEvent : EventObject :=
        { resolvedSnap with
          keywords := if deathtouch then KeywordAbility.add resolvedSnap.keywords Keyword.deathtouch
                      else resolvedSnap.keywords }
      let defaultCause :=
        rep.cause.orElse (fun _ =>
          if n <= 0 then none
          else g.currentResolvingContext?.map fun (src, ctrl) => .oneShotEffect none src ctrl)
      g.withBatch defaultCause fun g =>
        let dmgCause :=
          g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
            (fallbackCtrl := resolvedSrc?.bind g.controllerOf)
        let oCur := (g.findObject? o.id).getD o
        let amt := if rep.amount > 0 then rep.amount.toNat else 0
        g.applyMarkedDamage oCur srcEvent amt combat dmgCause msg (infect := true) (deathtouch := deathtouch) := by
  unfold markDamageOn
  simp only [Option.map_some, Option.orElse_some, Option.isNone_some, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hbf, Bool.not_true, Option.getD_some, hchoice,
    hnoRedir, hnoRedirP, hnoSplitRedir, Option.bind_none, Option.filter, hnoPrev, hnoShield, hnoPut, hnoPutSrc, hnoRem,
    hnoRemCnt, hnoPrevAmt, Array.isEmpty_empty, Array.foldl_empty, Nat.lt_irrefl, decide_false]
  dsimp only at hinfect ⊢
  rw [hinfect, Bool.true_or]
  congr 1
  funext g1
  rw [findObject?_getD_idem_inf]

/-- CR 615.1 / 615.6 / 702.90c: When preventable damage (`n > 0`, `!unpreventable`) is fully
prevented (`rep.prevented = true`, `rep.shieldRemoved = false`, no counter/deal-back riders),
`Game.markDamageOn` takes the prevention branch and NEVER calls `applyMarkedDamage`—zero `-1 / -1`
counters are placed even when `damageSourceHasInfect = true`. -/
theorem markDamageOn_prevented_no_infect_counters (g : Game) (o : GameObject) (n : Int)
    (msg : String) (deathtouch combat : Bool)
    (srcSnap : EventObject) (srcObj? : Option GameObject) (rep : DamageReplacementResult)
    (cause : Option EventCause)
    (hbf : o.isOnBattlefield = true)
    (hn : n > 0)
    (hnotUnprev :
      let resolvedSnap := g.refreshOrKeepDamageSnapshot srcSnap
      let resolvedSrc? := srcObj?.orElse (fun _ => g.damageSourceObjFromSnapshot? (some resolvedSnap))
        |>.orElse (fun _ => g.resolvingMovedDamageSource?)
      g.damageCantBePrevented combat resolvedSrc? (some resolvedSnap) = false)
    (hchoice : rep.choice? = none)
    (hprev : rep.prevented = true)
    (hnoShield : rep.shieldRemoved = false)
    (hnoRedir : rep.redirectedTo? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hnoSplitRedir : rep.splitRedirectSpecs = #[])
    (hnoPut : rep.putCounters = #[])
    (hnoRem : rep.removeCounters = #[])
    (hnoRemCnt : rep.removeCounterCounts = #[])
    (hnoPutSrc : rep.putCountersOnSource = #[])
    (hnoBack : rep.dealBackSpecs = #[])
    (hnoGain : rep.gainLifeSpecs = #[] := by rfl)
    (hnoReflPrev : rep.reflexivePreventSpecs = #[] := by rfl)
    (hnoShuffle : rep.shuffleCreatureTargets = #[]) :
    g.markDamageOn o n msg deathtouch combat false (source := some srcSnap)
        (sourceObj := srcObj?) (replaced := some rep) (consumeOrder := false) (cause := cause)
        (skipReplace := false) =
      let resolvedSnap := g.refreshOrKeepDamageSnapshot srcSnap
      let resolvedSrc? := srcObj?.orElse (fun _ => g.damageSourceObjFromSnapshot? (some resolvedSnap))
        |>.orElse (fun _ => g.resolvingMovedDamageSource?)
      let srcEvent : EventObject :=
        { resolvedSnap with
          keywords := if deathtouch then KeywordAbility.add resolvedSnap.keywords Keyword.deathtouch
                      else resolvedSnap.keywords }
      let fallbackCtrl := (resolvedSrc?.bind g.controllerOf).orElse (fun _ => g.controllerOf o)
      let g1 := g.recordDamagePrevented srcEvent (.permanent (g.snapshot o)) rep.preventedAmount rep.cause
        fallbackCtrl
      g1.logMsg s!"Damage that would be dealt to {g1.name o} is prevented" := by
  unfold markDamageOn
  simp only [Option.map_some, Option.orElse_some, Bool.false_or, hnotUnprev, Option.isNone_some,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hbf, Bool.not_true,
    Option.getD_some, hchoice, hnoRedir, hnoRedirP, hnoSplitRedir, Option.bind_none, Option.filter, hn, decide_true,
    Bool.not_false, hprev, hnoShield, Bool.and_self, hnoPut, hnoRem, hnoRemCnt, hnoPutSrc, hnoBack,
    hnoGain, hnoReflPrev, queuePreventedDamageReflexive, hnoShuffle, Array.isEmpty_empty, Array.foldl_empty]

/-- CR 122.1c / 702.90c: When preventable damage (`n > 0`, `!unpreventable`) is prevented by a
shield counter (`rep.shieldRemoved = true`), `Game.markDamageOn` removes one shield counter and
NEVER calls `applyMarkedDamage`—zero `-1 / -1` counters are placed even when
`damageSourceHasInfect = true`. -/
theorem markDamageOn_shieldCounter_prevents_infect (g : Game) (o : GameObject) (n : Int)
    (msg : String) (deathtouch combat : Bool)
    (srcSnap : EventObject) (srcObj? : Option GameObject) (rep : DamageReplacementResult)
    (cause : Option EventCause)
    (hbf : o.isOnBattlefield = true)
    (hn : n > 0)
    (hnotUnprev :
      let resolvedSnap := g.refreshOrKeepDamageSnapshot srcSnap
      let resolvedSrc? := srcObj?.orElse (fun _ => g.damageSourceObjFromSnapshot? (some resolvedSnap))
        |>.orElse (fun _ => g.resolvingMovedDamageSource?)
      g.damageCantBePrevented combat resolvedSrc? (some resolvedSnap) = false)
    (hchoice : rep.choice? = none)
    (hshield : rep.shieldRemoved = true)
    (hnoRedir : rep.redirectedTo? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hnoSplitRedir : rep.splitRedirectSpecs = #[])
    (hnoPut : rep.putCounters = #[])
    (hnoPutSrc : rep.putCountersOnSource = #[])
    (hnoRem : rep.removeCounters = #[])
    (hnoRemCnt : rep.removeCounterCounts = #[]) :
    g.markDamageOn o n msg deathtouch combat false (source := some srcSnap)
        (sourceObj := srcObj?) (replaced := some rep) (consumeOrder := false) (cause := cause)
        (skipReplace := false) =
      let resolvedSnap := g.refreshOrKeepDamageSnapshot srcSnap
      let srcEvent : EventObject :=
        { resolvedSnap with
          keywords := if deathtouch then KeywordAbility.add resolvedSnap.keywords Keyword.deathtouch
                      else resolvedSnap.keywords }
      let defaultCause :=
        rep.cause.orElse (fun _ =>
          if n <= 0 then none
          else g.currentResolvingContext?.map fun (src, ctrl) => .oneShotEffect none src ctrl)
      g.withBatch defaultCause fun g =>
        let shieldCause := g.resolveOptionalCause rep.shieldRemoveCause (fallbackCtrl := g.controllerOf o)
        let oCur := (g.findObject? o.id).getD o
        let oName := g.name oCur
        let ctrl := g.controllerOf oCur
        let g := g.recordDamagePrevented srcEvent (.permanent (g.snapshot oCur)) rep.preventedAmount
          (some shieldCause) ctrl
        let g := g.recordRemoveCounters oCur.id .shield 1 (byPlayer := ctrl)
          (noActor := ctrl.isNone) (cause := some shieldCause)
        g.logMsg s!"A shield counter is removed from {oName} instead of damage" := by
  unfold markDamageOn
  simp only [Option.map_some, Option.orElse_some, Bool.false_or, hnotUnprev, Option.isNone_some,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hbf, Bool.not_true,
    Option.getD_some, hchoice, hnoRedir, hnoRedirP, hnoSplitRedir, Option.bind_none, Option.filter, hn, decide_true,
    Bool.not_false, hshield, Bool.and_self, hnoPut, hnoPutSrc, hnoRem, hnoRemCnt, Array.isEmpty_empty, Array.foldl_empty]
  congr 1
  funext g1
  rw [findObject?_getD_idem_inf]

/-- CR 510.2 / 702.90c: Combat damage dealt to a creature (`Game.dealCombatStepToCreature`) routes
directly through `Game.markDamageOn` with `combat := true`, `source := some (g.snapshot src)`, and
`sourceObj := some src`, so a live battlefield source with infect deals combat damage to creatures
as `-1 / -1` counters. -/
theorem dealCombatStepToCreature_calls_markDamageOn_infect (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (combatCause : Option EventCause) (k evBefore : Nat)
    (srcId tid : ObjectId) (amt : Int) (src t : GameObject)
    (hsrc : g.findObject? srcId = some src) (hsrcBf : src.isOnBattlefield = true)
    (ht : g.findObject? tid = some t) (htBf : t.isOnBattlefield = true)
    (hchoice :
      (g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
        (recipientPerm? := some t) (combat := true) (cause := combatCause)).choice? = none)
    (hnoRedirP :
      (g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
        (recipientPerm? := some t) (combat := true) (cause := combatCause)).redirectedToPlayer? = none) :
    let rep := g.replaceDamage amt (src? := some src) (srcEvent? := some (g.snapshot src))
      (recipientPerm? := some t) (combat := true) (cause := combatCause)
    let g1 := g.markDamageOn t amt
      s!"{g.name src} deals {rep.amount} combat damage to {g.name t}"
      (deathtouch := g.hasDeathtouch src) (combat := true)
      (source := some (g.snapshot src)) (sourceObj := some src)
      (replaced := some rep) (consumeOrder := true) (cause := rep.cause)
    (g.dealCombatStepToCreature dealtBySrc combatCause k evBefore srcId tid amt).1 =
      if g1.sbaPaused then g1.chainWork (.dealAssignedCombatDamage (k + 1)) else g1 := by
  unfold dealCombatStepToCreature
  simp only [hsrc, hsrcBf, ht, htBf, Option.filter, ↓reduceIte, hchoice, hnoRedirP]
  split <;> rfl

/-- CR 701.14a / 702.90c: Fight damage (`Game.dealFightDamage`) routes through `Game.dealDamageFrom`
with `source := some src` (and hence `dealDamageToPermanentCore` → `markDamageOn`), so fighting
creatures with infect deal their fight damage as `-1 / -1` counters. -/
theorem dealFightDamage_eq_dealDamageFrom_infect (g : Game) (src dest : GameObject)
    (cause : Option EventCause) (amount : Option Nat) :
    g.dealFightDamage src dest cause amount =
      g.dealDamageFrom (g.name src) dest (Int.ofNat (amount.getD (g.power src).toNat))
        (source := some src) (cause := cause) := rfl

/-- CR 702.90c,e: Noncombat spell/ability permanent damage (`Game.dealDamageToPermanent`) with
`g.sbaPaused = false` routes directly into `Game.dealDamageToPermanentCore` (resolving both
live and departed LKI damage sources). -/
theorem dealDamageToPermanent_calls_core_infect (g : Game) (o : GameObject) (n : Int)
    (source : Option EventObject) (cause : Option EventCause) (suppressLifelink : Bool)
    (hnotPaused : g.sbaPaused = false) :
    let srcEvent? :=
      (source.map g.refreshOrKeepDamageSnapshot).orElse (fun _ => g.resolvingDamageSourceEvent?)
    let srcObj? :=
      (g.damageSourceObjFromSnapshot? srcEvent?).orElse (fun _ => g.resolvingMovedDamageSource?)
    g.dealDamageToPermanent o n source cause suppressLifelink =
      g.dealDamageToPermanentCore o n none false srcObj? srcEvent? cause suppressLifelink
        (fun ev? => .dealDamageToPermanent o.id n.toNat ev? cause suppressLifelink) := by
  unfold dealDamageToPermanent
  simp [hnotPaused]

/-- CR 702.90c,e: Named-source noncombat/fight permanent damage (`Game.dealDamageFrom`) with
`g.sbaPaused = false` routes directly into `Game.dealDamageToPermanentCore`. -/
theorem dealDamageFrom_calls_core_infect (g : Game) (sourceName : String) (o : GameObject) (n : Int)
    (deathtouch : Bool) (source : Option GameObject) (sourceSnap : Option EventObject)
    (cause : Option EventCause) (suppressLifelink : Bool)
    (hnotPaused : g.sbaPaused = false) :
    let resolvedSrc? :=
      source.orElse (fun _ => g.damageSourceObjFromSnapshot? sourceSnap)
        |>.orElse (fun _ => g.resolvingMovedDamageSource?)
    let srcEvent? :=
      match resolvedSrc? with
      | some src => some ((sourceSnap.map g.refreshOrKeepDamageSnapshot).getD (g.snapshotDamageSource src))
      | none => sourceSnap.map g.refreshOrKeepDamageSnapshot
    g.dealDamageFrom sourceName o n deathtouch source sourceSnap cause suppressLifelink =
      g.dealDamageToPermanentCore o n (some sourceName) deathtouch resolvedSrc? srcEvent? cause
        suppressLifelink
        (fun ev? => .dealDamageFrom sourceName ev? o.id n.toNat deathtouch cause suppressLifelink) := by
  unfold dealDamageFrom
  simp only [hnotPaused, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- CR 702.90c / 120.3d: Noncombat permanent damage in `Game.dealDamageToPermanentCore` (with
`namedSource? = none`, `suppressLifelink = true`, no interactive replacement choice, and no
order/finite-prevention consumption) routes directly into `Game.markDamageOn` inside
`g.withBatch`. -/
theorem dealDamageToPermanentCore_unnamed_calls_markDamageOn_infect (g : Game) (o : GameObject)
    (n : Int) (deathtouch : Bool) (srcObj? : Option GameObject) (srcEvent? : Option EventObject)
    (cause : Option EventCause) (mkWorkStep : Option EventObject → WorkStep)
    (rep : DamageReplacementResult)
    (hrep : g.replaceDamage n (src? := srcObj?) (srcEvent? := srcEvent?) (recipientPerm? := some o)
      (cause := cause) = rep)
    (hchoice : rep.choice? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hnoApp : rep.applied = #[])
    (hnoCons : rep.consumedPreventions = #[])
    (hnoConsRedir : rep.consumedRedirects = #[])
    (hnoSplitRedir : rep.splitRedirectSpecs = #[]) :
    let dealtAmt := rep.amount
    let msg := s!"{g.name o} is dealt {dealtAmt} damage"
    let defaultCause :=
      cause.orElse (fun _ =>
        if dealtAmt <= 0 && !rep.shieldRemoved && rep.removeCounters.isEmpty then none
        else g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
          .oneShotEffect none
            (ctxSrc.orElse (fun _ => srcEvent?.bind (·.id)))
            (ctrl.orElse (fun _ => srcEvent?.bind (·.controller))))
    g.dealDamageToPermanentCore o n none deathtouch srcObj? srcEvent? cause true
        mkWorkStep =
      g.withBatch defaultCause fun g =>
        g.markDamageOn o n msg deathtouch
          (source := srcEvent?) (sourceObj := srcObj?) (replaced := some rep)
          (consumeOrder := false) (cause := cause) := by
  unfold dealDamageToPermanentCore
  rw [hrep]
  simp only [hchoice, hnoRedirP, redirectedPlayerInfectChoice?, Option.isSome_none, Bool.and_false,
    hnoApp, hnoCons, hnoConsRedir, hnoSplitRedir, consumeReplacementOrder, consumeFinitePreventions,
    consumeFiniteRedirects, Array.isEmpty_empty, Array.foldl_empty, Bool.or_true, Bool.and_true, Bool.true_or, ↓reduceIte]

/-! ### 8. CR 702.90b,d–e / CR 108.4a / CR 120.3b,f–g / CR 120.8 / CR 122.1f / CR 122.6 / CR 614.1a / CR 615.1 — Player Damage (Poison Counters, No Life Loss) -/

/-- CR 702.90b / 108.4a / 120.3b / 122.1f / 122.6 / 614.1a: Positive unprevented combat damage
dealt to a player (`Game.dealCombatStepToPlayerDealt`) by a source with Infect
(`damageSourceHasInfect (some src) srcEvent = true`, `srcEvent.toxic = 0`) records
`GameEvent.damagedPlayer ... true` followed by `GameEvent.poisoned` for `poisonAmt` counters
(modified by `modifyPlayerCountersToPut` and attributed to the source's controller or owner per
CR 108.4a) and ZERO `GameEvent.life` events—regardless of `playerLifeTotalCantChange`,
`playerCantLoseLife` (CR 119.8), or `damageReducesLifeToAtLeastOne`. -/
theorem dealCombatStepToPlayerDealt_infect_gives_poison_no_life_loss (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hnoPrevAmt : rep.preventedAmount = 0)
    (hpos : rep.amount > 0)
    (hinf : g.damageSourceHasInfect (some src) srcEvent = true)
    (hnoTox : srcEvent.toxic = 0) :
    let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
    let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dealtCause))
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    let (poisonAmt, applied, capApplied) :=
      g1.resolvePlayerCounterReplacementsSuppressed defn .poison rep.amount.toNat putter dealtCause (order := g1.replacementOrder)
    let g1b := g1.consumeReplacementOrder applied
    let g1c := if capApplied then g1b.applyPlayerCounterCapEffect defn .poison dealtCause else g1b
    let g2 :=
      if poisonAmt > 0 then
        g1c.record (GameEvent.poisoned g1c.turnNumber defn poisonAmt (byPlayer := putter) (cause := dealtCause))
      else g1c
    let defnPoison := (g2.findPlayer? defn).map (·.poison) |>.getD 0
    (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep).1 =
      g2.logMsg s!"{g2.name src} deals {rep.amount} combat damage to {defnName} ({defnPoison} poison)" := by
  dsimp only
  unfold dealCombatStepToPlayerDealt
  simp only [Id.run, hnoPrevAmt, Nat.lt_irrefl, ↓reduceIte, hinf, Bool.true_or, hpos, hnoTox,
    decide_true, decide_false, Bool.and_false, Bool.not_true, Bool.false_and, Bool.false_eq_true]
  generalize rep.cause.getD (.turnBased (.dealCombatDamage fs)) = dc
  generalize g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dc)) = s1
  generalize (srcEvent.controller.orElse fun _ => srcEvent.id.map fun _ => srcEvent.owner) = pt
  rcases s1.resolvePlayerCounterReplacementsSuppressed defn .poison rep.amount.toNat pt dc s1.replacementOrder with ⟨poisonAmt, applied, capApplied⟩
  dsimp only
  cases capApplied <;> by_cases hpa : poisonAmt > 0 <;>
    simp only [hpa, Bool.false_eq_true, ↓reduceIte, pure] <;>
    split <;> rfl

/-- CR 702.90b / 108.4a / 120.3b,g / 122.1f / 122.6 / 614.1a / 702.164c: When a combat-damage
source has BOTH Infect (`damageSourceHasInfect (some src) srcEvent = true`) AND Toxic
(`srcEvent.toxic > 0`), dealing positive unprevented combat damage to a player records
`GameEvent.damagedPlayer`, gives Infect poison counters (`poisonAmt`, via
`modifyPlayerCountersToPut` and the CR 108.4a putter), AND additionally gives Toxic poison
counters (`toxicAmt`, via `modifyPlayerCountersToPut` and the same CR 108.4a putter) whenever
`toxicAmt > 0`, with zero `GameEvent.life` loss. -/
theorem dealCombatStepToPlayerDealt_infect_with_toxic_additive (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hnoPrevAmt : rep.preventedAmount = 0)
    (hpos : rep.amount > 0)
    (hinf : g.damageSourceHasInfect (some src) srcEvent = true)
    (htox : srcEvent.toxic > 0)
    (hnoToxChoice :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dealtCause))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let (poisonAmt, pApp, pCap) :=
        g1.resolvePlayerCounterReplacementsSuppressed defn .poison rep.amount.toNat putter dealtCause (order := g1.replacementOrder)
      let g1b := g1.consumeReplacementOrder pApp
      let g1c := if pCap then g1b.applyPlayerCounterCapEffect defn .poison dealtCause else g1b
      let g2 :=
        if poisonAmt > 0 then
          g1c.record (GameEvent.poisoned g1c.turnNumber defn poisonAmt (byPlayer := putter) (cause := dealtCause))
        else g1c
      let defnPoison := (g2.findPlayer? defn).map (·.poison) |>.getD 0
      let g3 := g2.logMsg s!"{g2.name src} deals {rep.amount} combat damage to {defnName} ({defnPoison} poison)"
      (g3.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g3.replacementOrder)).2.2.1 = none) :
    let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
    let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dealtCause))
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    let (poisonAmt, pApp, pCap) :=
      g1.resolvePlayerCounterReplacementsSuppressed defn .poison rep.amount.toNat putter dealtCause (order := g1.replacementOrder)
    let g1b := g1.consumeReplacementOrder pApp
    let g1c := if pCap then g1b.applyPlayerCounterCapEffect defn .poison dealtCause else g1b
    let g2 :=
      if poisonAmt > 0 then
        g1c.record (GameEvent.poisoned g1c.turnNumber defn poisonAmt (byPlayer := putter) (cause := dealtCause))
      else g1c
    let defnPoison := (g2.findPlayer? defn).map (·.poison) |>.getD 0
    let g3 := g2.logMsg s!"{g2.name src} deals {rep.amount} combat damage to {defnName} ({defnPoison} poison)"
    let (toxicAmt, tApp, _, tCap) :=
      g3.resolvePlayerCounterReplacements defn .poison srcEvent.toxic putter dealtCause (order := g3.replacementOrder)
    let g3b := g3.consumeReplacementOrder tApp
    let g3c := if tCap then g3b.applyPlayerCounterCapEffect defn .poison dealtCause else g3b
    let g4 :=
      if toxicAmt > 0 then
        (g3c.record (GameEvent.poisoned g3c.turnNumber defn toxicAmt
          (byPlayer := putter) (cause := dealtCause))).logMsg
          s!"{defnName} gets {toxicAmt} poison counter(s) (toxic)"
      else g3c
    (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep).1 = g4 := by
  dsimp only at hnoToxChoice ⊢
  unfold dealCombatStepToPlayerDealt
  simp only [Id.run, hnoPrevAmt, Nat.lt_irrefl, ↓reduceIte, hinf, Bool.true_or, hpos, htox,
    decide_true, Bool.and_self, Bool.not_true, Bool.false_and, Bool.false_eq_true]
  generalize rep.cause.getD (.turnBased (.dealCombatDamage fs)) = dc at hnoToxChoice ⊢
  generalize g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dc)) = s1 at hnoToxChoice ⊢
  generalize (srcEvent.controller.orElse fun _ => srcEvent.id.map fun _ => srcEvent.owner) = pt at hnoToxChoice ⊢
  generalize s1.resolvePlayerCounterReplacementsSuppressed defn .poison rep.amount.toNat pt dc s1.replacementOrder = pres at hnoToxChoice ⊢
  rcases pres with ⟨poisonAmt, pApp, pCap⟩
  dsimp only at hnoToxChoice ⊢
  cases pCap <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnoToxChoice ⊢
  · by_cases hpa : poisonAmt > 0 <;> simp only [hpa, ↓reduceIte] at hnoToxChoice ⊢
    · generalize ((s1.consumeReplacementOrder pApp).record (GameEvent.poisoned (s1.consumeReplacementOrder pApp).turnNumber defn poisonAmt (byPlayer := pt) (cause := dc))) = s2 at hnoToxChoice ⊢
      generalize (s2.logMsg s!"{s2.name src} deals {rep.amount} combat damage to {defnName} ({(s2.findPlayer? defn).map (·.poison) |>.getD 0} poison)") = s3 at hnoToxChoice ⊢
      generalize s3.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s3.replacementOrder = tres at hnoToxChoice ⊢
      rcases tres with ⟨toxicAmt, tApp, tCh?, tCap⟩
      dsimp only at hnoToxChoice ⊢
      rw [hnoToxChoice]
      cases tCap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (by_cases hta : toxicAmt > 0 <;> simp only [hta, ↓reduceIte, pure] <;> split <;> rfl)
    · generalize (s1.consumeReplacementOrder pApp) = s2 at hnoToxChoice ⊢
      generalize (s2.logMsg s!"{s2.name src} deals {rep.amount} combat damage to {defnName} ({(s2.findPlayer? defn).map (·.poison) |>.getD 0} poison)") = s3 at hnoToxChoice ⊢
      generalize s3.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s3.replacementOrder = tres at hnoToxChoice ⊢
      rcases tres with ⟨toxicAmt, tApp, tCh?, tCap⟩
      dsimp only at hnoToxChoice ⊢
      rw [hnoToxChoice]
      cases tCap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (by_cases hta : toxicAmt > 0 <;> simp only [hta, ↓reduceIte, pure] <;> split <;> rfl)
  · by_cases hpa : poisonAmt > 0 <;> simp only [hpa, ↓reduceIte] at hnoToxChoice ⊢
    · generalize (((s1.consumeReplacementOrder pApp).applyPlayerCounterCapEffect defn .poison dc).record (GameEvent.poisoned ((s1.consumeReplacementOrder pApp).applyPlayerCounterCapEffect defn .poison dc).turnNumber defn poisonAmt (byPlayer := pt) (cause := dc))) = s2 at hnoToxChoice ⊢
      generalize (s2.logMsg s!"{s2.name src} deals {rep.amount} combat damage to {defnName} ({(s2.findPlayer? defn).map (·.poison) |>.getD 0} poison)") = s3 at hnoToxChoice ⊢
      generalize s3.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s3.replacementOrder = tres at hnoToxChoice ⊢
      rcases tres with ⟨toxicAmt, tApp, tCh?, tCap⟩
      dsimp only at hnoToxChoice ⊢
      rw [hnoToxChoice]
      cases tCap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (by_cases hta : toxicAmt > 0 <;> simp only [hta, ↓reduceIte, pure] <;> split <;> rfl)
    · generalize ((s1.consumeReplacementOrder pApp).applyPlayerCounterCapEffect defn .poison dc) = s2 at hnoToxChoice ⊢
      generalize (s2.logMsg s!"{s2.name src} deals {rep.amount} combat damage to {defnName} ({(s2.findPlayer? defn).map (·.poison) |>.getD 0} poison)") = s3 at hnoToxChoice ⊢
      generalize s3.resolvePlayerCounterReplacements defn .poison srcEvent.toxic pt dc s3.replacementOrder = tres at hnoToxChoice ⊢
      rcases tres with ⟨toxicAmt, tApp, tCh?, tCap⟩
      dsimp only at hnoToxChoice ⊢
      rw [hnoToxChoice]
      cases tCap <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (by_cases hta : toxicAmt > 0 <;> simp only [hta, ↓reduceIte, pure] <;> split <;> rfl)

/-- CR 120.8 / 702.90b: When `rep.preventedAmount = 0` and `rep.amount ≤ 0`,
`Game.dealCombatStepToPlayerDealt` with an Infect source records zero `damagedPlayer`, zero
`poisoned`, and zero `life` events, returning `g` unchanged. -/
theorem dealCombatStepToPlayerDealt_infect_zero_noop (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hnoPrevAmt : rep.preventedAmount = 0)
    (hnonPos : ¬(rep.amount > 0))
    (hinf : g.damageSourceHasInfect (some src) srcEvent = true) :
    (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep).1 = g := by
  unfold dealCombatStepToPlayerDealt
  simp only [Id.run, hnoPrevAmt, Nat.lt_irrefl, ↓reduceIte, hinf, Bool.true_or, hnonPos,
    decide_false, Bool.false_and, Bool.not_true, Bool.false_eq_true, pure]
  split <;> rfl

/-- CR 615.1 / 702.90b: When combat damage to a player is prevented (`dealCombatStepToPlayerPrevented`
with no deal-back, token, or reflexive riders), ZERO `GameEvent.damagedPlayer`, ZERO
`GameEvent.poisoned`, and ZERO `GameEvent.life` events are recorded—even when `src` has Infect. -/
theorem dealCombatStepToPlayerPrevented_no_poison (g : Game)
    (src : GameObject) (srcEvent : EventObject) (defn : PlayerId) (defnName : String)
    (rep : DamageReplacementResult)
    (hnoBack : rep.dealBackSpecs = #[])
    (hnoGain : rep.gainLifeSpecs = #[] := by rfl)
    (hnoTok : rep.createTokenSpecs = #[])
    (hnoRefl : rep.reflexivePreventSpecs = #[]) :
    let g1 :=
      if rep.preventedAmount > 0 then
        let prevCause :=
          g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
            (fallbackCtrl := (g.controllerOf src).orElse (fun _ => some defn))
        g.record (GameEvent.damagePrevented g.turnNumber srcEvent (.player defn)
          rep.preventedAmount prevCause)
      else g
    g.dealCombatStepToPlayerPrevented src srcEvent defn defnName rep =
      if g1.playerProtectedFrom defn (some src) then
        g1.logMsg s!"combat damage to {defnName} is prevented"
      else
        g1.logMsg s!"combat damage from {g1.name src} is prevented" := by
  unfold dealCombatStepToPlayerPrevented
  simp only [Id.run, hnoBack, hnoGain, hnoTok, hnoRefl, queuePreventedDamageReflexive, Array.foldl_empty]
  by_cases hpa : rep.preventedAmount > 0 <;>
    simp only [hpa, ↓reduceIte] <;>
    rfl

private theorem withBatch_congr_inf (g : Game) (c : Option EventCause) (f1 f2 : Game → Game)
    (h : ∀ (cb : Option (BatchId × Option EventCause)) (ob : OpenBatchSnapshot) (q : Bool),
      f1 { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q } =
        f2 { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }) :
    g.withBatch c f1 = g.withBatch c f2 := by
  unfold withBatch withBatchReturn withBatchCoreReturn
  cases g.currentBatch with
  | some p =>
    dsimp only
    have h1 :
        { g with
          currentBatch := some (p.1, p.2.orElse fun _ => c)
          openBatchSuppressInteractive :=
            false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay } =
        { g with
          currentBatch := some (p.1, p.2.orElse fun _ => c)
          openBatch := g.openBatch
          openBatchSuppressInteractive :=
            false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay } := rfl
    rw [h1, h]
  | none =>
    dsimp only
    rw [h]

/-- CR 702.90b,d–e / 108.4a / 120.3b / 122.1f / 122.6 / 614.1a: Noncombat damage dealt to a
player (`Game.dealDamageToPlayer`) by a source `src` with Infect
(`damageSourceHasInfect (some src) srcEvent = true`, `rep.amount > 0`, `suppressLifelink = true`,
no redirect/prevention) records `GameEvent.damagedPlayer ... false` followed by `GameEvent.poisoned`
(modified by `modifyPlayerCountersToPut`, attributed to the source's controller or owner per
CR 108.4a) and ZERO `GameEvent.life` events—regardless of `playerLifeTotalCantChange`,
`playerCantLoseLife` (CR 119.8), or `damageReducesLifeToAtLeastOne`. -/
theorem dealDamageToPlayer_infect_gives_poison_no_life_loss (g : Game) (pid : PlayerId) (n : Int)
    (src : GameObject) (srcSnap : EventObject) (cause : Option EventCause) (pl : Player)
    (rep : DamageReplacementResult)
    (hnotPaused : g.sbaPaused = false)
    (hstill : g.stillInGame pid = true)
    (hpl : g.findPlayer? pid = some pl)
    (hsnapIdem : g.refreshOrKeepDamageSnapshot srcSnap = srcSnap)
    (hrep : g.replaceDamage n (src? := some src) (srcEvent? := some srcSnap)
      (recipientPlayer? := some pid) (unpreventable := true) (cause := cause) = rep)
    (hchoice : rep.choice? = none)
    (hnoApp : rep.applied = #[])
    (hnoCons : rep.consumedPreventions = #[])
    (hnoConsRedir : rep.consumedRedirects = #[])
    (hnoRedir : rep.redirectedTo? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hnoSplitRedir : rep.splitRedirectSpecs = #[])
    (hnoPutSrc : rep.putCountersOnSource = #[])
    (hnoMill : rep.millEachOpponentSpecs = #[])
    (hnoDrawHalf : rep.drawHalfSpecs = #[])
    (hnoPrev : rep.prevented = false)
    (hpos : rep.amount > 0)
    (hinf : ∀ (cb : Option (BatchId × Option EventCause)) (ob : OpenBatchSnapshot) (q : Bool),
      let g0 := { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }
      let srcEvent := g0.refreshOrKeepDamageSnapshot srcSnap
      let dmgCause :=
        g0.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (if (g0.findLiveSourceObject? src.id).isSome then g0.controllerOf src
            else srcEvent.controller).orElse (fun _ => srcEvent.controller))
      let g1 := g0.record (GameEvent.damagedPlayer g0.turnNumber srcEvent pid rep.amount.toNat false
        (cause := dmgCause))
      g1.damageSourceHasInfect (some src) srcEvent = true)
    (hnoInfChoice :
      let dmgCause0 :=
        g.resolveOptionalCause rep.cause (fallbackSrc := srcSnap.id)
          (fallbackCtrl := (if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src
            else srcSnap.controller).orElse (fun _ => srcSnap.controller))
      let counterPutter? := srcSnap.controller.orElse (fun _ => srcSnap.id.map fun _ => srcSnap.owner)
      (if rep.prevented || rep.amount <= 0 || rep.redirectedTo?.isSome ||
          g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay then
        none
      else if g.damageSourceHasInfect (some src) srcSnap || g.damageToPlayerAsInfect pid then
        (g.resolvePlayerCounterReplacements pid .poison rep.amount.toNat counterPutter? dmgCause0 (order := g.replacementOrder)).2.2.1
      else none) = none) :
    let defaultCause :=
      cause.orElse (fun _ =>
        if rep.amount <= 0 then none
        else
          let fbCtrl :=
            (match (g.findObject? src.id).filter GameObject.isOnBattlefield with
             | some liveSrc => g.controllerOf liveSrc
             | none => srcSnap.controller).orElse (fun _ => srcSnap.controller)
          g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
            .oneShotEffect none (ctxSrc.orElse (fun _ => some src.id)) (ctrl.orElse (fun _ => fbCtrl)))
    g.dealDamageToPlayer pid n (preventable := false) (source := some src)
        (sourceSnap := some srcSnap) (cause := cause) (suppressLifelink := true) =
      g.withBatch defaultCause fun g =>
        let srcEvent := g.refreshOrKeepDamageSnapshot srcSnap
        let dmgCause :=
          g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
            (fallbackCtrl := (if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src
              else srcEvent.controller).orElse (fun _ => srcEvent.controller))
        let g := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent pid rep.amount.toNat false
          (cause := dmgCause))
        let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
        let (poisonAmt, applied, capApplied) :=
          g.resolvePlayerCounterReplacementsSuppressed pid .poison rep.amount.toNat putter dmgCause (order := g.replacementOrder)
        let g := g.consumeReplacementOrder applied
        let g := if capApplied then g.applyPlayerCounterCapEffect pid .poison dmgCause else g
        let g :=
          if poisonAmt > 0 then
            g.record (GameEvent.poisoned g.turnNumber pid poisonAmt
              (byPlayer := putter) (cause := dmgCause))
          else g
        g.logMsg s!"{pl.name} gets {poisonAmt} poison counter(s) (infect)" := by
  unfold dealDamageToPlayer applyResolvedDamageToPlayer
  dsimp only at hnoInfChoice
  simp only [hnoPrev, hnoRedir, Option.isSome_none, Bool.false_or, Bool.or_false] at hnoInfChoice
  have hne0 : (rep.amount == 0) = false := by
    have : rep.amount ≠ 0 := by omega
    simp [beq_false_of_ne, this]
  simp only [Option.orElse_some, Option.map_some, hsnapIdem, Option.getD_some, Option.bind_some,
    Bool.false_and, Bool.not_false,
    hnotPaused, Bool.false_eq_true, ↓reduceIte, hstill, Bool.not_true, hpl, hrep, hchoice,
    hnoPrev, hnoRedir, hnoRedirP, Option.isSome_none, Bool.false_or, Bool.or_false, hnoInfChoice,
    hnoApp, hnoCons, hnoConsRedir, consumeReplacementOrder, consumeFinitePreventions,
    consumeFiniteRedirects, Array.isEmpty_empty,
    Bool.or_true, hnoSplitRedir, Option.bind_none, Option.filter, hnoPutSrc, hnoMill, hnoDrawHalf,
    applyDrawHalfSpecs_empty, Array.foldl_empty,
    hne0, Option.isSome_some, Bool.and_false, Bool.and_true, decide_eq_true_eq]
  apply withBatch_congr_inf
  intro cb ob q
  have hinf' := hinf cb ob q
  dsimp only at hinf' ⊢
  simp only [hpos, decide_true, ↓reduceIte, hinf',
    Bool.true_and, Bool.true_or]

/-- CR 108.4a / 120.3b / 702.90b,e: When a controllerless Infect source in a non-battlefield,
non-stack zone (`srcEvent.controller = none`, `srcEvent.id = some sid`) deals noncombat damage to a
player via `Game.dealDamageToPlayer`, the poison counters are attributed to `some srcEvent.owner`. -/
theorem dealDamageToPlayer_infect_otherZone_owner_eq (g : Game) (pid : PlayerId) (n : Int)
    (src : GameObject) (srcSnap : EventObject) (sid : ObjectId) (cause : Option EventCause)
    (pl : Player) (rep : DamageReplacementResult)
    (hnotPaused : g.sbaPaused = false)
    (hstill : g.stillInGame pid = true)
    (hpl : g.findPlayer? pid = some pl)
    (hsnapIdem : g.refreshOrKeepDamageSnapshot srcSnap = srcSnap)
    (hsnapBatch : ∀ (cb : Option (BatchId × Option EventCause)) (ob : OpenBatchSnapshot) (q : Bool),
      ({ g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }).refreshOrKeepDamageSnapshot srcSnap = srcSnap)
    (hnoCtrl : srcSnap.controller = none)
    (hsid : srcSnap.id = some sid)
    (hrep : g.replaceDamage n (src? := some src) (srcEvent? := some srcSnap)
      (recipientPlayer? := some pid) (unpreventable := true) (cause := cause) = rep)
    (hchoice : rep.choice? = none)
    (hnoApp : rep.applied = #[])
    (hnoCons : rep.consumedPreventions = #[])
    (hnoConsRedir : rep.consumedRedirects = #[])
    (hnoRedir : rep.redirectedTo? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hnoSplitRedir : rep.splitRedirectSpecs = #[])
    (hnoPutSrc : rep.putCountersOnSource = #[])
    (hnoMill : rep.millEachOpponentSpecs = #[])
    (hnoDrawHalf : rep.drawHalfSpecs = #[])
    (hnoPrev : rep.prevented = false)
    (hpos : rep.amount > 0)
    (hinf : ∀ (cb : Option (BatchId × Option EventCause)) (ob : OpenBatchSnapshot) (q : Bool),
      let g0 := { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }
      let dmgCause :=
        g0.resolveOptionalCause rep.cause (fallbackSrc := srcSnap.id)
          (fallbackCtrl := (if (g0.findLiveSourceObject? src.id).isSome then g0.controllerOf src
            else none).orElse (fun _ => none))
      let g1 := g0.record (GameEvent.damagedPlayer g0.turnNumber srcSnap pid rep.amount.toNat false
        (cause := dmgCause))
      g1.damageSourceHasInfect (some src) srcSnap = true)
    (hnoInfChoice :
      let dmgCause0 :=
        g.resolveOptionalCause rep.cause (fallbackSrc := srcSnap.id)
          (fallbackCtrl := (if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src
            else srcSnap.controller).orElse (fun _ => srcSnap.controller))
      let counterPutter? := srcSnap.controller.orElse (fun _ => srcSnap.id.map fun _ => srcSnap.owner)
      (if rep.prevented || rep.amount <= 0 || rep.redirectedTo?.isSome ||
          g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay then
        none
      else if g.damageSourceHasInfect (some src) srcSnap || g.damageToPlayerAsInfect pid then
        (g.resolvePlayerCounterReplacements pid .poison rep.amount.toNat counterPutter? dmgCause0 (order := g.replacementOrder)).2.2.1
      else none) = none) :
    let defaultCause :=
      cause.orElse (fun _ =>
        if rep.amount <= 0 then none
        else
          let fbCtrl :=
            (match (g.findObject? src.id).filter GameObject.isOnBattlefield with
             | some liveSrc => g.controllerOf liveSrc
             | none => none).orElse (fun _ => none)
          g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
            .oneShotEffect none (ctxSrc.orElse (fun _ => some src.id)) (ctrl.orElse (fun _ => fbCtrl)))
    g.dealDamageToPlayer pid n (preventable := false) (source := some src)
        (sourceSnap := some srcSnap) (cause := cause) (suppressLifelink := true) =
      g.withBatch defaultCause fun g =>
        let dmgCause :=
          g.resolveOptionalCause rep.cause (fallbackSrc := some sid)
            (fallbackCtrl := (if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src
              else none).orElse (fun _ => none))
        let g := g.record (GameEvent.damagedPlayer g.turnNumber srcSnap pid rep.amount.toNat false
          (cause := dmgCause))
        let (poisonAmt, applied, capApplied) :=
          g.resolvePlayerCounterReplacementsSuppressed pid .poison rep.amount.toNat (some srcSnap.owner) dmgCause (order := g.replacementOrder)
        let g := g.consumeReplacementOrder applied
        let g := if capApplied then g.applyPlayerCounterCapEffect pid .poison dmgCause else g
        let g :=
          if poisonAmt > 0 then
            g.record (GameEvent.poisoned g.turnNumber pid poisonAmt
              (byPlayer := some srcSnap.owner) (cause := dmgCause))
          else g
        g.logMsg s!"{pl.name} gets {poisonAmt} poison counter(s) (infect)" := by
  have hmain := dealDamageToPlayer_infect_gives_poison_no_life_loss g pid n src srcSnap cause pl rep
    hnotPaused hstill hpl hsnapIdem hrep hchoice hnoApp hnoCons hnoConsRedir hnoRedir hnoRedirP hnoSplitRedir hnoPutSrc hnoMill hnoDrawHalf hnoPrev hpos
    (fun cb ob q => by
      have hs := hsnapBatch cb ob q
      dsimp only
      rw [hs, hnoCtrl]
      exact hinf cb ob q)
    hnoInfChoice
  dsimp only at hmain ⊢
  rw [hnoCtrl] at hmain
  rw [hmain]
  apply withBatch_congr_inf
  intro cb ob q
  have hs := hsnapBatch cb ob q
  simp only [hs, hnoCtrl, hsid, Option.orElse_none, Option.map_some]

/-- CR 702.90b / 120.3b,f / 702.15b: When a source has BOTH Infect and Lifelink
(`suppressLifelink = false`, `lifelinkControllerOf = some llCtrl`), dealing positive noncombat
damage to a player BOTH gives poison counters (with zero life loss) AND calls
`Game.gainLife llCtrl rep.amount.toNat`—infect damage still counts as damage dealt for lifelink. -/
theorem dealDamageToPlayer_infect_with_lifelink (g : Game) (pid llCtrl : PlayerId) (n : Int)
    (src : GameObject) (srcSnap : EventObject) (cause : Option EventCause) (pl : Player)
    (rep : DamageReplacementResult)
    (hnotPaused : g.sbaPaused = false)
    (hstill : g.stillInGame pid = true)
    (hpl : g.findPlayer? pid = some pl)
    (hsnapIdem : g.refreshOrKeepDamageSnapshot srcSnap = srcSnap)
    (hrep : g.replaceDamage n (src? := some src) (srcEvent? := some srcSnap)
      (recipientPlayer? := some pid) (unpreventable := true) (cause := cause) = rep)
    (hchoice : rep.choice? = none)
    (hnoApp : rep.applied = #[])
    (hnoCons : rep.consumedPreventions = #[])
    (hnoConsRedir : rep.consumedRedirects = #[])
    (hnoRedir : rep.redirectedTo? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hnoSplitRedir : rep.splitRedirectSpecs = #[])
    (hnoPutSrc : rep.putCountersOnSource = #[])
    (hnoMill : rep.millEachOpponentSpecs = #[])
    (hnoDrawHalf : rep.drawHalfSpecs = #[])
    (hnoPrev : rep.prevented = false)
    (hpos : rep.amount > 0)
    (hinf : ∀ (cb : Option (BatchId × Option EventCause)) (ob : OpenBatchSnapshot) (q : Bool),
      let g0 := { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }
      let srcEvent := g0.refreshOrKeepDamageSnapshot srcSnap
      let dmgCause :=
        g0.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (if (g0.findLiveSourceObject? src.id).isSome then g0.controllerOf src
            else srcEvent.controller).orElse (fun _ => srcEvent.controller))
      let g1 := g0.record (GameEvent.damagedPlayer g0.turnNumber srcEvent pid rep.amount.toNat false
        (cause := dmgCause))
      g1.damageSourceHasInfect (some src) srcEvent = true ∧
      g1.lifelinkControllerOf (some src.id) (some srcEvent) = some llCtrl)
    (hnoInfChoice :
      let dmgCause0 :=
        g.resolveOptionalCause rep.cause (fallbackSrc := srcSnap.id)
          (fallbackCtrl := (if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src
            else srcSnap.controller).orElse (fun _ => srcSnap.controller))
      let counterPutter? := srcSnap.controller.orElse (fun _ => srcSnap.id.map fun _ => srcSnap.owner)
      (if rep.prevented || rep.amount <= 0 || rep.redirectedTo?.isSome ||
          g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay then
        none
      else if g.damageSourceHasInfect (some src) srcSnap || g.damageToPlayerAsInfect pid then
        (g.resolvePlayerCounterReplacements pid .poison rep.amount.toNat counterPutter? dmgCause0 (order := g.replacementOrder)).2.2.1
      else none) = none) :
    let defaultCause :=
      cause.orElse (fun _ =>
        if rep.amount <= 0 then none
        else
          let fbCtrl :=
            (match (g.findObject? src.id).filter GameObject.isOnBattlefield with
             | some liveSrc => g.controllerOf liveSrc
             | none => srcSnap.controller).orElse (fun _ => srcSnap.controller)
          g.currentResolvingContext?.map fun (ctxSrc, ctrl) =>
            .oneShotEffect none (ctxSrc.orElse (fun _ => some src.id)) (ctrl.orElse (fun _ => fbCtrl)))
    g.dealDamageToPlayer pid n (preventable := false) (source := some src)
        (sourceSnap := some srcSnap) (cause := cause) (suppressLifelink := false) =
      g.withBatch defaultCause fun g =>
        let srcEvent := g.refreshOrKeepDamageSnapshot srcSnap
        let dmgCause :=
          g.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
            (fallbackCtrl := (if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src
              else srcEvent.controller).orElse (fun _ => srcEvent.controller))
        let g := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent pid rep.amount.toNat false
          (cause := dmgCause))
        let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
        let (poisonAmt, applied, capApplied) :=
          g.resolvePlayerCounterReplacementsSuppressed pid .poison rep.amount.toNat putter dmgCause (order := g.replacementOrder)
        let g := g.consumeReplacementOrder applied
        let g := if capApplied then g.applyPlayerCounterCapEffect pid .poison dmgCause else g
        let g :=
          if poisonAmt > 0 then
            g.record (GameEvent.poisoned g.turnNumber pid poisonAmt
              (byPlayer := putter) (cause := dmgCause))
          else g
        let g := g.logMsg s!"{pl.name} gets {poisonAmt} poison counter(s) (infect)"
        g.gainLife llCtrl rep.amount.toNat (cause := some dmgCause) := by
  unfold dealDamageToPlayer applyResolvedDamageToPlayer
  dsimp only at hnoInfChoice
  simp only [hnoPrev, hnoRedir, Option.isSome_none, Bool.false_or, Bool.or_false] at hnoInfChoice
  have hne0 : (rep.amount == 0) = false := by
    have : rep.amount ≠ 0 := by omega
    simp [beq_false_of_ne, this]
  have hnotLe0 : ¬(rep.amount ≤ 0) := by omega
  have htoNatNe0 : (rep.amount.toNat == 0) = false := by
    have : rep.amount.toNat ≠ 0 := by omega
    simp [beq_false_of_ne, this]
  simp only [Option.orElse_some, Option.map_some, hsnapIdem, Option.getD_some, Option.bind_some,
    Bool.false_and, Bool.not_false,
    hnotPaused, Bool.false_eq_true, ↓reduceIte, hstill, Bool.not_true, hpl, hrep, hchoice,
    hnoPrev, hnoRedir, hnoRedirP, Option.isSome_none, Bool.false_or, Bool.or_false, hnoInfChoice,
    hnoApp, hnoCons, hnoConsRedir, consumeReplacementOrder, consumeFinitePreventions,
    consumeFiniteRedirects, Array.isEmpty_empty,
    Bool.or_true, hnoSplitRedir, Option.bind_none, Option.filter, hnoPutSrc, hnoMill, hnoDrawHalf,
    applyDrawHalfSpecs_empty, Array.foldl_empty,
    hne0, Option.isSome_some, Bool.and_false, Bool.and_true, decide_eq_true_eq]
  apply withBatch_congr_inf
  intro cb ob q
  rcases hinf cb ob q with ⟨hinf', hll'⟩
  dsimp only at hinf' hll' ⊢
  simp only [hpos, hnotLe0, htoNatNe0, decide_true,
    ↓reduceIte, hinf', Bool.true_or, hll', Bool.false_or, Bool.true_and, Bool.not_true, Bool.false_and,
    Bool.false_eq_true]

/-- CR 615.1 / 702.90b: When preventable noncombat damage to a player from an Infect source is
fully prevented (`rep.prevented = true`, with no protection-special-log or post-prevent riders),
`Game.dealDamageToPlayer` takes the prevention branch and records zero `damagedPlayer`, zero
`poisoned`, and zero `life` events. -/
theorem dealDamageToPlayer_infect_prevented_no_poison (g : Game) (pid : PlayerId) (n : Int)
    (src : GameObject) (srcSnap : EventObject) (cause : Option EventCause) (pl : Player)
    (rep : DamageReplacementResult)
    (hnotPaused : g.sbaPaused = false)
    (hstill : g.stillInGame pid = true)
    (hpl : g.findPlayer? pid = some pl)
    (hsnapIdem : g.refreshOrKeepDamageSnapshot srcSnap = srcSnap)
    (hnotUnprev : g.damageCantBePrevented false (some src) (some srcSnap) = false)
    (hrep : g.replaceDamage n (src? := some src) (srcEvent? := some srcSnap)
      (recipientPlayer? := some pid) (unpreventable := false) (cause := cause) = rep)
    (hchoice : rep.choice? = none)
    (hnoApp : rep.applied = #[])
    (hnoCons : rep.consumedPreventions = #[])
    (hnoConsRedir : rep.consumedRedirects = #[])
    (hnoRedir : rep.redirectedTo? = none)
    (hnoRedirP : rep.redirectedToPlayer? = none := by rfl)
    (hnoSplitRedir : rep.splitRedirectSpecs = #[])
    (hnoPutSrc : rep.putCountersOnSource = #[])
    (hnoMill : rep.millEachOpponentSpecs = #[])
    (hnoDrawHalf : rep.drawHalfSpecs = #[])
    (hnoBack : rep.dealBackSpecs = #[])
    (hnoGain : rep.gainLifeSpecs = #[] := by rfl)
    (hnoTok : rep.createTokenSpecs = #[])
    (hnoRefl : rep.reflexivePreventSpecs = #[])
    (hnoProtAll : g.protectionFromEverything pid = false)
    (hnoProtSt : g.playerProtectedFromStatic pid (some src) = false)
    (hnoProtRule : g.playerProtectedFromRule pid (some src) = false)
    (hprev : rep.prevented = true) :
    let fallbackCtrl :=
      (if (g.findLiveSourceObject? src.id).isSome then g.controllerOf src else srcSnap.controller).orElse
        (fun _ => srcSnap.controller.orElse (fun _ => some pid))
    let g1 := g.recordDamagePrevented srcSnap (.player pid) rep.preventedAmount rep.cause fallbackCtrl
    g.dealDamageToPlayer pid n (preventable := true) (source := some src)
        (sourceSnap := some srcSnap) (cause := cause) (suppressLifelink := true) =
      g1.logMsg "damage from the source is prevented" := by
  unfold dealDamageToPlayer applyResolvedDamageToPlayer
  simp only [Option.orElse_some, Option.map_some, hsnapIdem, hnotUnprev, Bool.not_false,
    Bool.true_and, Bool.not_true, hnotPaused, Bool.false_eq_true, ↓reduceIte, hstill, hpl, hrep,
    hchoice, hnoApp, hnoCons, hnoConsRedir, consumeReplacementOrder, consumeFinitePreventions,
    consumeFiniteRedirects, Array.isEmpty_empty, Bool.or_true, hnoRedir, hnoRedirP, hnoSplitRedir, Option.bind_none, Option.filter,
    hnoPutSrc, hnoMill, hnoDrawHalf, applyDrawHalfSpecs_empty, Array.foldl_empty, hnoProtAll, hnoProtSt,
    hnoProtRule, hprev, Bool.true_or, Option.isSome_some, Bool.and_false, Bool.false_and,
    Bool.false_or, hnoBack, hnoGain, hnoTok, hnoRefl, queuePreventedDamageReflexive, Option.getD_some,
    Option.bind_some]
  rfl

/-- CR 702.90b / 120.3b: Deferred clamped life-loss processing
(`Game.applyDeferredClampedDamageLossSince`, used for *Worship* / *Angel's Grace* simultaneous
damage clamping) explicitly excludes every damage packet whose source has Infect
(`!g.damageSourceHasInfect none pkt.source`), so when every damage packet in `g.events[startIdx:]`
has `KeywordAbility.hasInfect pkt.source.keywords = true`, `applyDeferredClampedDamageLossSince`
returns `g` completely unchanged. -/
theorem applyDeferredClampedDamageLossSince_skips_infect (g : Game) (startIdx : Nat)
    (combat : Bool) (cause : Option EventCause)
    (hallInf : ∀ (i : Nat) (hi : i < g.events.size), startIdx ≤ i →
      ∀ pkts, (g.events[i]'hi).change = .rules (.damage (.dealt pkts)) →
        ∀ pkt ∈ pkts, KeywordAbility.hasInfect pkt.source.keywords = true) :
    g.applyDeferredClampedDamageLossSince startIdx combat cause = g := by
  unfold applyDeferredClampedDamageLossSince
  by_cases hge : startIdx ≥ g.events.size
  · simp only [Id.run, hge, ↓reduceIte]; rfl
  · simp only [Id.run, hge, ↓reduceIte]
    have hinnerGen : ∀ (evCause : Option EventCause) (pkts : Array DamagePacket)
        (hpkts : ∀ pkt ∈ pkts, KeywordAbility.hasInfect pkt.source.keywords = true),
        (forIn pkts (#[] : Array (PlayerId × Nat × Option EventCause))
          (fun pkt (losses : Array (PlayerId × Nat × Option EventCause)) =>
            if pkt.combat == combat && pkt.amount > 0 then
              match pkt.recipient with
              | .player pid =>
                if g.damageReducesLifeToAtLeastOne pid &&
                    !g.playerCantLoseLife pid &&
                    !g.damageSourceHasInfect none pkt.source &&
                    !g.damageToPlayerAsInfect pid then
                  match h : losses.findIdx? (fun (p, _, _) => p == pid) with
                  | some idx =>
                    have hi : idx < losses.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
                    let (_, prevAmt, prevCause?) := losses[idx]'hi
                    pure (ForInStep.yield (losses.set idx (pid, prevAmt + pkt.amount, prevCause?) hi))
                  | none =>
                    pure (ForInStep.yield (losses.push (pid, pkt.amount, evCause)))
                else pure (ForInStep.yield losses)
              | _ => pure (ForInStep.yield losses)
            else pure (ForInStep.yield losses)) : Id (Array (PlayerId × Nat × Option EventCause))) = #[] := by
      intro evCause pkts hpkts
      rw [← Array.forIn_toList]
      suffices ∀ (xs : List DamagePacket),
          (∀ pkt ∈ xs, KeywordAbility.hasInfect pkt.source.keywords = true) →
          (forIn xs (#[] : Array (PlayerId × Nat × Option EventCause))
            (fun pkt (losses : Array (PlayerId × Nat × Option EventCause)) =>
              if pkt.combat == combat && pkt.amount > 0 then
                match pkt.recipient with
                | .player pid =>
                  if g.damageReducesLifeToAtLeastOne pid &&
                      !g.playerCantLoseLife pid &&
                      !g.damageSourceHasInfect none pkt.source &&
                      !g.damageToPlayerAsInfect pid then
                    match h : losses.findIdx? (fun (p, _, _) => p == pid) with
                    | some idx =>
                      have hi : idx < losses.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
                      let (_, prevAmt, prevCause?) := losses[idx]'hi
                      pure (ForInStep.yield (losses.set idx (pid, prevAmt + pkt.amount, prevCause?) hi))
                    | none =>
                      pure (ForInStep.yield (losses.push (pid, pkt.amount, evCause)))
                  else pure (ForInStep.yield losses)
                | _ => pure (ForInStep.yield losses)
              else pure (ForInStep.yield losses)) : Id (Array (PlayerId × Nat × Option EventCause))) = #[] from
        this pkts.toList (fun pkt hp => hpkts pkt (Array.mem_toList_iff.mp hp))
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons pkt rest ih =>
        intro hxs
        have hpkt := hxs pkt (List.mem_cons_self ..)
        have hinfPkt : g.damageSourceHasInfect none pkt.source = true := by
          rw [damageSourceHasInfect_none_src]; exact hpkt
        simp only [List.forIn_cons, hinfPkt, Bool.not_true, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        have hstep :
            (if pkt.combat == combat && pkt.amount > 0 then
              match pkt.recipient with
              | .player _ => (pure (ForInStep.yield (#[] : Array (PlayerId × Nat × Option EventCause))) :
                  Id (ForInStep (Array (PlayerId × Nat × Option EventCause))))
              | _ => pure (ForInStep.yield #[])
            else pure (ForInStep.yield #[])) = pure (ForInStep.yield #[]) := by
          split
          · cases pkt.recipient <;> rfl
          · rfl
        rw [hstep]
        exact ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
    let stepFn : Nat → Array (PlayerId × Nat × Option EventCause) →
        Id (ForInStep (Array (PlayerId × Nat × Option EventCause))) :=
      fun i losses => do
        let mut losses := losses
        if let some ev := g.events[i]? then
          if let .rules (.damage (.dealt pkts)) := ev.change then
            for pkt in pkts do
              if pkt.combat == combat && pkt.amount > 0 then
                if let .player pid := pkt.recipient then
                  if g.damageReducesLifeToAtLeastOne pid &&
                      !g.playerCantLoseLife pid &&
                      !g.damageSourceHasInfect none pkt.source &&
                      !g.damageToPlayerAsInfect pid then
                    let cur := losses
                    match h : cur.findIdx? (fun (p, _, _) => p == pid) with
                    | some idx =>
                      have hi : idx < cur.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
                      let (_, prevAmt, prevCause?) := cur[idx]'hi
                      losses := cur.set idx (pid, prevAmt + pkt.amount, prevCause?) hi
                    | none =>
                      losses := cur.push (pid, pkt.amount, ev.cause?)
        pure (ForInStep.yield losses)
    have hstepEmpty : ∀ (i : Nat), startIdx ≤ i → stepFn i #[] = pure (ForInStep.yield #[]) := by
      intro i hi
      dsimp only [stepFn]
      cases hget : g.events[i]? with
      | none => rfl
      | some ev =>
        have hlt : i < g.events.size :=
          match Nat.lt_or_ge i g.events.size with
          | .inl h => h
          | .inr h => by rw [Array.getElem?_eq_none h] at hget; cases hget
        have hevEq : ev = g.events[i]'hlt := Option.some.inj (hget.symm.trans (Array.getElem?_eq_getElem hlt))
        cases hch : ev.change with
        | rules re =>
          cases re with
          | damage de =>
            cases de with
            | dealt pkts =>
              have hpkts : ∀ pkt ∈ pkts, KeywordAbility.hasInfect pkt.source.keywords = true :=
                hallInf i hlt hi pkts (hevEq ▸ hch)
              simp only [hch]
              have h1 := hinnerGen ev.cause? pkts hpkts
              change (do let __s ← _; pure (ForInStep.yield __s)) = pure (ForInStep.yield #[])
              rw [h1]; rfl
            | _ => simp only [hch]
          | _ => simp only [hch]
        | _ => simp only [hch]
    have hforList : ∀ (xs : List Nat), (∀ i ∈ xs, startIdx ≤ i) →
        (forIn xs (#[] : Array (PlayerId × Nat × Option EventCause)) stepFn :
          Id (Array (PlayerId × Nat × Option EventCause))) = #[] := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons i rest ih =>
        intro hxs
        simp only [List.forIn_cons]
        rw [hstepEmpty i (hxs i (List.mem_cons_self ..))]
        exact ih (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
    have hlosses :
        (forIn [startIdx : g.events.size] (#[] : Array (PlayerId × Nat × Option EventCause)) stepFn :
          Id (Array (PlayerId × Nat × Option EventCause))) = #[] := by
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      exact hforList _ (fun i hi => by
        rcases List.mem_range'.mp hi with ⟨k, _, rfl⟩
        exact Nat.le_add_right startIdx _)
    change
      let losses := (forIn [startIdx : g.events.size] (#[] : Array (PlayerId × Nat × Option EventCause)) stepFn :
        Id (Array (PlayerId × Nat × Option EventCause)))
      (if losses.isEmpty then g else _) = g
    rw [hlosses]
    rfl

/-! ### 9. CR 702.90b–c / CR 104.3d / CR 120.3b,d–e / CR 120.6 / CR 122.1a,f / CR 514.2 / CR 613.4c–d / CR 702.2b / CR 702.12b / CR 704.5c,f,g,h,q / CR 704.6b / CR 810.8a,d / CR 810.10 — State Reducers, Layer 7c–7d P/T, Cleanup Persistence, Team Poison & SBAs -/

private theorem setCounterEventIdx_status_inf (o : GameObject) (k : CounterKind) (idx : Nat) :
    (o.setCounterEventIdx k idx).status = o.status := by
  unfold GameObject.setCounterEventIdx
  split <;> rfl

private theorem findEventObjectIdx?_lt_inf (g : Game) (id? : Option ObjectId) (i : Nat)
    (h : findEventObjectIdx? g id? = some i) : i < g.objects.size :=
  g.option_bind_findObjectIdx?_lt id? i h

/-- CR 122.1a / 120.3d / 702.90c: Applying `applyPermanentCounterEvent` for
`(.object eo, .minusOneMinusOne, .put n)` when `findEventObjectIdx? g eo.id = some i` increases
`status.minusOneMinusOne` at index `i` by exact `n`, leaves `status.damage` strictly unchanged,
preserves every other counter kind `k ≠ .minusOneMinusOne`, preserves `objects.size`, `players`,
`activeEffects`, and leaves every other object `j ≠ i` unchanged. -/
theorem applyPermanentCounterEvent_put_minusOneMinusOne_infect (g : Game) (eo : EventObject)
    (n : Nat) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := applyPermanentCounterEvent g (.object eo) .minusOneMinusOne (.put n) evIdx?
    have hi : i < g.objects.size := findEventObjectIdx?_lt_inf g eo.id i hfind
    g'.objects.size = g.objects.size ∧
    g'.players = g.players ∧
    g'.activeEffects = g.activeEffects ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.minusOneMinusOne = (g.objects[i]'hi).status.minusOneMinusOne + n ∧
      (g'.objects[i]'hi').status.damage = (g.objects[i]'hi).status.damage ∧
      (∀ k : CounterKind, k ≠ .minusOneMinusOne →
        (g'.objects[i]'hi').status.counterCount k = (g.objects[i]'hi).status.counterCount k) ∧
      (∀ (j : Nat) (hj : j < g.objects.size) (hj' : j < g'.objects.size),
        j ≠ i → g'.objects[j]'hj' = g.objects[j]'hj) := by
  have hi : i < g.objects.size := findEventObjectIdx?_lt_inf g eo.id i hfind
  unfold applyPermanentCounterEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    dsimp only
    refine ⟨by simp [Game.setObjectAt], rfl, rfl, by simp [Game.setObjectAt, hi], ?_, ?_, ?_, ?_⟩
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none =>
        simp [Status.minusOneMinusOne, Status.applyCounterDelta, CounterBag.add_count]
      | some idx =>
        dsimp only
        split <;>
          simp [setCounterEventIdx_status_inf, Status.minusOneMinusOne, Status.applyCounterDelta,
            CounterBag.add_count]
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none => rfl
      | some idx =>
        dsimp only
        split <;> simp [setCounterEventIdx_status_inf, Status.applyCounterDelta]
    · intro k hk
      simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none =>
        simp [Status.counterCount, Status.applyCounterDelta, CounterBag.add_count, hk]
      | some idx =>
        dsimp only
        split <;>
          simp [setCounterEventIdx_status_inf, Status.counterCount, Status.applyCounterDelta,
            CounterBag.add_count, hk]
    · intro j hj hj' hne
      simp only [Game.setObjectAt]
      exact Array.getElem_set_ne hi hj (Ne.symm hne)
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

private theorem setObjectAt_findObjectIdx?_inf (g : Game) (i : Nat) (o : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (id : ObjectId) :
    (g.setObjectAt i o hi hid hzone).findObjectIdx? id = g.findObjectIdx? id := by
  refine Game.findObjectIdx?_eq_of_sameObjIds (g1 := g.setObjectAt i o hi hid hzone) (g2 := g)
    (by simp [Game.setObjectAt]) ?_ rfl rfl rfl id
  intro k hk
  simp only [Game.setObjectAt, Array.size_set] at hk
  simp only [Game.setObjectAt, Array.getElem_set]
  split
  · rename_i heq; subst heq; exact hid.symm
  · rfl

private theorem applyPermanentCounterEvent_put_findEventObjectIdx?_inf (g : Game)
    (eo : EventObject) (k : CounterKind) (n : Nat) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    findEventObjectIdx? (applyPermanentCounterEvent g (.object eo) k (.put n) evIdx?) eo.id =
      some i := by
  cases heoid : eo.id with
  | none => simp [findEventObjectIdx?, heoid] at hfind
  | some oid =>
    have hidx : g.findObjectIdx? oid = some i := by
      simpa [findEventObjectIdx?, heoid] using hfind
    unfold applyPermanentCounterEvent
    dsimp only
    split
    next i' h' =>
      have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
      subst heq
      simp only [findEventObjectIdx?, Option.bind_some]
      rw [setObjectAt_findObjectIdx?_inf]
      exact hidx
    next h' => exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 120.3d / 702.90c: Sequential infect creature-damage events placing `ns : List Nat`
`-1 / -1` counters on the same creature at index `i` accumulate additively to exact `ns.sum`
`-1 / -1` counters while leaving `status.damage` strictly unchanged. -/
theorem applyPermanentCounterEvent_put_minusOneMinusOne_foldl_infect (ns : List Nat) (g : Game)
    (eo : EventObject) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := ns.foldl (fun acc n =>
      applyPermanentCounterEvent acc (.object eo) .minusOneMinusOne (.put n) evIdx?) g
    have hi : i < g.objects.size := findEventObjectIdx?_lt_inf g eo.id i hfind
    findEventObjectIdx? g' eo.id = some i ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.minusOneMinusOne =
        (g.objects[i]'hi).status.minusOneMinusOne + ns.sum ∧
      (g'.objects[i]'hi').status.damage = (g.objects[i]'hi).status.damage := by
  induction ns generalizing g with
  | nil =>
    exact ⟨hfind, findEventObjectIdx?_lt_inf g eo.id i hfind, by simp, rfl⟩
  | cons n rest ih =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt_inf g eo.id i hfind
    let g1 := applyPermanentCounterEvent g (.object eo) .minusOneMinusOne (.put n) evIdx?
    have hstep := applyPermanentCounterEvent_put_minusOneMinusOne_infect g eo n evIdx? i hfind
    have hfind1 : findEventObjectIdx? g1 eo.id = some i :=
      applyPermanentCounterEvent_put_findEventObjectIdx?_inf g eo .minusOneMinusOne n evIdx? i hfind
    rcases ih g1 hfind1 with ⟨hfind2, hi2, hminus2, hdmg2⟩
    rcases hstep with ⟨_, _, _, hi1, hminus1, hdmg1, _, _⟩
    refine ⟨hfind2, hi2, ?_, ?_⟩
    · simp only [List.foldl_cons, List.sum_cons]
      rw [hminus2, hminus1]
      omega
    · simp only [List.foldl_cons]
      exact hdmg2.trans hdmg1

/-- CR 120.3e (contrast with CR 702.90c / 120.3d): Normal marked damage
(`applyDamageEvent g (.marked oid amt)`) increases `status.damage` by exact `(amt : Int)` while
leaving `status.minusOneMinusOne` (and all counters) untouched. -/
theorem applyDamageEvent_marked_preserves_minusOneMinusOne_infect (g : Game) (oid : ObjectId)
    (amt : Nat) (i : Nat) (hfind : g.findObjectIdx? oid = some i) :
    let g' := applyDamageEvent g (.marked oid amt)
    have hi : i < g.objects.size := g.findObjectIdx?_lt oid i hfind
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.damage = (g.objects[i]'hi).status.damage + (amt : Int) ∧
      (g'.objects[i]'hi').status.minusOneMinusOne = (g.objects[i]'hi).status.minusOneMinusOne ∧
      (g'.objects[i]'hi').status.counters = (g.objects[i]'hi).status.counters := by
  have hi : i < g.objects.size := g.findObjectIdx?_lt oid i hfind
  unfold applyDamageEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    refine ⟨by simp [Game.setObjectAt, hi], ?_, ?_, ?_⟩ <;>
      simp [Game.setObjectAt, Status.minusOneMinusOne]
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 702.2b / 704.5h: Recording `GameEvent.damaged` (`DamageEvent.dealt`) with `amt > 0` and
deathtouch on `srcEo` inside an open batch sets `deathtouchDealtSinceLastSba oid = true` (leaving
`objects` unchanged; paired with `applyMarkedDamage_infect_creature_eq` under CR 702.90c / 120.3d,
where infect creature damage records `GameEvent.damaged` and `-1 / -1` counters without
`GameEvent.damageMarked`). -/
theorem infect_and_deathtouch_sets_deathtouchDealtSinceLastSba (g : Game) (batchId : BatchId)
    (turn : Nat) (srcEo oSnap : EventObject) (oid : ObjectId) (amt : Nat) (combat : Bool)
    (dmgCause : EventCause)
    (hid : oSnap.id = some oid)
    (hpos : amt > 0)
    (hdt : KeywordAbility.hasDeathtouch srcEo.keywords = true)
    (_hinfect : KeywordAbility.hasInfect srcEo.keywords = true) :
    let g1 := (g.applySingleRulesEventInBatch batchId
      (GameEvent.damaged turn srcEo oSnap amt combat (cause := dmgCause))).1
    g1.deathtouchDealtSinceLastSba oid = true ∧ g1.objects = g.objects := by
  have hres := applySingleRulesEventInBatch_damaged_objects_inf g batchId turn srcEo oSnap amt combat dmgCause
  rcases hres with ⟨hobjs, _, _, _, _, _, _, _, hevs, hch⟩
  let res := g.applySingleRulesEventInBatch batchId
    (GameEvent.damaged turn srcEo oSnap amt combat (cause := dmgCause))
  let pkt : DamagePacket :=
    { source := srcEo, recipient := .permanent oSnap, amount := amt, combat := combat }
  exact ⟨deathtouchDealtSinceLastSba_of_last_dealt_pos res.1 oid g.events res.2 #[pkt] pkt oSnap
    hevs hch (by simp [pkt]) hpos hdt rfl hid, hobjs⟩

/-- CR 702.90c / CR 122.1a / CR 613.4c–d: `-1 / -1` counters placed by Infect subtract
`(o.status.minusOneMinusOne : Int)` from BOTH power and toughness in Layer 7c BEFORE any
Layer 7d P/T-switching effect (`snapshotPT`, `power`, `toughness`). -/
theorem snapshotPT_infect_layer7c_7d (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hnoOffBfPt : o.isOnBattlefield = true ∨ o.printed.staticAbilities = #[])
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0) ∧ src.printed.isRoomCard = false)
    (honly : ∀ p ∈ g.activeEffects, TriggerCombatShared.isEotObjectPtOrSwitchEffect p.2 = true) :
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
    g.toughness o = (if switchCnt % 2 == 1 then preP else preT) :=
  TriggerCombatShared.snapshotPT_eotObjectPtOrSwitch_layer7c_7d g o hnotLki hfaceUp hnoCopy
    hnoPtSet hnoGrantStat hnoCda hnotRoom hnoOffBfPt hnoBfStatic honly

private def clearDamageOneStep_inf (acc : Game) (id : ObjectId) : Game :=
  match h : acc.findObjectIdx? id with
  | some i =>
    have hi : i < acc.objects.size := acc.findObjectIdx?_lt id i h
    let o := acc.objects[i]
    acc.setObjectAt i { o with status := { o.status with damage := 0 } } hi rfl rfl
  | none => acc

private theorem clearDamageOneStep_preserves_counters_inf (acc : Game) (id : ObjectId)
    (j : Nat) (hj : j < acc.objects.size) :
    let acc1 := clearDamageOneStep_inf acc id
    ∃ hj1 : j < acc1.objects.size,
      (acc1.objects[j]'hj1).status.minusOneMinusOne = (acc.objects[j]'hj).status.minusOneMinusOne ∧
      (acc1.objects[j]'hj1).status.counters = (acc.objects[j]'hj).status.counters := by
  unfold clearDamageOneStep_inf
  dsimp only
  split
  next i h =>
    have hi : i < acc.objects.size := acc.findObjectIdx?_lt id i h
    let o := acc.objects[i]'hi
    let acc1 := acc.setObjectAt i { o with status := { o.status with damage := 0 } } hi rfl rfl
    have hj1 : j < acc1.objects.size := by simp [acc1, Game.setObjectAt, hj]
    refine ⟨hj1, ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji
        simp [Game.setObjectAt, Status.minusOneMinusOne]
      · simp [Game.setObjectAt, Array.getElem_set_ne hi hj (Ne.symm hji)]
    · by_cases hji : j = i
      · subst hji
        simp [Game.setObjectAt]
      · simp [Game.setObjectAt, Array.getElem_set_ne hi hj (Ne.symm hji)]
  next =>
    exact ⟨hj, rfl, rfl⟩

/-- CR 702.90c / CR 120.6 / CR 514.2: Clearing marked damage at the cleanup step
(`applyDamageEvent g (.markedCleared oids)`) resets `status.damage` to `0` while preserving every
`-1 / -1` counter placed by Infect on every object (infect creature damage persists permanently as
`-1 / -1` counters across turns). -/
theorem applyDamageEvent_markedCleared_preserves_minusOneMinusOne_infect (g : Game)
    (oids : Array ObjectId) (j : Nat) (hj : j < g.objects.size) :
    let g' := applyDamageEvent g (.markedCleared oids)
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.minusOneMinusOne = (g.objects[j]'hj).status.minusOneMinusOne ∧
      (g'.objects[j]'hj').status.counters = (g.objects[j]'hj).status.counters := by
  unfold applyDamageEvent
  dsimp only
  rw [← Array.foldl_toList]
  change
    let g' := oids.toList.foldl clearDamageOneStep_inf g
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.minusOneMinusOne = (g.objects[j]'hj).status.minusOneMinusOne ∧
      (g'.objects[j]'hj').status.counters = (g.objects[j]'hj).status.counters
  suffices ∀ (xs : List ObjectId) (acc : Game) (hjAcc : j < acc.objects.size),
      let acc' := xs.foldl clearDamageOneStep_inf acc
      ∃ hj' : j < acc'.objects.size,
        (acc'.objects[j]'hj').status.minusOneMinusOne = (acc.objects[j]'hjAcc).status.minusOneMinusOne ∧
        (acc'.objects[j]'hj').status.counters = (acc.objects[j]'hjAcc).status.counters by
    exact this oids.toList g hj
  intro xs
  induction xs with
  | nil =>
    intro acc hjAcc
    exact ⟨hjAcc, rfl, rfl⟩
  | cons oid rest ih =>
    intro acc hjAcc
    simp only [List.foldl_cons]
    rcases clearDamageOneStep_preserves_counters_inf acc oid j hjAcc with ⟨hj1, hm1, hc1⟩
    rcases ih (clearDamageOneStep_inf acc oid) hj1 with ⟨hj2, hm2, hc2⟩
    exact ⟨hj2, hm2.trans hm1, hc2.trans hc1⟩

/-- CR 514.2 / CR 702.90c: Expiring continuous effects at cleanup does not touch `g.objects`, so
`-1 / -1` counters placed by Infect persist across turns. -/
theorem applyContinuousEffectEvent_expired_preserves_objects_infect (g : Game) (eid : EffectId) :
    (g.applyContinuousEffectEvent (.expired eid)).objects = g.objects := by
  unfold applyContinuousEffectEvent
  dsimp only
  split <;> rfl

/-- CR 702.90c / CR 702.12b / CR 704.5f: When `-1 / -1` counters placed by Infect reduce a
battlefield creature's toughness to `0` or less (`g.toughness o ≤ 0`), `SbaCreatureVictimsSpec`
schedules `o` for `sba = .zeroOrLessToughness` with `verb = some .put` (NOT destruction)—so even
an Indestructible creature (`g.hasIndestructible o = true`) is put into its owner's graveyard. -/
theorem SbaCreatureVictimsSpec.infect_zero_toughness_bypasses_indestructible {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (hcr : g.isCreature o = true) (htle : g.toughness o ≤ 0)
    (_hind : g.hasIndestructible o = true) :
    ∃ m ∈ victims,
      m.objectId = o.id ∧ m.sba = .zeroOrLessToughness ∧ m.verb = some .put :=
  hspec.zeroToughness_included o hbf hcr htle

/-- CR 702.90c / CR 704.5f–h (under `Game.DistinctObjectIds`): When Infect places `-1 / -1`
counters without marking damage (`o.status.damage = 0`), leaving the creature with positive
toughness (`0 < g.toughness o`) and no deathtouch damage (`g.deathtouchDealtSinceLastSba o.id = false`),
neither CR 704.5f nor CR 704.5g nor CR 704.5h schedules `o` in SBA `victims`. -/
theorem SbaCreatureVictimsSpec.infect_surviving_zero_damage_not_victim {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (hdist : DistinctObjectIds g.objects)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (htpos : 0 < g.toughness o)
    (hzeroDmg : o.status.damage = 0)
    (hnoDt : g.deathtouchDealtSinceLastSba o.id = false)
    (hbfSub : ∀ x ∈ g.battlefield, x ∈ g.objects) :
    ∀ m ∈ victims, m.objectId ≠ o.id :=
  hspec.not_mem_of_no_deathtouch_and_nonlethal hdist o hbf htpos (by omega) hnoDt hbfSub

/-- CR 704.5q / CR 122.1a / CR 702.90c: Pairwise CR 704.5q annihilation removes
`k = Nat.min s.plusOnePlusOne s.minusOneMinusOne` of both `.plusOnePlusOne` and `.minusOneMinusOne`
counters from `s`, leaving at least one count at `0`, preserving the exact net Layer-7c P/T offset
`(plus : Int) - (minus : Int)`, preserving `s.damage`, and preserving every other counter kind. -/
theorem status_counterAnnihilation_704_5q_infect (s : Status) :
    let k := Nat.min s.plusOnePlusOne s.minusOneMinusOne
    let s' := (s.applyCounterDelta .plusOnePlusOne (.removed k)).applyCounterDelta
      .minusOneMinusOne (.removed k)
    s'.plusOnePlusOne = s.plusOnePlusOne - k ∧
    s'.minusOneMinusOne = s.minusOneMinusOne - k ∧
    (s'.plusOnePlusOne = 0 ∨ s'.minusOneMinusOne = 0) ∧
    (s'.plusOnePlusOne : Int) - (s'.minusOneMinusOne : Int) =
      (s.plusOnePlusOne : Int) - (s.minusOneMinusOne : Int) ∧
    s'.damage = s.damage ∧
    (∀ ck : CounterKind, ck ≠ .plusOnePlusOne → ck ≠ .minusOneMinusOne →
      s'.counterCount ck = s.counterCount ck) := by
  intro k s'
  have hne : CounterKind.plusOnePlusOne ≠ CounterKind.minusOneMinusOne := by decide
  have hplus : s'.plusOnePlusOne = s.plusOnePlusOne - k := by
    dsimp only [s', Status.plusOnePlusOne, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [hne, ↓reduceIte]
    rw [CounterBag.sub_count]
    simp
  have hminus : s'.minusOneMinusOne = s.minusOneMinusOne - k := by
    dsimp only [s', Status.minusOneMinusOne, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [↓reduceIte]
    rw [CounterBag.sub_count]
    simp [Ne.symm hne]
  refine ⟨hplus, hminus, ?_, ?_, rfl, ?_⟩
  · rw [hplus, hminus]
    by_cases hle : s.plusOnePlusOne ≤ s.minusOneMinusOne
    · left
      have hk : k = s.plusOnePlusOne := Nat.min_eq_left hle
      rw [hk, Nat.sub_self]
    · right
      have hk : k = s.minusOneMinusOne := Nat.min_eq_right (Nat.le_of_not_le hle)
      rw [hk, Nat.sub_self]
  · rw [hplus, hminus]
    by_cases hle : s.plusOnePlusOne ≤ s.minusOneMinusOne
    · have hk : k = s.plusOnePlusOne := Nat.min_eq_left hle
      rw [hk]; omega
    · have hk : k = s.minusOneMinusOne := Nat.min_eq_right (Nat.le_of_not_le hle)
      rw [hk]; omega
  · intro ck h1 h2
    dsimp only [s', Status.counterCount, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [h2, ↓reduceIte]
    rw [CounterBag.sub_count]
    simp only [h1, ↓reduceIte]

/-! ### 10. CR 702.90b / CR 104.3d / CR 120.3b / CR 122.1f / CR 704.5c / CR 704.6b / CR 810.8a,d / CR 810.10 — Poison Counter Reducers, Team Poison & Poison-Loss SBAs -/

private theorem find?_filter_ne_poison_inf (xs : List (CounterKind × Nat)) :
    (xs.filter (fun p => p.1 != CounterKind.poison)).find? (fun p => p.1 == CounterKind.poison) =
      none := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons]
    cases hne : (p.1 != CounterKind.poison) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih
    | true =>
      simp only [↓reduceIte, List.find?_cons]
      have heqFalse : (p.1 == CounterKind.poison) = false := by
        cases h1 : (p.1 == CounterKind.poison) <;> simp_all [bne]
      rw [heqFalse]
      exact ih

private theorem find?_append_none_inf {α : Type} (xs ys : List α) (p : α → Bool)
    (h : xs.find? p = none) :
    (xs ++ ys).find? p = ys.find? p := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.find?_cons] at h
    cases hx : p x with
    | true => simp [hx] at h
    | false =>
      rw [hx] at h
      simp only [List.cons_append, List.find?_cons, hx]
      exact ih h

/-- CR 702.90b / 122.1f: Setting a player's `.poison` counter count via `Player.setCounter`
yields exact `pl.poison = count`. -/
theorem Player.poison_setCounter_poison_infect (pl : Player) (count : Nat) :
    (pl.setCounter .poison count).poison = count := by
  unfold Player.poison Player.counterCount Player.setCounter
  dsimp only
  cases count with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [← Array.find?_toList, Array.toList_filter, find?_filter_ne_poison_inf]
  | succ k =>
    have hne : (Nat.succ k == 0) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.find?_toList, Array.toList_push, Array.toList_filter,
      find?_append_none_inf _ _ _ (find?_filter_ne_poison_inf pl.counters.toList)]
    rfl

/-- CR 702.90b / 120.3b / 122.1f: Applying `Game.applyChange` on
`(GameEvent.poisoned turn p n byPlayer cause).change` reduces directly to
`applyPermanentCounterEvent (.player p) .poison (.put n)`. -/
theorem applyChange_poisoned_eq_infect (g : Game) (turn : Nat) (p : PlayerId) (n : Nat)
    (byPlayer : Option PlayerId) (cause : EventCause) (evIdx? : Option Nat) :
    g.applyChange (GameEvent.poisoned turn p n byPlayer cause).change evIdx? =
      g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx? := rfl

/-- CR 702.90b / 120.3b / 122.1f: Applying `applyPermanentCounterEvent` for `.player p` `.poison`
`(.put n)` with `hp : p.idx < g.players.size` adds exact `n` poison counters to player `p`,
preserves `g.players.size`, leaves every other player's poison count unchanged, leaves EVERY
player's `life` strictly unchanged, and preserves every player's `id`, `lost`, `leftTheGame`, and
`teammate`. -/
theorem applyPermanentCounterEvent_player_poison_put_infect (g : Game) (p : PlayerId) (n : Nat)
    (evIdx? : Option Nat) (hp : p.idx < g.players.size) :
    let g' := g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?
    g'.players.size = g.players.size ∧
    (g'.players[p.idx]'(by simp [g', applyPermanentCounterEvent, hp])).poison =
      (g.players[p.idx]'hp).poison + n ∧
    (∀ (j : Nat) (hj : j < g.players.size), j ≠ p.idx →
      (g'.players[j]'(by simp [g', applyPermanentCounterEvent, hp, hj])).poison =
        (g.players[j]'hj).poison) ∧
    (∀ (j : Nat) (hj : j < g.players.size),
      (g'.players[j]'(by simp [g', applyPermanentCounterEvent, hp, hj])).life =
        (g.players[j]'hj).life ∧
      (g'.players[j]'(by simp [g', applyPermanentCounterEvent, hp, hj])).id =
        (g.players[j]'hj).id ∧
      (g'.players[j]'(by simp [g', applyPermanentCounterEvent, hp, hj])).lost =
        (g.players[j]'hj).lost ∧
      (g'.players[j]'(by simp [g', applyPermanentCounterEvent, hp, hj])).leftTheGame =
        (g.players[j]'hj).leftTheGame ∧
      (g'.players[j]'(by simp [g', applyPermanentCounterEvent, hp, hj])).teammate =
        (g.players[j]'hj).teammate) := by
  intro g'
  have hdef : g' = { g with
      players := g.players.set p.idx
        ((g.players[p.idx]'hp).setCounter .poison ((g.players[p.idx]'hp).poison + n)) hp } := by
    unfold g' applyPermanentCounterEvent
    simp [hp, Player.poison]
  refine ⟨by simp [hdef], ?_, ?_, ?_⟩
  · simp only [hdef, Array.getElem_set_self]
    exact Player.poison_setCounter_poison_infect _ _
  · intro j hj hne
    simp only [hdef]
    rw [Array.getElem_set_ne]
    omega
  · intro j hj
    by_cases hjeq : j = p.idx
    · subst hjeq
      simp only [hdef, Array.getElem_set_self]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hdef]
      have hne' : p.idx ≠ j := Ne.symm hjeq
      have heq : (g.players.set p.idx
          ((g.players[p.idx]'hp).setCounter .poison ((g.players[p.idx]'hp).poison + n)) hp)[j]'(by simp [hj]) =
          g.players[j]'hj := Array.getElem_set_ne hp hj hne'
      rw [heq]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.90b / 120.3b: Sequential infect player-damage events giving `ns : List Nat` poison
counters to player `p` accumulate `ns.sum` total poison counters on `p`, while preserving
`players.size`, every other player's poison count, and every player's life total. -/
theorem applyPermanentCounterEvent_player_poison_foldl_multi_infect (g : Game) (p : PlayerId)
    (ns : List Nat) (hp : p.idx < g.players.size) :
    let g' := ns.foldl (fun acc n => acc.applyPermanentCounterEvent (.player p) .poison (.put n) none) g
    ∃ hsz : g'.players.size = g.players.size,
      (g'.players[p.idx]'(hsz ▸ hp)).poison = (g.players[p.idx]'hp).poison + ns.sum ∧
      (∀ (j : Nat) (hj : j < g.players.size), j ≠ p.idx →
        (g'.players[j]'(hsz ▸ hj)).poison = (g.players[j]'hj).poison) ∧
      (∀ (j : Nat) (hj : j < g.players.size),
        (g'.players[j]'(hsz ▸ hj)).life = (g.players[j]'hj).life) := by
  induction ns generalizing g with
  | nil =>
    exact ⟨rfl, by simp, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons n rest ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have h1 := applyPermanentCounterEvent_player_poison_put_infect g p n none hp
    dsimp only at h1
    let g1 := g.applyPermanentCounterEvent (.player p) .poison (.put n) none
    have hp1 : p.idx < g1.players.size := h1.1.symm ▸ hp
    rcases ih g1 hp1 with ⟨hsz2, hpo2, hoth2, hlife2⟩
    refine ⟨hsz2.trans h1.1, ?_, ?_, ?_⟩
    · rw [hpo2, h1.2.1]
      omega
    · intro j hj hne
      have hj1 : j < g1.players.size := h1.1.symm ▸ hj
      rw [hoth2 j hj1 hne, h1.2.2.1 j hj hne]
    · intro j hj
      have hj1 : j < g1.players.size := h1.1.symm ▸ hj
      rw [hlife2 j hj1, (h1.2.2.2 j hj).1]

/-- CR 810.10 / CR 702.90b: Putting `n` poison counters on player `p` preserves `teamMembers q` for
every player `q`. -/
theorem teamMembers_applyPermanentCounterEvent_poison_put_infect (g : Game) (p q : PlayerId)
    (n : Nat) (evIdx? : Option Nat) (hp : p.idx < g.players.size) :
    (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).teamMembers q =
      g.teamMembers q := by
  have h := applyPermanentCounterEvent_player_poison_put_infect g p n evIdx? hp
  dsimp only at h
  exact TriggerCombatShared.teamMembers_eq_of_same_teammates _ g q h.1
    (fun i hi => (h.2.2.2 i (h.1 ▸ hi)).2.1)
    (fun i hi => (h.2.2.2 i (h.1 ▸ hi)).2.2.2.2)

/-- CR 104.3d / CR 702.90b / CR 704.5c: In solo/FFA (`g.teamMembers p = #[p]`), giving player `p`
`n` poison counters from Infect increases `g.teamPoison p` by exact `n`. -/
theorem teamPoison_after_poison_put_solo_infect (g : Game) (p : PlayerId) (n : Nat)
    (evIdx? : Option Nat) (hp : p.idx < g.players.size)
    (htm : g.teamMembers p = #[p]) :
    (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).teamPoison p =
      g.teamPoison p + n := by
  have h := applyPermanentCounterEvent_player_poison_put_infect g p n evIdx? hp
  have htm' : (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).teamMembers p = #[p] := by
    rw [teamMembers_applyPermanentCounterEvent_poison_put_infect g p p n evIdx? hp, htm]
  have hp' : p.idx < (g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?).players.size :=
    h.1.symm ▸ hp
  unfold teamPoison
  rw [htm', htm, ← Array.foldl_toList, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, hp', hp, ↓reduceDIte, Nat.zero_add]
  exact h.2.1

/-- CR 702.90b / CR 810.10: In Two-Headed Giant (`g.teamMembers p = #[p, mate]` with
`p.idx ≠ mate.idx`), giving player `p` `n` poison counters from Infect increases `g.teamPoison p` by
exact `n` while leaving `mate.poison` unchanged. -/
theorem teamPoison_after_poison_put_2hg_infect (g : Game) (p mate : PlayerId) (n : Nat)
    (evIdx? : Option Nat) (hp : p.idx < g.players.size) (hm : mate.idx < g.players.size)
    (hne : mate.idx ≠ p.idx) (htm : g.teamMembers p = #[p, mate]) :
    let g' := g.applyPermanentCounterEvent (.player p) .poison (.put n) evIdx?
    g'.teamPoison p = g.teamPoison p + n ∧
    (g'.players[mate.idx]'(by simp [g', applyPermanentCounterEvent, hp, hm])).poison =
      (g.players[mate.idx]'hm).poison := by
  intro g'
  have h := applyPermanentCounterEvent_player_poison_put_infect g p n evIdx? hp
  dsimp only at h
  have htm' : g'.teamMembers p = #[p, mate] := by
    rw [teamMembers_applyPermanentCounterEvent_poison_put_infect g p p n evIdx? hp, htm]
  have hp' : p.idx < g'.players.size := h.1.symm ▸ hp
  have hm' : mate.idx < g'.players.size := h.1.symm ▸ hm
  have hpoP : (g'.players[p.idx]'hp').poison = (g.players[p.idx]'hp).poison + n := h.2.1
  have hpoM : (g'.players[mate.idx]'hm').poison = (g.players[mate.idx]'hm).poison :=
    h.2.2.1 mate.idx hm hne
  refine ⟨?_, hpoM⟩
  unfold teamPoison
  rw [htm', htm, ← Array.foldl_toList, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, hp', hm', hp, hm, ↓reduceDIte, Nat.zero_add,
    hpoP, hpoM]
  omega

private theorem syncBattlefieldControlChangesStep_preserves_fields_inf (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (gOut : Game) (o' : GameObject) :
    let g' := syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o'
    g'.turnNumber = gOut.turnNumber ∧
    g'.currentBatch = gOut.currentBatch ∧
    g'.players = gOut.players ∧
    g'.events = gOut.events := by
  intro g'
  dsimp only [g']
  unfold syncBattlefieldControlChangesStep
  extract_lets res sick' cc' echo' echoIdx'
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem syncBattlefieldControlChanges_preserves_fields_inf (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat) :
    let g' := syncBattlefieldControlChanges g2 c preBf evIdx?
    g'.turnNumber = g2.turnNumber ∧
    g'.currentBatch = g2.currentBatch ∧
    g'.players = g2.players ∧
    g'.events = g2.events := by
  intro g'
  dsimp only [g']
  unfold syncBattlefieldControlChanges
  suffices ∀ (nonInitMatId? : Option ObjectId) (xs : List GameObject) (acc : Game),
      let g'' := xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) acc
      g''.turnNumber = acc.turnNumber ∧
      g''.currentBatch = acc.currentBatch ∧
      g''.players = acc.players ∧
      g''.events = acc.events by
    rw [← Array.foldl_toList]
    exact this _ (g2.zoneObjects .battlefield).toList g2
  intro nonInitMatId? xs
  induction xs with
  | nil => intro acc; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons o rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have h1 := syncBattlefieldControlChangesStep_preserves_fields_inf g2 nonInitMatId? preBf evIdx? acc o
    have h2 := ih (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? acc o)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem applyChange_playerLost_fields_inf (g : Game) (pid : PlayerId) (evIdx? : Option Nat) :
    let g' := g.applyChange (.rules (.player (.lost pid .poison))) evIdx?
    g'.turnNumber = g.turnNumber ∧
    g'.currentBatch = g.currentBatch ∧
    (∀ (hp : pid.idx < g.players.size),
      g'.players = g.players.set pid.idx { (g.players[pid.idx]'hp) with lost := true } hp) ∧
    g'.events = g.events := by
  intro g'
  dsimp only [g']
  unfold Game.applyChange
  dsimp only
  have hg1 : g.applyRulesEvent (.player (.lost pid .poison)) evIdx? =
      (if h : pid.idx < g.players.size then
        { g with players := g.players.set pid.idx { (g.players[pid.idx]'h) with lost := true } h }
       else g) := by
    simp [Game.applyRulesEvent, Game.applyPlayerEvent, Game.applyPlayerStatusEvent,
      Game.applyPlayerLifecycleEvent]
  split
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).turnNumber = g.turnNumber
      rw [hg1]; split <;> rfl
    · change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).currentBatch = g.currentBatch
      rw [hg1]; split <;> rfl
    · intro hp
      change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).players = _
      rw [hg1]; simp [hp]
    · change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).events = g.events
      rw [hg1]; split <;> rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (syncBattlefieldControlChanges_preserves_fields_inf _ _ _ _).1.trans (by
        change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).turnNumber = g.turnNumber
        rw [hg1]; split <;> rfl)
    · exact (syncBattlefieldControlChanges_preserves_fields_inf _ _ _ _).2.1.trans (by
        change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).currentBatch = g.currentBatch
        rw [hg1]; split <;> rfl)
    · intro hp
      exact (syncBattlefieldControlChanges_preserves_fields_inf _ _ _ _).2.2.1.trans (by
        change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).players = _
        rw [hg1]; simp [hp])
    · exact (syncBattlefieldControlChanges_preserves_fields_inf _ _ _ _).2.2.2.trans (by
        change (g.applyRulesEvent (.player (.lost pid .poison)) evIdx?).events = g.events
        rw [hg1]; split <;> rfl)

private theorem applyChange_logMsg_fields_inf (g : Game) (msg : String) (evIdx? : Option Nat) :
    let g' := g.applyChange (.engine (.logMsg msg)) evIdx?
    g'.turnNumber = g.turnNumber ∧
    g'.currentBatch = g.currentBatch ∧
    g'.players = g.players ∧
    g'.events = g.events := by
  intro g'
  dsimp only [g']
  unfold Game.applyChange
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact syncBattlefieldControlChanges_preserves_fields_inf _ _ _ _

private theorem record_playerLost_logMsg_in_batch_inf (g : Game) (batchId : BatchId)
    (pid : PlayerId) (msg : String)
    (hbatch : g.currentBatch = some (batchId, none)) :
    let ev := GameEvent.playerLost g.turnNumber pid .poison (cause := some (.stateBased .tenPoison))
    let g1 := g.record ev
    let g2 := g1.logMsg msg
    g2.turnNumber = g.turnNumber ∧
    g2.currentBatch = some (batchId, none) ∧
    (∀ (hp : pid.idx < g.players.size),
      g2.players = g.players.set pid.idx { (g.players[pid.idx]'hp) with lost := true } hp) ∧
    (ev.withBatch batchId) ∈ g2.events ∧
    (∀ e ∈ g.events, e ∈ g2.events) := by
  intro ev g1 g2
  have hg1 : g1 =
      let e' := ev.withBatch batchId
      let evIdx := g.events.size
      let ga := { g.pushEvent e' with
        nextBatchId := max g.nextBatchId (batchId.raw + 1)
        currentBatch := some (batchId, none) }
      ga.applyChange (.rules (.player (.lost pid .poison))) (some evIdx) := by
    unfold g1 Game.record Game.applyEvent Game.applySingleRulesEventInBatch
    simp [ev, GameEvent.playerLost, GameEvent.withBatch, hbatch,
      Game.resolveCauseInBatch, Game.resolveOneShotCause, Game.pushEvent, GameEvent.change]
  have hg2 : g2 =
      let evLog := GameEvent.engine g1.turnNumber (.logMsg msg)
      let evIdx := g1.events.size
      (g1.pushEvent evLog).applyChange (.engine (.logMsg msg)) (some evIdx) := by
    unfold g2 Game.logMsg Game.change Game.applyEngineEvent
    rfl
  let ga : Game := { g.pushEvent (ev.withBatch batchId) with
    nextBatchId := max g.nextBatchId (batchId.raw + 1)
    currentBatch := some (batchId, none) }
  have hf1 := applyChange_playerLost_fields_inf ga pid (some g.events.size)
  dsimp only at hf1
  have hg1' : g1 = ga.applyChange (.rules (.player (.lost pid .poison))) (some g.events.size) := hg1
  have hturn1 : g1.turnNumber = g.turnNumber := by rw [hg1', hf1.1]; rfl
  have hbatch1 : g1.currentBatch = some (batchId, none) := by rw [hg1', hf1.2.1]
  have hpls1 : ∀ (hp : pid.idx < g.players.size),
      g1.players = g.players.set pid.idx { (g.players[pid.idx]'hp) with lost := true } hp := by
    intro hp; rw [hg1']; exact hf1.2.2.1 hp
  have hev1 : g1.events = g.events.push (ev.withBatch batchId) := by rw [hg1', hf1.2.2.2]; rfl
  have hf2 := applyChange_logMsg_fields_inf (g1.pushEvent (GameEvent.engine g1.turnNumber (.logMsg msg))) msg (some g1.events.size)
  dsimp only at hf2
  have hturn2 : g2.turnNumber = g1.turnNumber := by rw [hg2, hf2.1]; rfl
  have hbatch2 : g2.currentBatch = g1.currentBatch := by rw [hg2, hf2.2.1]; rfl
  have hpls2 : g2.players = g1.players := by rw [hg2, hf2.2.2.1]; rfl
  have hev2 : g2.events = g1.events.push (GameEvent.engine g1.turnNumber (.logMsg msg)) := by
    rw [hg2, hf2.2.2.2]; rfl
  refine ⟨hturn2.trans hturn1, hbatch2.trans hbatch1, fun hp => hpls2.trans (hpls1 hp), ?_, ?_⟩
  · rw [hev2, hev1]
    exact Array.mem_push.mpr (Or.inl Array.mem_push_self)
  · intro e he
    rw [hev2, hev1]
    exact Array.mem_push.mpr (Or.inl (Array.mem_push.mpr (Or.inl he)))

/-- CR 104.3d / CR 704.5c / CR 702.90b: Inside an SBA batch (`g.currentBatch = some (batchId, none)`),
on a solo player `pl` (alive with positive life, no empty-library draw, and no `"can't lose"` shield),
`sbaApplyPlayerLosses` records
`(GameEvent.playerLost g.turnNumber pl.id .poison (.stateBased .tenPoison)).withBatch batchId` and
returns `changed = true` whenever `pl.poison ≥ 10`. -/
theorem sbaApplyPlayerLosses_solo_poison_loss_infect (g : Game) (pl : Player) (batchId : BatchId)
    (hbatch : g.currentBatch = some (batchId, none))
    (hpls : g.players = #[pl])
    (hid : pl.id = ⟨0⟩)
    (hlive : g.stillInGame pl.id = true)
    (hlife : pl.life > 0)
    (hnoDeck : g.drewFromEmpty pl.id = false)
    (hnoRule : g.playerCantLoseByRule pl.id = false)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (hnoMate : pl.teammate = none)
    (hpo : pl.poison ≥ 10) :
    (g.sbaApplyPlayerLosses false).2 = true ∧
    ∃ e ∈ (g.sbaApplyPlayerLosses false).1.events,
      e = (GameEvent.playerLost g.turnNumber pl.id .poison
        (cause := some (.stateBased .tenPoison))).withBatch batchId := by
  have hfind : g.findPlayer? pl.id = some pl := by
    unfold findPlayer? playerOf; simp [HasPlayer, hpls, hid]
  have htm : g.teamMembers pl.id = #[pl.id] := by
    unfold teamMembers; simp [hpls, hid, hnoMate]
  have htp : g.teamPoison pl.id = pl.poison := by
    unfold teamPoison; rw [htm, ← Array.foldl_toList]; simp [hpls, hid]
  have hnotLife : ¬(pl.life ≤ 0) := by omega
  have h10 : (if (g.teamMembers pl.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers pl.id).size - 1)) = 10 := by
    rw [htm]; rfl
  have hnoOther : (g.livingPlayers.any fun mate =>
      g.areTeammates pl.id mate.id &&
        (g.playerCantLoseByRule mate.id || false || false)) = false := by
    unfold livingPlayers
    rw [hpls, ← Array.any_toList, Array.toList_filter]
    have hnotMate : g.areTeammates pl.id pl.id = false := by
      unfold areTeammates; simp
    cases (!pl.lost && !pl.leftTheGame) <;> simp [hnotMate]
  let msg := s!"{pl.name} loses the game ({"poison"})"
  have hrec := record_playerLost_logMsg_in_batch_inf g batchId pl.id msg hbatch
  dsimp only at hrec
  let g1 := g.record (GameEvent.playerLost g.turnNumber pl.id .poison
    (cause := some (.stateBased .tenPoison)))
  let g2 := g1.logMsg msg
  have hpls2 : g2.players = #[{ pl with lost := true }] := by
    have hp0 : pl.id.idx < g.players.size := by simp [hpls, hid]
    have h := hrec.2.2.1 hp0
    change g2.players = _ at h
    rw [h]; apply Array.ext'; simp [hpls, hid]
  have hfoldSelf :
      g2.players.foldl (fun g mate =>
        if mate.id != pl.id && g.stillInGame mate.id && g.areTeammates pl.id mate.id then
          let g := g.record (GameEvent.playerLost g.turnNumber mate.id .poison
            (cause := some (.stateBased .tenPoison)))
          g.logMsg s!"{mate.name} loses the game (teammate lost; CR 810.8a)"
        else g) g2 = g2 := by
    rw [hpls2, ← Array.foldl_toList]; simp
  have hres : g.sbaApplyPlayerLosses false = (g2, true) := by
    unfold sbaApplyPlayerLosses
    rw [hpls, ← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil, hfind, hlive, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, h10, htp, hpo, hnotLife, decide_false, Bool.false_and,
      hnoDeck, hnoRule, hbf, hcmd, Array.any_empty, Bool.false_or, hnoOther]
    exact congrArg (·, true) hfoldSelf
  rw [hres]
  exact ⟨rfl, _, hrec.2.2.2.1, rfl⟩

/-- CR 104.3d / CR 704.5c / CR 702.90b: On a solo player `pl` with `pl.poison < 10`, positive life,
and no empty-library draw, `sbaApplyPlayerLosses` leaves `(g, false)` completely unchanged (no
poison loss SBA fires below `10`). -/
theorem sbaApplyPlayerLosses_solo_poison_survives_infect (g : Game) (pl : Player)
    (hpls : g.players = #[pl])
    (hid : pl.id = ⟨0⟩)
    (hlive : g.stillInGame pl.id = true)
    (hlife : pl.life > 0)
    (hnoDeck : g.drewFromEmpty pl.id = false)
    (hnoMate : pl.teammate = none)
    (hpo : pl.poison < 10) :
    g.sbaApplyPlayerLosses false = (g, false) := by
  have hfind : g.findPlayer? pl.id = some pl := by
    unfold findPlayer? playerOf; simp [HasPlayer, hpls, hid]
  have htm : g.teamMembers pl.id = #[pl.id] := by
    unfold teamMembers; simp [hpls, hid, hnoMate]
  have htp : g.teamPoison pl.id = pl.poison := by
    unfold teamPoison; rw [htm, ← Array.foldl_toList]; simp [hpls, hid]
  have hnotLife : ¬(pl.life ≤ 0) := by omega
  have hnotPo : ¬(pl.poison ≥ 10) := by omega
  have h10 : (if (g.teamMembers pl.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers pl.id).size - 1)) = 10 := by
    rw [htm]; rfl
  unfold sbaApplyPlayerLosses
  rw [hpls, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, hfind, hlive, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, h10, htp, hnotLife, hnoDeck, hnotPo, decide_false,
    Bool.false_and]

/-- CR 704.6b / CR 810.8d / CR 810.10 / CR 702.90b: On a Two-Headed Giant team `g.players = #[p0, p1]`
whose combined poison counters satisfy `p0.poison + p1.poison < 15` (including the 10–14 range where
a solo player would lose), `sbaApplyPlayerLosses` leaves `(g, false)` completely unchanged. -/
theorem sbaApplyPlayerLosses_2hg_poison_survives_infect (g : Game) (p0 p1 : Player)
    (hpls : g.players = #[p0, p1])
    (hid0 : p0.id = ⟨0⟩) (hid1 : p1.id = ⟨1⟩)
    (hlive0 : g.stillInGame p0.id = true) (hlive1 : g.stillInGame p1.id = true)
    (hlife0 : p0.life > 0) (hlife1 : p1.life > 0)
    (hnoDeck0 : g.drewFromEmpty p0.id = false) (hnoDeck1 : g.drewFromEmpty p1.id = false)
    (htm0 : g.teamMembers p0.id = #[p0.id, p1.id])
    (htm1 : g.teamMembers p1.id = #[p0.id, p1.id])
    (hpo : p0.poison + p1.poison < 15) :
    g.sbaApplyPlayerLosses false = (g, false) := by
  have hfind0 : g.findPlayer? p0.id = some p0 := by
    unfold findPlayer? playerOf; simp [HasPlayer, hpls, hid0]
  have hfind1 : g.findPlayer? p1.id = some p1 := by
    unfold findPlayer? playerOf; simp [HasPlayer, hpls, hid1]
  have htp0 : g.teamPoison p0.id = p0.poison + p1.poison := by
    unfold teamPoison; rw [htm0, ← Array.foldl_toList]; simp [hpls, hid0, hid1]
  have htp1 : g.teamPoison p1.id = p0.poison + p1.poison := by
    unfold teamPoison; rw [htm1, ← Array.foldl_toList]; simp [hpls, hid0, hid1]
  have h15_0 : (if (g.teamMembers p0.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers p0.id).size - 1)) = 15 := by
    rw [htm0]; rfl
  have h15_1 : (if (g.teamMembers p1.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers p1.id).size - 1)) = 15 := by
    rw [htm1]; rfl
  have hnotLife0 : ¬(p0.life ≤ 0) := by omega
  have hnotLife1 : ¬(p1.life ≤ 0) := by omega
  have hnotPo : ¬(p0.poison + p1.poison ≥ 15) := by omega
  unfold sbaApplyPlayerLosses
  rw [hpls, ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, hfind0, hfind1, hlive0, hlive1,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, h15_0, h15_1, htp0, htp1, hnotLife0, hnotLife1,
    hnoDeck0, hnoDeck1, hnotPo, decide_false, Bool.false_and]

/-- CR 704.6b / CR 810.8a,d / CR 810.10 / CR 702.90b: Inside an SBA batch
(`g.currentBatch = some (batchId, none)`), on a Two-Headed Giant team `g.players = #[p0, p1]` whose
combined poison counters satisfy `p0.poison + p1.poison ≥ 15`, `sbaApplyPlayerLosses` returns
`changed = true` and records
`(GameEvent.playerLost g.turnNumber _ .poison (.stateBased .tenPoison)).withBatch batchId` for BOTH
teammates `p0` and `p1`. -/
theorem sbaApplyPlayerLosses_2hg_poison_loss_infect (g : Game) (p0 p1 : Player) (batchId : BatchId)
    (hbatch : g.currentBatch = some (batchId, none))
    (hpls : g.players = #[p0, p1])
    (hid0 : p0.id = ⟨0⟩) (hid1 : p1.id = ⟨1⟩)
    (hmate0 : p0.teammate = some p1.id)
    (hlive0 : g.stillInGame p0.id = true) (hlive1 : g.stillInGame p1.id = true)
    (hlife0 : p0.life > 0)
    (hnoDeck0 : g.drewFromEmpty p0.id = false)
    (hnoRule0 : g.playerCantLoseByRule p0.id = false)
    (hnoRule1 : g.playerCantLoseByRule p1.id = false)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (htm0 : g.teamMembers p0.id = #[p0.id, p1.id])
    (hpo : p0.poison + p1.poison ≥ 15) :
    (g.sbaApplyPlayerLosses false).2 = true ∧
    (∃ e ∈ (g.sbaApplyPlayerLosses false).1.events,
      e = (GameEvent.playerLost g.turnNumber p0.id .poison
        (cause := some (.stateBased .tenPoison))).withBatch batchId) ∧
    (∃ e ∈ (g.sbaApplyPlayerLosses false).1.events,
      e = (GameEvent.playerLost g.turnNumber p1.id .poison
        (cause := some (.stateBased .tenPoison))).withBatch batchId) := by
  have hfind0 : g.findPlayer? p0.id = some p0 := by
    unfold findPlayer? playerOf; simp [HasPlayer, hpls, hid0]
  have htp0 : g.teamPoison p0.id = p0.poison + p1.poison := by
    unfold teamPoison; rw [htm0, ← Array.foldl_toList]; simp [hpls, hid0, hid1]
  have h15_0 : (if (g.teamMembers p0.id).size ≤ 1 then 10 else 10 + 5 * ((g.teamMembers p0.id).size - 1)) = 15 := by
    rw [htm0]; rfl
  have hnotLife0 : ¬(p0.life ≤ 0) := by omega
  have hnoOther : (g.livingPlayers.any fun mate =>
      g.areTeammates p0.id mate.id &&
        (g.playerCantLoseByRule mate.id || false || false)) = false := by
    unfold livingPlayers
    rw [hpls, ← Array.any_toList, Array.toList_filter]
    simp only [List.filter_cons, List.filter_nil]
    cases (!p0.lost && !p0.leftTheGame) <;> cases (!p1.lost && !p1.leftTheGame) <;>
      simp [hnoRule0, hnoRule1]
  let msg0 := s!"{p0.name} loses the game ({"poison"})"
  have hrec0 := record_playerLost_logMsg_in_batch_inf g batchId p0.id msg0 hbatch
  dsimp only at hrec0
  let ev0 := GameEvent.playerLost g.turnNumber p0.id .poison (cause := some (.stateBased .tenPoison))
  let g1 := g.record ev0
  let g2 := g1.logMsg msg0
  have hturn2 : g2.turnNumber = g.turnNumber := hrec0.1
  have hbatch2 : g2.currentBatch = some (batchId, none) := hrec0.2.1
  have hpls2 : g2.players = #[{ p0 with lost := true }, p1] := by
    have hp0 : p0.id.idx < g.players.size := by simp [hpls, hid0]
    have h := hrec0.2.2.1 hp0
    change g2.players = _ at h
    rw [h]; apply Array.ext'; simp [hpls, hid0]
  have hp1_live : p1.lost = false ∧ p1.leftTheGame = false := by
    unfold stillInGame playerOf at hlive1
    simp [HasPlayer, hpls, hid1] at hlive1
    exact hlive1
  have hlive1_g2 : g2.stillInGame p1.id = true := by
    unfold stillInGame playerOf
    simp [HasPlayer, hpls2, hid1, hp1_live.1, hp1_live.2]
  have htm0_g2 : g2.teamMembers p0.id = #[p0.id, p1.id] := by
    have hEq : g2.teamMembers p0.id = g.teamMembers p0.id := by
      apply TriggerCombatShared.teamMembers_eq_of_same_teammates g2 g p0.id (by simp [hpls2, hpls])
      · intro i hi
        have hi' : i < 2 := by simpa [hpls2] using hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hpls2, hpls]
      · intro i hi
        have hi' : i < 2 := by simpa [hpls2] using hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hpls2, hpls]
    rw [hEq, htm0]
  have hare_g2 : g2.areTeammates p0.id p1.id = true := by
    unfold areTeammates
    have hne : (p0.id == p1.id) = false := by simp [hid0, hid1]
    have hany : g2.players.any (·.teammate.isSome) = true := by
      rw [hpls2, ← Array.any_toList]
      simp [hmate0]
    simp [hne, hany, htm0_g2]
  have hrec1 := record_playerLost_logMsg_in_batch_inf g2 batchId p1.id
    s!"{p1.name} loses the game (teammate lost; CR 810.8a)" hbatch2
  dsimp only at hrec1
  let ev1 := GameEvent.playerLost g2.turnNumber p1.id .poison (cause := some (.stateBased .tenPoison))
  let g3 := g2.record ev1
  let g4 := g3.logMsg s!"{p1.name} loses the game (teammate lost; CR 810.8a)"
  have hfoldMate :
      g2.players.foldl (fun g mate =>
        if mate.id != p0.id && g.stillInGame mate.id && g.areTeammates p0.id mate.id then
          let g := g.record (GameEvent.playerLost g.turnNumber mate.id .poison
            (cause := some (.stateBased .tenPoison)))
          g.logMsg s!"{mate.name} loses the game (teammate lost; CR 810.8a)"
        else g) g2 = g4 := by
    rw [hpls2, ← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil]
    have hdiff : (p1.id != p0.id) = true := by simp [hid0, hid1]
    simp [hdiff, hlive1_g2, hare_g2, g4, g3, ev1]
  have hpls4 : g4.players = #[{ p0 with lost := true }, { p1 with lost := true }] := by
    have hp1 : p1.id.idx < g2.players.size := by simp [hpls2, hid1]
    have h := hrec1.2.2.1 hp1
    change g4.players = _ at h
    rw [h]; apply Array.ext'; simp [hpls2, hid1]
  have hfind1_g4 : g4.findPlayer? p1.id = some { p1 with lost := true } := by
    unfold findPlayer? playerOf; simp [HasPlayer, hpls4, hid1]
  have hlive1_g4 : g4.stillInGame p1.id = false := by
    unfold stillInGame playerOf; simp [HasPlayer, hpls4, hid1]
  have hres : g.sbaApplyPlayerLosses false = (g4, true) := by
    unfold sbaApplyPlayerLosses
    rw [hpls, ← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil, hfind0, hlive0, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, h15_0, htp0, hpo, hnotLife0, decide_false, Bool.false_and,
      hnoDeck0, hnoRule0, hbf, hcmd, Array.any_empty, Bool.false_or, hnoOther]
    rw [hfoldMate]
    simp [hfind1_g4, hlive1_g4]
  rw [hres]
  refine ⟨rfl, ⟨ev0.withBatch batchId, hrec1.2.2.2.2 _ hrec0.2.2.2.1, rfl⟩,
    ⟨ev1.withBatch batchId, hrec1.2.2.2.1, ?_⟩⟩
  simp only [ev1, hturn2]

end Game
end Mtg.Engine
