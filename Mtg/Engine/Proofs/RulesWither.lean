import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.Combat
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesIndestructible
import Mtg.Engine.Proofs.RulesDeathtouch
import Mtg.Engine.Proofs.RulesTriggerCombatShared
import Mtg.Engine.Proofs.RulesWitherLayer6

/-!
# CR 702.80 Wither Multi-Zone, LKI, Damage-Replacement, Layer-7 & SBA Proofs (`Mtg.Engine.Proofs.RulesWither`)

Re-exports `Mtg.Engine.Proofs.RulesWitherLayer6` (CR 702.80a AST / `MechanicKeyword.wither` &
`SimpleKeyword.mechanic .wither` canonical name & parsing / `KeywordTag` matching / empty
`KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change invariance / `EventObject`
and `viewHasKeywordWith` LKI consistency, CR 702.80d redundancy & single-instance deduplication
across `add`/`merge`/`mergeAll` and full Layer 6, CR 122.1b absence of wither keyword counters,
and CR 613.1f Layer-6 / multi-zone / face-down / snapshot consistency) and proves the complete
runtime CR 702.80a–d & CR 120.3d–e semantics (`Game/Damage.lean`, `Game/Combat.lean`,
`Game/Expiry.lean`, `Game/Layers/Layer7.lean`, `Game/State/PermanentReducers.lean`,
`Game/StateBasedActions.lean`):

- **CR 702.80a–d / CR 101.1 / CR 113.7a / CR 400.7 / CR 608.2h / CR 702.26b
  (Global `allDamageAsWither` & multi-zone / LKI `damageSourceHasWither`)**:
  - `Game.allDamageAsWither`: empty-battlefield falsehood, general rule-absence falsehood, and
    unconditional `.ruleModifying none (.game .allDamageDealtAsWither)` (*Everlasting Torment*)
    sufficiency forcing `damageSourceHasWither = true` for any source (CR 101.1 / 702.80a).
  - Exact `Game.damageSourceHasWither` characterizations across every zone and lifecycle state:
    - Live battlefield permanent (`liveSrc.isOnBattlefield = true`) → live Layer-6 `g.hasWither liveSrc` (CR 702.80a / 613.1f).
    - Live spell on the stack (`liveSrc.zone = .stack`) → live Layer-6 `g.hasWither liveSrc` (CR 702.80c).
    - Live card in any other zone (graveyard, hand, exile, library, command, ante, outside) → `g.hasWither s` (CR 702.80c).
    - Departed / zone-changed or phased-out source (`damageSourceFromSnapshot` / `damageSourceById?` / `snapshotDamageSource` / `src? = none`) → exact LKI `KeywordAbility.hasWither eo.keywords` (CR 702.80b / 113.7a / 400.7 / 608.2h / 702.26b).
    - Redundancy of duplicate wither entries in LKI keywords (CR 702.80d).
- **CR 702.80a,c / CR 108.4a / CR 120.3a,c–e,h / CR 120.8 / CR 101.2 / CR 122.1c / CR 615.1 /
  CR 616.1 (Damage dealing to creatures, planeswalkers, battles & players)**:
  - Zero damage (`amt = 0`, CR 120.8) is an exact no-op in `applyMarkedDamage`.
  - Creature damage with wither (`infect = true`) records `GameEvent.damaged` (the damage-dealt
    event observed by downstream results such as lifelink CR 120.3f / 702.15, deathtouch CR 702.2b,
    and damage triggers) and calls
    `recordPutCounters o.id .minusOneMinusOne amt` attributed to the source's controller (or its
    owner when the source has no controller in a non-battlefield, non-stack zone per CR 108.4a /
    702.80c) without ever emitting `GameEvent.damageMarked` (CR 702.80a / 120.3d), in contrast with
    non-wither/non-infect creature damage emitting `GameEvent.damageMarked` without `-1 / -1`
    counters (CR 120.3e).
  - Noncreature permanents (pure planeswalkers CR 120.3c and pure battles CR 120.3h) are strictly
    invariant under wither; creature planeswalkers and creature battles both receive `-1 / -1` counters
    and lose loyalty/defense counters (CR 120.3c–d,h).
  - `cantHaveCountersPutOn` (CR 101.2 / 120.3d, e.g. *Solemnity* / *Melira*) makes `recordPutCounters`
    a no-op while still recording `GameEvent.damaged` and still marking zero damage; CR 616.1
    counter-put replacements record exact modified `n'` `-1 / -1` counters with `byPlayer` = source's
    controller.
  - End-to-end `markDamageOn` connects `damageSourceHasWither` directly into `applyMarkedDamage`
    (with `wither || infect` avoiding double-application per CR 120.3d), while prevented damage
    (CR 615.1 / 615.6) and shield-counter prevention (CR 122.1c) place zero `-1 / -1` counters.
  - Combat creature damage (`dealCombatStepToCreature`), noncombat permanent damage
    (`dealDamageToPermanent` / `dealDamageFrom`), and fight damage (`dealFightDamage`, CR 701.14a)
    all route through `markDamageOn`.
  - Player damage (`dealCombatStepToPlayerDealt` for combat, `dealDamageToPlayer` for noncombat)
    ignores `damageSourceHasWither`, dealing normal life loss (CR 120.3a) and zero poison counters
    whenever the source lacks Infect.
- **CR 702.80a / CR 120.6 / CR 122.1a / CR 514.2 / CR 613.4c–d / CR 702.2b / CR 702.12b /
  CR 704.5f,g,h,q (State reducers, Layer 7c–7d P/T, cleanup persistence & SBAs)**:
  - `applyPermanentCounterEvent` on `(.object eo, .minusOneMinusOne, .put n)` increments
    `status.minusOneMinusOne` by exact `n`, preserves `status.damage`, preserves all other counters
    and other objects, and accumulates additively across sequential damage events; contrast with
    `applyDamageEvent (.marked oid amt)` incrementing `status.damage` while preserving `-1 / -1`
    counters.
  - `GameEvent.damaged` leaves objects unchanged while making `deathtouchDealtSinceLastSba` true
    when the wither source also has deathtouch (CR 702.2b / 704.5h).
  - Layer 7c–7d P/T evaluation (`snapshotPT_wither_layer7c_7d`, CR 613.4c–d) subtracts
    `status.minusOneMinusOne` from both power and toughness before any Layer 7d P/T switch.
  - Cleanup damage clearing (`DamageEvent.markedCleared`, CR 120.6 / 514.2) and effect expiration
    preserve all `-1 / -1` counters placed by wither.
  - CR 704.5f zero-or-less toughness SBA kills creatures reduced to toughness `≤ 0` by wither via
    `verb = some .put` (bypassing CR 702.12b Indestructible), while surviving creatures with zero
    marked damage and no deathtouch are excluded from SBA victims (CR 704.5f–h); CR 704.5q
    annihilates matched `+1/+1` and `-1 / -1` counter pairs while preserving net Layer 7c P/T and
    `status.damage`.
-/

namespace Mtg.Engine
namespace Game

/-! ### 6. CR 702.80a–d / CR 101.1 / CR 113.7a / CR 400.7 / CR 608.2h / CR 702.26b — Global `allDamageAsWither` & Multi-Zone / LKI `damageSourceHasWither` -/

/-- CR 702.80a: When the battlefield is empty, no static ability can make all damage be dealt as
though its source had wither (`Game.allDamageAsWither g = false`). -/
theorem allDamageAsWither_empty_battlefield (g : Game) (hbf : g.battlefield = #[]) :
    g.allDamageAsWither = false := by
  unfold allDamageAsWither
  rw [hbf]
  simp

/-- CR 702.80a: When no battlefield permanent has a static ability containing
`.game .allDamageDealtAsWither` (in particular, when every battlefield permanent has empty
`staticAbilities`), `Game.allDamageAsWither g = false`. -/
theorem allDamageAsWither_false_of_no_statics (g : Game)
    (hno : ∀ o ∈ g.battlefield, g.staticAbilities o = #[]) :
    g.allDamageAsWither = false := by
  unfold allDamageAsWither
  rw [← Array.any_toList]
  apply Bool.eq_false_iff.mpr
  intro h
  rcases List.any_eq_true.mp h with ⟨o, ho, hab⟩
  have hmem : o ∈ g.battlefield := Array.mem_toList_iff.mp ho
  rw [hno o hmem] at hab
  simp at hab

/-- CR 101.1 / 702.80a: Any battlefield permanent with an unconditional
`.ruleModifying none (.game .allDamageDealtAsWither)` static ability (e.g. *Everlasting Torment*)
sets `Game.allDamageAsWither g = true`. -/
theorem allDamageAsWither_true_of_unconditional_rule (g : Game) (o : GameObject)
    (hbf : o ∈ g.battlefield)
    (hstat : StaticAbility.ruleModifying none (.game .allDamageDealtAsWither) ∈ g.staticAbilities o) :
    g.allDamageAsWither = true := by
  unfold allDamageAsWither
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨o, Array.mem_toList_iff.mpr hbf, ?_⟩
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨.ruleModifying none (.game .allDamageDealtAsWither), Array.mem_toList_iff.mpr hstat,
    by simp [StaticAbility.anyRule, StaticAbility.anyRuleWithScope, RuleModification.flatten]⟩

/-- CR 101.1 / 702.80a: Whenever `Game.allDamageAsWither g = true`, `Game.damageSourceHasWither`
returns `true` for every damage source `(src?, srcEvent)`, regardless of whether the source itself
has wither. -/
theorem damageSourceHasWither_of_allDamageAsWither (g : Game) (src? : Option GameObject)
    (srcEvent : EventObject) (hall : g.allDamageAsWither = true) :
    g.damageSourceHasWither src? srcEvent = true := by
  unfold damageSourceHasWither
  rw [hall]
  rfl

/-- CR 702.80a / 613.1f: When no global all-damage-as-wither rule is active and the damage source
is live on the battlefield (`liveSrc.isOnBattlefield = true`), `Game.damageSourceHasWither`
evaluates live Layer-6 `g.hasWither liveSrc` (ignoring stale snapshot keywords). -/
theorem damageSourceHasWither_live_battlefield (g : Game) (s liveSrc : GameObject)
    (srcEvent : EventObject) (hnoAll : g.allDamageAsWither = false)
    (hfind : g.findObject? s.id = some liveSrc)
    (hbf : liveSrc.isOnBattlefield = true) :
    g.damageSourceHasWither (some s) srcEvent = g.hasWither liveSrc := by
  unfold damageSourceHasWither
  simp [Option.filter, hnoAll, hfind, hbf]

/-- CR 702.80c / 613.1f: When no global all-damage-as-wither rule is active and the damage source
is live on the stack (`liveSrc.zone = .stack`), `Game.damageSourceHasWither` evaluates live
Layer-6 `g.hasWither liveSrc`. -/
theorem damageSourceHasWither_live_stack (g : Game) (s liveSrc : GameObject)
    (srcEvent : EventObject) (hnoAll : g.allDamageAsWither = false)
    (hfind : g.findObject? s.id = some liveSrc)
    (hstk : liveSrc.zone = .stack) :
    g.damageSourceHasWither (some s) srcEvent = g.hasWither liveSrc := by
  unfold damageSourceHasWither
  have hz : (Zone.stack == Zone.stack) = true := rfl
  simp [Option.filter, hnoAll, hfind, hstk, hz]

/-- CR 702.80c / 613.1f: When no global all-damage-as-wither rule is active and a damage source `s`
resides in any zone outside the battlefield and stack (graveyard, hand, exile, library, command,
ante, outside), `Game.damageSourceHasWither (some s) srcEvent` evaluates
`g.hasWither s || KeywordAbility.hasWither srcEvent.keywords`—so wither functions no matter what
zone an object with wither deals damage from. -/
theorem damageSourceHasWither_live_other_zone (g : Game) (s liveObj : GameObject)
    (srcEvent : EventObject)
    (hnoAll : g.allDamageAsWither = false)
    (hfind : g.findObject? s.id = some liveObj)
    (hnotBf : liveObj.isOnBattlefield = false)
    (hnotStk : liveObj.zone ≠ .stack) :
    g.damageSourceHasWither (some s) srcEvent =
      (g.hasWither s || KeywordAbility.hasWither srcEvent.keywords) := by
  unfold damageSourceHasWither
  have hne : (liveObj.zone == .stack) = false := by
    cases hz : liveObj.zone with
    | stack => exact absurd hz hnotStk
    | _ => rfl
  simp only [hnoAll, Bool.false_or, Option.bind_some, hfind, Option.filter, hnotBf, hne,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, Option.any_some]
  rfl

/-- CR 702.80c / 613.1f: Any object `s` in a non-battlefield, non-stack zone (graveyard, hand,
exile, library, command, etc.) with `g.hasWither s = true` satisfies
`g.damageSourceHasWither (some s) srcEvent = true`. -/
theorem damageSourceHasWither_true_of_other_zone_hasWither (g : Game) (s liveObj : GameObject)
    (srcEvent : EventObject)
    (hfind : g.findObject? s.id = some liveObj)
    (hnotBf : liveObj.isOnBattlefield = false)
    (hnotStk : liveObj.zone ≠ .stack)
    (hw : g.hasWither s = true) :
    g.damageSourceHasWither (some s) srcEvent = true := by
  cases hall : g.allDamageAsWither with
  | true => exact damageSourceHasWither_of_allDamageAsWither g (some s) srcEvent hall
  | false =>
    rw [damageSourceHasWither_live_other_zone g s liveObj srcEvent hall hfind hnotBf hnotStk, hw]
    rfl

/-- CR 702.80b / 113.7a: When no global all-damage-as-wither rule is active and no live `GameObject`
is supplied (`src? = none`), `Game.damageSourceHasWither` uses the frozen LKI snapshot keywords
`KeywordAbility.hasWither srcEvent.keywords`. -/
theorem damageSourceHasWither_none_src (g : Game) (srcEvent : EventObject)
    (hnoAll : g.allDamageAsWither = false) :
    g.damageSourceHasWither none srcEvent = KeywordAbility.hasWither srcEvent.keywords := by
  unfold damageSourceHasWither
  simp [hnoAll, KeywordAbility.hasWither]

/-- CR 702.80b / 113.7a / 608.2h: When the damage source recorded in `eo` is no longer live
(having changed zones per CR 400.7 or phased out per CR 702.26b), `Game.damageSourceFromSnapshot`
reconstructs an LKI `GameObject` whose `hasWither` equals `KeywordAbility.hasWither eo.keywords`. -/
theorem hasWither_damageSourceFromSnapshot_departed (g : Game) (eo : EventObject)
    (hdep : eo.id.bind g.findLiveSourceObject? = none) :
    g.hasWither (g.damageSourceFromSnapshot eo) = KeywordAbility.hasWither eo.keywords := by
  unfold damageSourceFromSnapshot
  rw [hdep]
  exact hasWither_damageSourceObjectFromLki g eo _

/-- CR 702.80b / 113.7a / 608.2h: When `sid` is no longer live (`findLiveSourceObject? sid = none`)
and `g.lastKnownBefore? sid = some eo`, `Game.damageSourceById? g sid` yields an LKI `GameObject`
whose `hasWither` equals `KeywordAbility.hasWither eo.keywords`. -/
theorem hasWither_damageSourceById?_departed (g : Game) (sid : ObjectId) (eo : EventObject)
    (hdep : g.findLiveSourceObject? sid = none)
    (hlki : g.lastKnownBefore? sid = some eo) :
    ∃ s, g.damageSourceById? sid = some s ∧
      g.hasWither s = KeywordAbility.hasWither eo.keywords := by
  unfold damageSourceById?
  rw [hdep, hlki]
  exact ⟨_, rfl, hasWither_damageSourceObjectFromLki g eo _⟩

/-- CR 702.80b / 113.7a / 608.2h: When `src` is no longer live at `src.id` and
`g.lastKnownBefore? src.id = some eo`, `Game.snapshotDamageSource g src` returns `eo`, preserving
its frozen pre-departure wither status. -/
theorem snapshotDamageSource_departed_hasWither (g : Game) (src : GameObject) (eo : EventObject)
    (hdep : g.findLiveSourceObject? src.id = none)
    (hlki : g.lastKnownBefore? src.id = some eo) :
    KeywordAbility.hasWither (g.snapshotDamageSource src).keywords =
      KeywordAbility.hasWither eo.keywords := by
  unfold snapshotDamageSource
  rw [hdep, hlki]
  rfl

private theorem lkiEventObjectAsGameObject_id_wi (eo : EventObject) (prepared : Option Bool) :
    (lkiEventObjectAsGameObject eo prepared).id = eo.id.getD noSourceSentinelId := rfl

/-- CR 702.80b / 113.7a / 400.7 / 608.2h / 702.26b: When a damage source has left its zone
(`g.findObject? sid = none`) or phased out (`liveObj.isOnBattlefield = false ∧ liveObj.zone ≠ .stack`)
and is resolved via `Game.damageSourceFromSnapshot g eo`, `Game.damageSourceHasWither` evaluates to
the exact LKI value `KeywordAbility.hasWither eo.keywords` (both when it had wither and when it had
lost wither prior to departure). -/
theorem damageSourceHasWither_departed_lki (g : Game) (eo : EventObject)
    (hnoAll : g.allDamageAsWither = false)
    (hdep : eo.id.bind g.findLiveSourceObject? = none)
    (hnoLive : (g.findObject? (eo.id.getD noSourceSentinelId)).filter (fun o => o.isOnBattlefield || o.zone == .stack) = none) :
    g.damageSourceHasWither (some (g.damageSourceFromSnapshot eo)) eo =
      KeywordAbility.hasWither eo.keywords := by
  have hid : (g.damageSourceFromSnapshot eo).id = eo.id.getD noSourceSentinelId := by
    unfold damageSourceFromSnapshot
    rw [hdep]
    exact lkiEventObjectAsGameObject_id_wi eo _
  unfold damageSourceHasWither
  simp only [hnoAll, Bool.false_or, Option.bind_some, hid, hnoLive, Option.any_some]
  rw [hasWither_damageSourceFromSnapshot_departed g eo hdep]
  change (KeywordAbility.hasWither eo.keywords || KeywordAbility.hasWither eo.keywords) =
    KeywordAbility.hasWither eo.keywords
  exact Bool.or_self _

/-- CR 702.80d: Multiple instances of wither on an LKI damage source are redundant in
`Game.damageSourceHasWither`—adding a duplicate `Keyword.wither` leaves the result identical. -/
theorem damageSourceHasWither_redundant_lki (g : Game) (srcEvent : EventObject)
    (hhas : KeywordAbility.hasWither srcEvent.keywords = true) :
    g.damageSourceHasWither none
        { srcEvent with keywords := KeywordAbility.add srcEvent.keywords Keyword.wither } =
      g.damageSourceHasWither none srcEvent := by
  rw [KeywordAbility.add_wither_of_hasWither hhas]

/-! ### 7. CR 702.80a,c / CR 108.4a / CR 120.3a,c–e,h / CR 120.8 / CR 101.2 / CR 122.1c / CR 615.1 / CR 616.1 — Damage Dealing & Counter Placement -/

private theorem applyChange_damage_dealt (g : Game) (pkts : Array DamagePacket)
    (evIdx? : Option Nat) :
    g.applyChange (.rules (.damage (.dealt pkts))) evIdx? = g := by
  unfold applyChange
  rfl

private theorem applySingleRulesEventInBatch_damaged_objects (g : Game) (batchId : BatchId)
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
  rw [applyChange_damage_dealt]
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

/-- CR 120.8 / 702.80a: Dealing `0` damage in `Game.applyMarkedDamage` is an exact no-op
regardless of `infect`/wither, combat flag, or log message—neither damage events, marked damage,
nor `-1 / -1` counters are recorded. -/
theorem applyMarkedDamage_zero (g : Game) (o : GameObject) (srcEvent : EventObject)
    (combat : Bool) (dmgCause : EventCause) (msg : String) (infect : Bool) :
    g.applyMarkedDamage o srcEvent 0 combat dmgCause msg infect = g := by
  unfold applyMarkedDamage
  simp

private theorem array_any_eq_false_of_forall_wi {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = false) : xs.any p = false := by
  rw [← Array.any_toList]
  exact Bool.eq_false_iff.mpr fun h1 => by
    rcases List.any_eq_true.mp h1 with ⟨x, hx, hpx⟩
    rw [h x (Array.mem_toList_iff.mp hx)] at hpx
    cases hpx

private theorem findObject?_getD_idem_wi (g : Game) (o : GameObject) :
    (g.findObject? ((g.findObject? o.id).getD o).id).getD ((g.findObject? o.id).getD o) =
      (g.findObject? o.id).getD o := by
  cases h : g.findObject? o.id with
  | none => simp [h]
  | some cur =>
    have hid : cur.id = o.id := g.findObject?_get_id o.id cur h
    simp [hid, h]

private theorem anyReplacement_eq_false_of_no_heal_wi (ab : StaticAbility)
    (p : Option Condition → StaticReplacementSpec → Bool)
    (hp : ∀ cond? sp, sp ≠ .healOtherDamageWhenDealt .self → p cond? sp = false)
    (hnoHeal : ∀ cond? spec, ab = .replacement cond? spec →
      StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten) :
    ab.anyReplacement p = false := by
  unfold StaticAbility.anyReplacement
  cases ab with
  | replacement cond? spec =>
    apply array_any_eq_false_of_forall_wi
    intro sp hsp
    by_cases heq : sp = .healOtherDamageWhenDealt .self
    · subst heq; exact absurd hsp (hnoHeal cond? spec rfl)
    · exact hp cond? sp heq
  | _ => rfl

private def damageExcessWi (g : Game) (o : GameObject) (srcEvent : EventObject)
    (amt : Nat) (deathtouch : Bool := false) : Nat :=
  g.computeDamageExcess o srcEvent amt deathtouch

private theorem damageExcessWi_eq (g : Game) (o : GameObject) (srcEvent : EventObject) (amt : Nat) :
    g.computeDamageExcess o srcEvent amt false = damageExcessWi g o srcEvent amt := rfl

/-- CR 702.80a / 120.3c / 120.3h: When the damaged permanent `o` is NOT a creature (for example, a
noncreature planeswalker or a battle), `Game.applyMarkedDamage` behaves identically with `infect = true`
(wither/infect) and `infect = false`—wither never places `-1 / -1` counters on noncreature permanents
while still removing planeswalker loyalty counters (CR 120.3c) and battle defense counters
(CR 120.3h). -/
theorem applyMarkedDamage_nonCreature_independent_of_wither (g : Game) (o : GameObject)
    (srcEvent : EventObject) (amt : Nat) (combat : Bool) (dmgCause : EventCause) (msg : String)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec → StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hnonCr :
      (g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))).isCreature o = false) :
    g.applyMarkedDamage o srcEvent amt combat dmgCause msg true =
      g.applyMarkedDamage o srcEvent amt combat dmgCause msg false := by
  unfold applyMarkedDamage
  by_cases hpos : amt > 0
  · simp only [hpos, ↓reduceIte]
    rw [array_any_eq_false_of_forall_wi (g.staticAbilities o) _ (fun ab hab =>
      anyReplacement_eq_false_of_no_heal_wi ab _
        (fun cond? sp hne => by cases sp with | healOtherDamageWhenDealt sc => (cases sc with | self => exact absurd rfl hne | _ => rfl) | _ => rfl)
        (hnoHeal ab hab))]
    simp only [Bool.false_eq_true, ↓reduceIte, hfind, Option.getD_some]
    rw [damageExcessWi_eq, hnonCr]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · simp [hpos]

/-- CR 702.80a / 120.3d / 108.4a: For a creature permanent `o` with `amt > 0`, no
`healOtherDamageWhenDealt` static replacement, and not a planeswalker or battle after counter
placement, `Game.applyMarkedDamage ... (infect := true)` (used for wither and/or infect) records
`GameEvent.damaged` and invokes `recordPutCounters o.id .minusOneMinusOne amt` (with `byPlayer`
set to the source's controller, or its owner if controllerless per CR 108.4a) WITHOUT recording
`GameEvent.damageMarked`. -/
theorem applyMarkedDamage_wither_creature_eq (g : Game) (o : GameObject) (srcEvent : EventObject)
    (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (hpos : amt > 0)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec → StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hcr :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      g1.isCreature o = true)
    (hnotPwB :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      (∀ cur, g2.findObject? o.id = some cur →
        (cur.isOnBattlefield && g2.isPlaneswalker cur) = false ∧
        (cur.isOnBattlefield && g2.isBattle cur) = false)) :
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    g.applyMarkedDamage o srcEvent amt combat dmgCause "" true =
      (g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))).recordPutCounters
        o.id .minusOneMinusOne amt (byPlayer := putter) (cause := some dmgCause) := by
  unfold applyMarkedDamage
  have hmsg : ("" : String).isEmpty = true := rfl
  simp only [hmsg, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hpos]
  rw [array_any_eq_false_of_forall_wi (g.staticAbilities o) _ (fun ab hab =>
    anyReplacement_eq_false_of_no_heal_wi ab _
      (fun cond? sp hne => by cases sp with | healOtherDamageWhenDealt sc => (cases sc with | self => exact absurd rfl hne | _ => rfl) | _ => rfl)
      (hnoHeal ab hab))]
  simp only [Bool.false_eq_true, ↓reduceIte, hfind, Option.getD_some]
  rw [damageExcessWi_eq]
  simp only [hcr, ↓reduceIte]
  cases hf2 : ((g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
      (excess := damageExcessWi g o srcEvent amt))).recordPutCounters
      o.id .minusOneMinusOne amt
      (byPlayer := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner))
      (cause := some dmgCause)).findObject? o.id with
  | none => rfl
  | some cur =>
    rcases hnotPwB cur hf2 with ⟨hnpw, hnb⟩
    simp only [hnpw, Bool.false_eq_true, ↓reduceIte]
    simp only [hf2, hnb, Bool.false_eq_true, ↓reduceIte]

/-- CR 108.4a / 120.3d / 702.80a,c: When a controllerless source in a non-battlefield, non-stack
zone (e.g. graveyard, exile, hand, or library: `srcEvent.controller = none`, `srcEvent.id = some sid`)
deals wither damage to creature `o`, `Game.applyMarkedDamage` attributes the `-1 / -1` counter
placement to `some srcEvent.owner`. -/
theorem applyMarkedDamage_wither_creature_otherZone_owner_eq (g : Game) (o : GameObject)
    (srcEvent : EventObject) (sid : ObjectId) (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (hnoCtrl : srcEvent.controller = none)
    (hsid : srcEvent.id = some sid)
    (hpos : amt > 0)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec → StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hcr :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      g1.isCreature o = true)
    (hnotPwB :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := some srcEvent.owner) (cause := some dmgCause)
      (∀ cur, g2.findObject? o.id = some cur →
        (cur.isOnBattlefield && g2.isPlaneswalker cur) = false ∧
        (cur.isOnBattlefield && g2.isBattle cur) = false)) :
    g.applyMarkedDamage o srcEvent amt combat dmgCause "" true =
      (g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))).recordPutCounters
        o.id .minusOneMinusOne amt (byPlayer := some srcEvent.owner) (cause := some dmgCause) := by
  have hput : srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner) =
      some srcEvent.owner := by
    simp [hnoCtrl, hsid]
  have h := applyMarkedDamage_wither_creature_eq g o srcEvent amt combat dmgCause hpos hnoHeal
    hfind hcr (by dsimp only; rw [hput]; exact hnotPwB)
  dsimp only at h
  rw [hput] at h
  exact h

/-- CR 120.3e (contrast with CR 702.80a / 120.3d): Under the same hypotheses with `infect = false`
(neither wither nor infect), `Game.applyMarkedDamage` records `GameEvent.damaged` followed by
`GameEvent.damageMarked` instead of putting `-1 / -1` counters. -/
theorem applyMarkedDamage_nonWither_creature_eq (g : Game) (o : GameObject) (srcEvent : EventObject)
    (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (hpos : amt > 0)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec → StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hcr :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      g1.isCreature o = true)
    (hnotPwB :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      let g2 := g1.record (GameEvent.damageMarked g1.turnNumber o.id amt (cause := dmgCause))
      (∀ cur, g2.findObject? o.id = some cur →
        (cur.isOnBattlefield && g2.isPlaneswalker cur) = false ∧
        (cur.isOnBattlefield && g2.isBattle cur) = false)) :
    g.applyMarkedDamage o srcEvent amt combat dmgCause "" false =
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      g1.record (GameEvent.damageMarked g1.turnNumber o.id amt (cause := dmgCause)) := by
  unfold applyMarkedDamage
  have hmsg : ("" : String).isEmpty = true := rfl
  simp only [hmsg, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hpos]
  rw [array_any_eq_false_of_forall_wi (g.staticAbilities o) _ (fun ab hab =>
    anyReplacement_eq_false_of_no_heal_wi ab _
      (fun cond? sp hne => by cases sp with | healOtherDamageWhenDealt sc => (cases sc with | self => exact absurd rfl hne | _ => rfl) | _ => rfl)
      (hnoHeal ab hab))]
  simp only [Bool.false_eq_true, ↓reduceIte, hfind, Option.getD_some]
  rw [damageExcessWi_eq]
  simp only [hcr, ↓reduceIte]
  cases hf2 : ((g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
      (excess := damageExcessWi g o srcEvent amt))).record
      (GameEvent.damageMarked (g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))).turnNumber
        o.id amt (cause := dmgCause))).findObject? o.id with
  | none => rfl
  | some cur =>
    rcases hnotPwB cur hf2 with ⟨hnpw, hnb⟩
    simp only [hnpw, Bool.false_eq_true, ↓reduceIte]
    simp only [hf2, hnb, Bool.false_eq_true, ↓reduceIte]

/-- CR 120.3c–d / 702.80a: When a permanent `o` is BOTH a creature AND a planeswalker (e.g. an
animated planeswalker), wither damage BOTH calls `recordPutCounters ... .minusOneMinusOne amt`
(no marked damage) AND removes `min amt loyalty` loyalty counters when `min amt loyalty > 0`. -/
theorem applyMarkedDamage_wither_creature_planeswalker_removes_loyalty (g : Game) (o : GameObject)
    (srcEvent : EventObject) (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (hpos : amt > 0)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec → StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hcr :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      g1.isCreature o = true)
    (cur : GameObject)
    (hf2 :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.findObject? o.id = some cur)
    (hcurBf : cur.isOnBattlefield = true)
    (hcurPw :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.isPlaneswalker cur = true)
    (hloyPos : min amt (cur.status.counterCount .loyalty) > 0)
    (hnoKeepOne :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.keepOneLoyaltyOnFatalDamage cur = false)
    (hnotBattle :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      let g3 := g2.recordRemoveCounters cur.id .loyalty (min amt (cur.status.counterCount .loyalty))
        (noActor := true) (cause := some dmgCause)
      ∀ curB, g3.findObject? o.id = some curB → (curB.isOnBattlefield && g3.isBattle curB) = false) :
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    g.applyMarkedDamage o srcEvent amt combat dmgCause "" true =
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.recordRemoveCounters cur.id .loyalty (min amt (cur.status.counterCount .loyalty))
        (noActor := true) (cause := some dmgCause) := by
  unfold applyMarkedDamage
  have hmsg : ("" : String).isEmpty = true := rfl
  simp only [hmsg, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hpos]
  rw [array_any_eq_false_of_forall_wi (g.staticAbilities o) _ (fun ab hab =>
    anyReplacement_eq_false_of_no_heal_wi ab _
      (fun cond? sp hne => by cases sp with | healOtherDamageWhenDealt sc => (cases sc with | self => exact absurd rfl hne | _ => rfl) | _ => rfl)
      (hnoHeal ab hab))]
  simp only [Bool.false_eq_true, ↓reduceIte, hfind, Option.getD_some]
  rw [damageExcessWi_eq]
  simp only [hcr, ↓reduceIte, hf2, hcurBf, hcurPw, hnoKeepOne, Bool.and_false, Bool.false_eq_true, Bool.and_self, hloyPos]
  cases hf3 : (((g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
      (excess := damageExcessWi g o srcEvent amt))).recordPutCounters
      o.id .minusOneMinusOne amt
      (byPlayer := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner))
      (cause := some dmgCause)).recordRemoveCounters cur.id .loyalty
      (min amt (cur.status.counterCount .loyalty)) (noActor := true) (cause := some dmgCause)).findObject? o.id with
  | none => rfl
  | some curB =>
    have hnb := hnotBattle curB hf3
    simp only [hnb, Bool.false_eq_true, ↓reduceIte]

/-- CR 120.3d / 120.3h / 702.80a: When a permanent `o` is BOTH a creature AND a battle (and not a
planeswalker), wither damage BOTH calls `recordPutCounters ... .minusOneMinusOne amt` (no marked
damage) AND removes `min amt defense` defense counters when `min amt defense > 0`. -/
theorem applyMarkedDamage_wither_creature_battle_removes_defense (g : Game) (o : GameObject)
    (srcEvent : EventObject) (amt : Nat) (combat : Bool) (dmgCause : EventCause)
    (hpos : amt > 0)
    (hnoHeal : ∀ ab ∈ g.staticAbilities o, ∀ cond? spec,
      ab = .replacement cond? spec → StaticReplacementSpec.healOtherDamageWhenDealt .self ∉ spec.flatten)
    (hfind : g.findObject? o.id = some o)
    (hcr :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      g1.isCreature o = true)
    (cur : GameObject)
    (hf2 :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.findObject? o.id = some cur)
    (hcurBf : cur.isOnBattlefield = true)
    (hnotPw :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.isPlaneswalker cur = false)
    (hcurBattle :
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.isBattle cur = true)
    (hdefPos : min amt (cur.status.counterCount .defense) > 0) :
    let putter := srcEvent.controller.orElse (fun _ => srcEvent.id.map fun _ => srcEvent.owner)
    g.applyMarkedDamage o srcEvent amt combat dmgCause "" true =
      let g1 := g.record (GameEvent.damaged g.turnNumber srcEvent (g.snapshot o) amt combat (cause := dmgCause)
        (excess := damageExcessWi g o srcEvent amt))
      let g2 := g1.recordPutCounters o.id .minusOneMinusOne amt
        (byPlayer := putter) (cause := some dmgCause)
      g2.recordRemoveCounters cur.id .defense (min amt (cur.status.counterCount .defense))
        (noActor := true) (cause := some dmgCause) := by
  unfold applyMarkedDamage
  have hmsg : ("" : String).isEmpty = true := rfl
  simp only [hmsg, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hpos]
  rw [array_any_eq_false_of_forall_wi (g.staticAbilities o) _ (fun ab hab =>
    anyReplacement_eq_false_of_no_heal_wi ab _
      (fun cond? sp hne => by cases sp with | healOtherDamageWhenDealt sc => (cases sc with | self => exact absurd rfl hne | _ => rfl) | _ => rfl)
      (hnoHeal ab hab))]
  simp only [Bool.false_eq_true, ↓reduceIte, hfind, Option.getD_some]
  rw [damageExcessWi_eq]
  simp only [hcr, ↓reduceIte, hf2, hcurBf, hnotPw, Bool.and_false, Bool.false_eq_true]
  simp only [hcurBattle, Bool.and_self, hdefPos, ↓reduceIte]

/-- CR 101.2 / 120.3d / 702.80a: When a creature cannot have `-1 / -1` counters put on it
(`g.cantHaveCountersPutOn o .minusOneMinusOne = true`, e.g. *Solemnity* / *Melira*),
`replaceCountersPutChoice` produces count `0` with no interactive choice. -/
theorem replaceCountersPutChoice_cantHaveMinusOne (g : Game) (o : GameObject) (n : Nat)
    (putter : Option PlayerId) (entersWith : Bool) (entering : Option GameObject)
    (applied : Array ReplacementId) (cause : Option EventCause) (order : Array ReplacementId)
    (preBf : Option (Array GameObject)) (originStackId? : Option ObjectId)
    (hcant : g.cantHaveCountersPutOn o .minusOneMinusOne = true) :
    g.replaceCountersPutChoice o .minusOneMinusOne n putter entersWith entering applied cause
        order preBf originStackId? =
      (0, applied, cause, none, order) := by
  unfold replaceCountersPutChoice
  simp [hcant]

/-- CR 101.2 / 120.3d / 702.80a: When `g.sbaPaused = false`, `g.findObject? o.id = some o`, and
`g.cantHaveCountersPutOn o .minusOneMinusOne = true`, `recordPutCounters o.id .minusOneMinusOne n`
is an exact no-op (zero `-1 / -1` counters placed, and `applyMarkedDamage` still records
`GameEvent.damaged` without marking any damage on the creature). -/
theorem recordPutCounters_minusOneMinusOne_cantHave_noop (g : Game) (o : GameObject) (n : Nat)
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
    rw [replaceCountersPutChoice_cantHaveMinusOne g o n _ false none #[] cause g.replacementOrder none none hcant]
    simp [consumeReplacementOrder]

private theorem counterKind_beq_minusOne_false_wi (k : CounterKind)
    (h : k ≠ .minusOneMinusOne) : (k == .minusOneMinusOne) = false := by
  cases k <;> first | exact absurd rfl h | rfl

/-- CR 702.80a / 120.3d / 616.1: When `n > 0`, `g.sbaPaused = false`, `g.findObject? o.id = some o`,
`replaceCountersPutChoice` yields modified count `n' > 0` with no interactive choice and no
remaining order-consuming replacements (`applied = #[]`), and no `.whileSourceHasCounter`
control/copy effect watches `(o.id, .minusOneMinusOne)`, `recordPutCounters` records exact
`GameEvent.counters g.turnNumber (some srcCtrl) (g.snapshot o) .minusOneMinusOne n' (cause := finalCause)`
attributed to `some srcCtrl` (CR 702.80a: "causes that source's controller to put that many -1 / -1
counters on that creature"). -/
theorem recordPutCounters_minusOneMinusOne_direct (g : Game) (o : GameObject) (n n' : Nat)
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
  rw [array_any_eq_false_of_forall_wi g.activeEffects _ (fun p hp => by
    rcases hnoWhile p hp with ⟨hnc, hncp⟩
    cases he : p.2 with
    | layered sc eff dur =>
      cases eff with
      | control pl =>
        cases dur with
        | whileSourceHasCounter s k =>
          by_cases hk : k = .minusOneMinusOne
          · subst hk; exact absurd he (hnc sc pl s)
          · have hk' := counterKind_beq_minusOne_false_wi k hk
            simp [hk']
        | _ => rfl
      | copy vals =>
        cases dur with
        | whileSourceHasCounter s k =>
          by_cases hk : k = .minusOneMinusOne
          · subst hk; exact absurd he (hncp sc vals s)
          · have hk' := counterKind_beq_minusOne_false_wi k hk
            simp [hk']
        | _ => rfl
      | _ => rfl
    | _ => rfl)]
  have hnotTime : (CounterKind.minusOneMinusOne == CounterKind.time) = false := rfl
  simp [hnotTime]

/-- CR 702.80a / 120.3d: Inside `Game.markDamageOn` (for both combat `combat = true` and noncombat
`combat = false` damage), when `o.isOnBattlefield = true`, `replaced = some rep` has no choice,
no prevention, no shield removal, no redirection, no counter riders, and `damageSourceHasWither = true`
(whether or not the source also has Infect—combining wither and infect via `||` without doubling,
CR 120.3d), `markDamageOn` calls `applyMarkedDamage` with `infect := true` inside `g.withBatch`. -/
theorem markDamageOn_wither_calls_applyMarkedDamage (g : Game) (o : GameObject) (n : Int)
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
    (hwither :
      let resolvedSnap := g.refreshOrKeepDamageSnapshot srcSnap
      let resolvedSrc? := srcObj?.orElse (fun _ => g.damageSourceObjFromSnapshot? (some resolvedSnap))
        |>.orElse (fun _ => g.resolvingMovedDamageSource?)
      let srcEvent : EventObject :=
        { resolvedSnap with
          keywords := if deathtouch then KeywordAbility.add resolvedSnap.keywords Keyword.deathtouch
                      else resolvedSnap.keywords }
      g.damageSourceHasWither resolvedSrc? srcEvent = true) :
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
  dsimp only at hwither ⊢
  rw [hwither, Bool.or_true]
  congr 1
  funext g1
  rw [findObject?_getD_idem_wi]

/-- CR 615.1 / 615.6 / 702.80a: When preventable damage (`n > 0`, `!unpreventable`) is fully
prevented (`rep.prevented = true`, `rep.shieldRemoved = false`, no counter/deal-back riders),
`Game.markDamageOn` takes the prevention branch and NEVER calls `applyMarkedDamage`—zero `-1 / -1`
counters are placed even when `damageSourceHasWither = true`. -/
theorem markDamageOn_prevented_no_wither_counters (g : Game) (o : GameObject) (n : Int)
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

/-- CR 122.1c / 702.80a: When preventable damage (`n > 0`, `!unpreventable`) is prevented by a
shield counter (`rep.shieldRemoved = true`), `Game.markDamageOn` removes one shield counter and
NEVER calls `applyMarkedDamage`—zero `-1 / -1` counters are placed even when
`damageSourceHasWither = true`. -/
theorem markDamageOn_shieldCounter_prevents_wither (g : Game) (o : GameObject) (n : Int)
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
  rw [findObject?_getD_idem_wi]

/-- CR 702.80a: Combat damage dealt to a creature (`Game.dealCombatStepToCreature`) routes directly
through `Game.markDamageOn` with `combat := true`, `source := some (g.snapshot src)`, and
`sourceObj := some src`, so a live battlefield source with wither deals combat damage to creatures
as `-1 / -1` counters. -/
theorem dealCombatStepToCreature_calls_markDamageOn (g : Game)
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

/-- CR 701.14a / 702.80a: Fight damage (`Game.dealFightDamage`) routes through `Game.dealDamageFrom`
with `source := some src` (and hence `dealDamageToPermanentCore` → `markDamageOn`), so fighting
creatures with wither deal their fight damage as `-1 / -1` counters. -/
theorem dealFightDamage_eq_dealDamageFrom (g : Game) (src dest : GameObject)
    (cause : Option EventCause) (amount : Option Nat) :
    g.dealFightDamage src dest cause amount =
      g.dealDamageFrom (g.name src) dest (Int.ofNat (amount.getD (g.power src).toNat))
        (source := some src) (cause := cause) := rfl

/-- CR 702.80a,c: Noncombat spell/ability permanent damage (`Game.dealDamageToPermanent`) with
`g.sbaPaused = false` routes directly into `Game.dealDamageToPermanentCore` (resolving both
live and departed LKI damage sources). -/
theorem dealDamageToPermanent_calls_core (g : Game) (o : GameObject) (n : Int)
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

/-- CR 702.80a,c: Named-source noncombat/fight permanent damage (`Game.dealDamageFrom`) with
`g.sbaPaused = false` routes directly into `Game.dealDamageToPermanentCore`. -/
theorem dealDamageFrom_calls_core (g : Game) (sourceName : String) (o : GameObject) (n : Int)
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

/-- CR 702.80a / 120.3d: Noncombat permanent damage in `Game.dealDamageToPermanentCore` (with
`namedSource? = none`, `suppressLifelink = true`, no interactive replacement choice, and no
order/finite-prevention consumption) routes directly into `Game.markDamageOn` inside
`g.withBatch`. -/
theorem dealDamageToPermanentCore_unnamed_calls_markDamageOn (g : Game) (o : GameObject) (n : Int)
    (deathtouch : Bool) (srcObj? : Option GameObject) (srcEvent? : Option EventObject)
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

/-- CR 702.80a / 120.3a: Combat damage dealt to a player (`Game.dealCombatStepToPlayerDealt`) checks
only `damageSourceHasInfect` (and `srcEvent.toxic`), NEVER `damageSourceHasWither`. When the
combat-damage source lacks Infect (`damageSourceHasInfect = false`) and has `toxic = 0`—even when
it has Wither (`damageSourceHasWither = true`)—dealing positive unprevented combat damage to a
player causes normal life loss (no poison counters). -/
theorem dealCombatStepToPlayerDealt_wither_without_infect_life_loss (g : Game)
    (dealtBySrc : Std.HashMap ObjectId (Nat × Option EventObject))
    (fs : Bool) (evBefore : Nat) (src : GameObject) (srcEvent : EventObject)
    (defn : PlayerId) (defnName : String) (rep : DamageReplacementResult)
    (hnoPrevAmt : rep.preventedAmount = 0)
    (hpos : rep.amount > 0)
    (hnoInf : g.damageSourceHasInfect (some src) srcEvent = false)
    (hnoPlayerInf : g.damageToPlayerAsInfectPreBatch defn = false)
    (_hwither : g.damageSourceHasWither (some src) srcEvent = true)
    (hnoTox : srcEvent.toxic = 0)
    (hlifeOk :
      let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
      let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dealtCause))
      let rl := g1.replaceLifeLossAmount defn rep.amount.toNat dealtCause
      let g2 :=
        if rl.1 > 0 then
          g1.record (GameEvent.life g1.turnNumber defn rl.1 false true true (cause := rl.2))
        else g1
      g1.playerLifeTotalCantChange defn = false ∧
      g1.playerCantLoseLife defn = false ∧
      g1.damageReducesLifeToAtLeastOne defn = false ∧
      g2.damageReducesLifeToAtLeastOne defn = false) :
    let dealtCause := rep.cause.getD (.turnBased (.dealCombatDamage fs))
    let g1 := g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true (cause := dealtCause))
    let rl := g1.replaceLifeLossAmount defn rep.amount.toNat dealtCause
    let g2 :=
      if rl.1 > 0 then
        g1.record (GameEvent.life g1.turnNumber defn rl.1 false true true (cause := rl.2))
      else g1
    let defnLife := (g2.findPlayer? defn).map (·.life) |>.getD 0
    let g3 :=
      if src.status.blocked then
        g2.logMsg s!"{g2.name src} tramples for {rep.amount} to {defnName} ({defnLife} life)"
      else
        g2.logMsg s!"{g2.name src} deals {rep.amount} combat damage to {defnName} ({defnLife} life)"
    (g.dealCombatStepToPlayerDealt dealtBySrc fs evBefore src srcEvent defn defnName rep).1 = g3 := by
  unfold dealCombatStepToPlayerDealt
  rcases hlifeOk with ⟨hcantCh, hcantLose, hnoClamp1, hnoClamp2⟩
  dsimp only at hcantCh hcantLose hnoClamp1 hnoClamp2 ⊢
  simp only [Id.run, hnoPrevAmt, Nat.lt_irrefl, ↓reduceIte, hnoInf, hnoPlayerInf, Bool.false_or,
    hpos, hcantCh, hcantLose,
    hnoClamp1, Bool.false_eq_true, hnoTox, decide_true, decide_false, Bool.and_false,
    Bool.not_false, Bool.and_self]
  revert hnoClamp2
  cases hrl : (g.record (GameEvent.damagedPlayer g.turnNumber srcEvent defn rep.amount.toNat true
      (cause := rep.cause.getD (.turnBased (.dealCombatDamage fs))))).replaceLifeLossAmount
      defn rep.amount.toNat (rep.cause.getD (.turnBased (.dealCombatDamage fs))) with
  | mk lossAmt0 lossCause =>
    intro hnoClamp2
    dsimp only at hnoClamp2 ⊢
    by_cases hloss : lossAmt0 > 0
    · simp only [hloss, ↓reduceIte] at hnoClamp2 ⊢
      simp only [hnoClamp2, Bool.false_eq_true, ↓reduceIte]
      cases src.status.blocked <;>
        simp only [Bool.false_eq_true, ↓reduceIte, pure] <;>
        split <;> rfl
    · simp only [hloss, ↓reduceIte] at hnoClamp2 ⊢
      cases src.status.blocked <;>
        simp only [Bool.false_eq_true, ↓reduceIte, pure] <;>
        split <;> rfl

/-- CR 702.80a / 120.3a: In `Game.dealDamageToPlayer`, `damageSourceHasWither` is never consulted
(only `damageSourceHasInfect`). Adding `Keyword.wither` to a non-Infect source never turns
`Game.damageSourceHasInfect` true. -/
theorem damageSourceHasInfect_independent_of_wither (g : Game) (srcEvent : EventObject)
    (hnoInf : KeywordAbility.hasSimple srcEvent.keywords (.mechanic .infect) = false) :
    g.damageSourceHasInfect none
        { srcEvent with keywords := KeywordAbility.add srcEvent.keywords Keyword.wither } = false := by
  unfold damageSourceHasInfect
  simp only [Option.bind_none, Option.any_none, Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (KeywordAbility.add_hasSimple_iff (.mechanic .infect) srcEvent.keywords Keyword.wither).mp h with
    h1 | h2
  · rw [hnoInf] at h1; cases h1
  · cases h2

private theorem withBatch_congr_wi (g : Game) (c : Option EventCause) (f1 f2 : Game → Game)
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

/-- CR 702.80a / 120.3a: Noncombat damage dealt to a player (`Game.dealDamageToPlayer`) by a source
`src` with Wither (and without Infect) never places poison counters; under clean unprevented positive
damage (`rep.amount > 0`, `suppressLifelink = true`, no redirect/prevention/life-lock), it records
`GameEvent.damagedPlayer` followed by normal `GameEvent.life` loss inside `g.withBatch`. -/
theorem dealDamageToPlayer_wither_without_infect_life_loss (g : Game) (pid : PlayerId) (n : Int)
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
    (hnoInfPre : g.damageSourceHasInfect (some src) srcSnap = false ∧ g.damageToPlayerAsInfect pid = false)
    (hnoInf : ∀ (cb : Option (BatchId × Option EventCause)) (ob : OpenBatchSnapshot) (q : Bool),
      let g0 := { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }
      let srcEvent := g0.refreshOrKeepDamageSnapshot srcSnap
      let dmgCause :=
        g0.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (if (g0.findLiveSourceObject? src.id).isSome then g0.controllerOf src
            else srcEvent.controller).orElse (fun _ => srcEvent.controller))
      let g1 := g0.record (GameEvent.damagedPlayer g0.turnNumber srcEvent pid rep.amount.toNat false
        (cause := dmgCause))
      g1.damageSourceHasInfect (some src) srcEvent = false ∧
      g1.damageToPlayerAsInfect pid = false)
    (_hwither : g.damageSourceHasWither (some src) srcSnap = true)
    (hlifeOk : ∀ (cb : Option (BatchId × Option EventCause)) (ob : OpenBatchSnapshot) (q : Bool),
      let g0 := { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }
      let srcEvent := g0.refreshOrKeepDamageSnapshot srcSnap
      let dmgCause :=
        g0.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
          (fallbackCtrl := (if (g0.findLiveSourceObject? src.id).isSome then g0.controllerOf src
            else srcEvent.controller).orElse (fun _ => srcEvent.controller))
      let g1 := g0.record (GameEvent.damagedPlayer g0.turnNumber srcEvent pid rep.amount.toNat false
        (cause := dmgCause))
      g1.playerLifeTotalCantChange pid = false ∧
      g1.playerCantLoseLife pid = false ∧
      g1.damageReducesLifeToAtLeastOne pid = false) :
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
        let rl := g.replaceLifeLossAmount pid rep.amount.toNat dmgCause
        let g :=
          if rl.1 > 0 then
            g.record (GameEvent.life g.turnNumber pid rl.1 false true false (cause := rl.2))
          else g
        let curLife := (g.findPlayer? pid).map (·.life) |>.getD (pl.life - (rl.1 : Int))
        g.logMsg s!"{pl.name} is dealt {rep.amount} damage ({curLife} life)" := by
  unfold dealDamageToPlayer applyResolvedDamageToPlayer
  have hne0 : (rep.amount == 0) = false := by
    have : rep.amount ≠ 0 := by omega
    simp [beq_false_of_ne, this]
  simp only [Option.orElse_some, Option.map_some, hsnapIdem, Bool.false_and, Bool.not_false,
    hnotPaused, Bool.false_eq_true, ↓reduceIte, hstill, Bool.not_true, hpl, hrep, hchoice,
    hnoInfPre.1, hnoInfPre.2, Option.getD_some, Bool.false_or, ite_self,
    hnoApp, hnoCons, hnoConsRedir, consumeReplacementOrder, consumeFinitePreventions,
    consumeFiniteRedirects, Array.isEmpty_empty,
    Bool.or_true, hnoRedir, hnoRedirP, hnoSplitRedir, Option.bind_none, Option.filter, hnoPutSrc, hnoMill, hnoDrawHalf,
    applyDrawHalfSpecs_empty, Array.foldl_empty, hnoPrev, hne0, Option.isSome_some,
    Bool.and_false, Bool.false_and, Bool.and_true, decide_eq_true_eq]
  apply withBatch_congr_wi
  intro cb ob q
  rcases hnoInf cb ob q with ⟨hinf, hplayerInf⟩
  rcases hlifeOk cb ob q with ⟨hcantCh, hcantLose, hnoClamp⟩
  dsimp only at hinf hplayerInf hcantCh hcantLose hnoClamp ⊢
  simp only [Option.bind_some, hpos, ↓reduceIte, hinf, hplayerInf, Bool.false_or,
    Bool.false_and, Bool.false_eq_true, hcantCh, hcantLose, hnoClamp, Bool.and_false,
    clampDamageLifeLossWithBase, Bool.not_false]
  let g0 : Game := { g with currentBatch := cb, openBatch := ob, openBatchSuppressInteractive := q }
  let srcEvent := g0.refreshOrKeepDamageSnapshot srcSnap
  let dmgCause :=
    g0.resolveOptionalCause rep.cause (fallbackSrc := srcEvent.id)
      (fallbackCtrl := (if (g0.findLiveSourceObject? src.id).isSome then g0.controllerOf src
        else srcEvent.controller).orElse (fun _ => srcEvent.controller))
  cases hrl : (g0.record (GameEvent.damagedPlayer g0.turnNumber srcEvent pid rep.amount.toNat false
      (cause := dmgCause))).replaceLifeLossAmount pid rep.amount.toNat dmgCause with
  | mk lossAmt0 lossCause =>
    dsimp only
    by_cases hl : lossAmt0 > 0 <;> simp [hl]

/-! ### 8. CR 702.80a / CR 120.3d–e / CR 120.6 / CR 122.1a / CR 514.2 / CR 613.4c–d / CR 702.2b / CR 702.12b / CR 704.5f,g,h,q — State Reducers, Layer 7c–7d P/T, Cleanup Persistence & SBAs -/

private theorem setCounterEventIdx_status_wi (o : GameObject) (k : CounterKind) (idx : Nat) :
    (o.setCounterEventIdx k idx).status = o.status := by
  unfold GameObject.setCounterEventIdx
  split <;> rfl

private theorem findEventObjectIdx?_lt_wi (g : Game) (id? : Option ObjectId) (i : Nat)
    (h : findEventObjectIdx? g id? = some i) : i < g.objects.size :=
  g.option_bind_findObjectIdx?_lt id? i h

/-- CR 122.1 / 120.3d / 702.80a: Applying `applyPermanentCounterEvent` for
`(.object eo, .minusOneMinusOne, .put n)` when `findEventObjectIdx? g eo.id = some i` increases
`status.minusOneMinusOne` at index `i` by exact `n`, leaves `status.damage` strictly unchanged,
preserves every other counter kind `k ≠ .minusOneMinusOne`, preserves `objects.size`, `players`,
`activeEffects`, and leaves every other object `j ≠ i` unchanged. -/
theorem applyPermanentCounterEvent_put_minusOneMinusOne (g : Game) (eo : EventObject)
    (n : Nat) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := applyPermanentCounterEvent g (.object eo) .minusOneMinusOne (.put n) evIdx?
    have hi : i < g.objects.size := findEventObjectIdx?_lt_wi g eo.id i hfind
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
  have hi : i < g.objects.size := findEventObjectIdx?_lt_wi g eo.id i hfind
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
          simp [setCounterEventIdx_status_wi, Status.minusOneMinusOne, Status.applyCounterDelta,
            CounterBag.add_count]
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none => rfl
      | some idx =>
        dsimp only
        split <;> simp [setCounterEventIdx_status_wi, Status.applyCounterDelta]
    · intro k hk
      simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none =>
        simp [Status.counterCount, Status.applyCounterDelta, CounterBag.add_count, hk]
      | some idx =>
        dsimp only
        split <;>
          simp [setCounterEventIdx_status_wi, Status.counterCount, Status.applyCounterDelta,
            CounterBag.add_count, hk]
    · intro j hj hj' hne
      simp only [Game.setObjectAt]
      exact Array.getElem_set_ne hi hj (Ne.symm hne)
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

private theorem setObjectAt_findObjectIdx?_wi (g : Game) (i : Nat) (o : GameObject)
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

private theorem applyPermanentCounterEvent_put_findEventObjectIdx?_wi (g : Game)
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
      rw [setObjectAt_findObjectIdx?_wi]
      exact hidx
    next h' => exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 120.3d / 702.80a: Sequential wither damage events placing `ns : List Nat` `-1 / -1` counters on
the same creature at index `i` accumulate additively to exact `ns.sum` `-1 / -1` counters while
leaving `status.damage` strictly unchanged. -/
theorem applyPermanentCounterEvent_put_minusOneMinusOne_foldl (ns : List Nat) (g : Game)
    (eo : EventObject) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := ns.foldl (fun acc n =>
      applyPermanentCounterEvent acc (.object eo) .minusOneMinusOne (.put n) evIdx?) g
    have hi : i < g.objects.size := findEventObjectIdx?_lt_wi g eo.id i hfind
    findEventObjectIdx? g' eo.id = some i ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.minusOneMinusOne =
        (g.objects[i]'hi).status.minusOneMinusOne + ns.sum ∧
      (g'.objects[i]'hi').status.damage = (g.objects[i]'hi).status.damage := by
  induction ns generalizing g with
  | nil =>
    exact ⟨hfind, findEventObjectIdx?_lt_wi g eo.id i hfind, by simp, rfl⟩
  | cons n rest ih =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt_wi g eo.id i hfind
    let g1 := applyPermanentCounterEvent g (.object eo) .minusOneMinusOne (.put n) evIdx?
    have hstep := applyPermanentCounterEvent_put_minusOneMinusOne g eo n evIdx? i hfind
    have hfind1 : findEventObjectIdx? g1 eo.id = some i :=
      applyPermanentCounterEvent_put_findEventObjectIdx?_wi g eo .minusOneMinusOne n evIdx? i hfind
    rcases ih g1 hfind1 with ⟨hfind2, hi2, hminus2, hdmg2⟩
    rcases hstep with ⟨_, _, _, hi1, hminus1, hdmg1, _, _⟩
    refine ⟨hfind2, hi2, ?_, ?_⟩
    · simp only [List.foldl_cons, List.sum_cons]
      rw [hminus2, hminus1]
      omega
    · simp only [List.foldl_cons]
      exact hdmg2.trans hdmg1

/-- CR 120.3e (contrast with CR 702.80a / 120.3d): Normal marked damage
(`applyDamageEvent g (.marked oid amt)`) increases `status.damage` by exact `(amt : Int)` while
leaving `status.minusOneMinusOne` (and all counters) untouched. -/
theorem applyDamageEvent_marked_preserves_minusOneMinusOne (g : Game) (oid : ObjectId) (amt : Nat)
    (i : Nat) (hfind : g.findObjectIdx? oid = some i) :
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
`objects` unchanged; paired with `applyMarkedDamage_wither_creature_eq` under CR 702.80a / 120.3d,
where wither creature damage records `GameEvent.damaged` and `-1 / -1` counters without
`GameEvent.damageMarked`). -/
theorem wither_and_deathtouch_sets_deathtouchDealtSinceLastSba (g : Game) (batchId : BatchId)
    (turn : Nat) (srcEo oSnap : EventObject) (oid : ObjectId) (amt : Nat) (combat : Bool)
    (dmgCause : EventCause)
    (hid : oSnap.id = some oid)
    (hpos : amt > 0)
    (hdt : KeywordAbility.hasDeathtouch srcEo.keywords = true)
    (_hwither : KeywordAbility.hasWither srcEo.keywords = true) :
    let g1 := (g.applySingleRulesEventInBatch batchId
      (GameEvent.damaged turn srcEo oSnap amt combat (cause := dmgCause))).1
    g1.deathtouchDealtSinceLastSba oid = true ∧ g1.objects = g.objects := by
  have hres := applySingleRulesEventInBatch_damaged_objects g batchId turn srcEo oSnap amt combat dmgCause
  rcases hres with ⟨hobjs, _, _, _, _, _, _, _, hevs, hch⟩
  let res := g.applySingleRulesEventInBatch batchId
    (GameEvent.damaged turn srcEo oSnap amt combat (cause := dmgCause))
  let pkt : DamagePacket :=
    { source := srcEo, recipient := .permanent oSnap, amount := amt, combat := combat }
  exact ⟨deathtouchDealtSinceLastSba_of_last_dealt_pos res.1 oid g.events res.2 #[pkt] pkt oSnap
    hevs hch (by simp [pkt]) hpos hdt rfl hid, hobjs⟩

/-- CR 702.80a / CR 122.1a / CR 613.4c–d: `-1 / -1` counters placed by Wither subtract
`(o.status.minusOneMinusOne : Int)` from BOTH power and toughness in Layer 7c BEFORE any
Layer 7d P/T-switching effect (`snapshotPT`, `power`, `toughness`). -/
theorem snapshotPT_wither_layer7c_7d (g : Game) (o : GameObject)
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

private def clearDamageOneStep_wi (acc : Game) (id : ObjectId) : Game :=
  match h : acc.findObjectIdx? id with
  | some i =>
    have hi : i < acc.objects.size := acc.findObjectIdx?_lt id i h
    let o := acc.objects[i]
    acc.setObjectAt i { o with status := { o.status with damage := 0 } } hi rfl rfl
  | none => acc

private theorem clearDamageOneStep_preserves_counters_wi (acc : Game) (id : ObjectId)
    (j : Nat) (hj : j < acc.objects.size) :
    let acc1 := clearDamageOneStep_wi acc id
    ∃ hj1 : j < acc1.objects.size,
      (acc1.objects[j]'hj1).status.minusOneMinusOne = (acc.objects[j]'hj).status.minusOneMinusOne ∧
      (acc1.objects[j]'hj1).status.counters = (acc.objects[j]'hj).status.counters := by
  unfold clearDamageOneStep_wi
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

/-- CR 702.80a / CR 120.6 / CR 514.2: Clearing marked damage at the cleanup step
(`applyDamageEvent g (.markedCleared oids)`) resets `status.damage` to `0` while preserving every
`-1 / -1` counter placed by Wither on every object (wither damage persists permanently as `-1 / -1`
counters across turns). -/
theorem applyDamageEvent_markedCleared_preserves_minusOneMinusOne (g : Game)
    (oids : Array ObjectId) (j : Nat) (hj : j < g.objects.size) :
    let g' := applyDamageEvent g (.markedCleared oids)
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.minusOneMinusOne = (g.objects[j]'hj).status.minusOneMinusOne ∧
      (g'.objects[j]'hj').status.counters = (g.objects[j]'hj).status.counters := by
  unfold applyDamageEvent
  dsimp only
  rw [← Array.foldl_toList]
  change
    let g' := oids.toList.foldl clearDamageOneStep_wi g
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.minusOneMinusOne = (g.objects[j]'hj).status.minusOneMinusOne ∧
      (g'.objects[j]'hj').status.counters = (g.objects[j]'hj).status.counters
  suffices ∀ (xs : List ObjectId) (acc : Game) (hjAcc : j < acc.objects.size),
      let acc' := xs.foldl clearDamageOneStep_wi acc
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
    rcases clearDamageOneStep_preserves_counters_wi acc oid j hjAcc with ⟨hj1, hm1, hc1⟩
    rcases ih (clearDamageOneStep_wi acc oid) hj1 with ⟨hj2, hm2, hc2⟩
    exact ⟨hj2, hm2.trans hm1, hc2.trans hc1⟩

/-- CR 514.2 / CR 702.80a: Expiring continuous effects at cleanup does not touch `g.objects`, so
`-1 / -1` counters placed by Wither persist across turns. -/
theorem applyContinuousEffectEvent_expired_preserves_objects_wither (g : Game) (eid : EffectId) :
    (g.applyContinuousEffectEvent (.expired eid)).objects = g.objects := by
  unfold applyContinuousEffectEvent
  dsimp only
  split <;> rfl

/-- CR 702.80a / CR 702.12b / CR 704.5f: When `-1 / -1` counters placed by Wither reduce a
battlefield creature's toughness to `0` or less (`g.toughness o ≤ 0`), `SbaCreatureVictimsSpec`
schedules `o` for `sba = .zeroOrLessToughness` with `verb = some .put` (NOT destruction)—so even
an Indestructible creature (`g.hasIndestructible o = true`) is put into its owner's graveyard. -/
theorem SbaCreatureVictimsSpec.wither_zero_toughness_bypasses_indestructible {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (hcr : g.isCreature o = true) (htle : g.toughness o ≤ 0)
    (_hind : g.hasIndestructible o = true) :
    ∃ m ∈ victims,
      m.objectId = o.id ∧ m.sba = .zeroOrLessToughness ∧ m.verb = some .put :=
  hspec.zeroToughness_included o hbf hcr htle

/-- CR 702.80a / CR 704.5f–h (under `Game.DistinctObjectIds`): When Wither places `-1 / -1` counters
without marking damage (`o.status.damage = 0`), leaving the creature with positive toughness
(`0 < g.toughness o`) and no deathtouch damage (`g.deathtouchDealtSinceLastSba o.id = false`),
neither CR 704.5f nor CR 704.5g nor CR 704.5h schedules `o` in SBA `victims`. -/
theorem SbaCreatureVictimsSpec.wither_surviving_zero_damage_not_victim {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (hdist : DistinctObjectIds g.objects)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (htpos : 0 < g.toughness o)
    (hzeroDmg : o.status.damage = 0)
    (hnoDt : g.deathtouchDealtSinceLastSba o.id = false)
    (hbfSub : ∀ x ∈ g.battlefield, x ∈ g.objects) :
    ∀ m ∈ victims, m.objectId ≠ o.id :=
  hspec.not_mem_of_no_deathtouch_and_nonlethal hdist o hbf htpos (by omega) hnoDt hbfSub

/-- CR 704.5q / CR 122.1a / CR 702.80a: Pairwise CR 704.5q annihilation removes
`k = Nat.min s.plusOnePlusOne s.minusOneMinusOne` of both `.plusOnePlusOne` and `.minusOneMinusOne`
counters from `s`, leaving at least one count at `0`, preserving the exact net Layer-7c P/T offset
`(plus : Int) - (minus : Int)`, preserving `s.damage`, and preserving every other counter kind. -/
theorem status_counterAnnihilation_704_5q_wither (s : Status) :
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

end Game
end Mtg.Engine
