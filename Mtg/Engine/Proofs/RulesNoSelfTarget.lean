import Mtg.Engine.Game.Actions
import Mtg.Engine.Game.Interpreter.Stack
import Mtg.Engine.Game.SpellResolution

/-!
# CR 115.5 No Self-Targeting on the Stack Formal Proofs (`Mtg.Engine.Proofs.RulesNoSelfTarget`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 115.5**
from the 6 November 2026 Comprehensive Rules (`MagicCompRules 20261106.txt`):

> **115. Targets**
> **115.5.** A spell or ability on the stack is an illegal target for itself.

The suite is organized into seven sections:

1. **Core Target-Domain, Slot & Spec Self-Exclusion (`Game/Targeting.lean`,
   `Game/SpellTargets.lean`, CR 115.5 / 115.1 / 115.4)**:
   - Unconditional self-exclusion for `Game.legalStackSpellTargets` (explicit
     `excludeId` and `proposedSpell` fallback) and for stack-zone
     `TargetDomain`s (`.stackAbility`, `.object` over `.stack`, and `.anyOf`
     thereof) in `Game.legalTargetsForDomainLeaf` / `Game.legalTargetsForDomain`,
     requiring zero state invariants.
   - Universal self-exclusion across *every* `TargetDomain` (including arbitrary
     nested `.anyOf`, `.object` over any combination of zones, `.stackAbility`,
     `.anyTarget`, `.player`, `.gameZone`, and `.emblemOrTracker`), every
     `TargetSlot` (including `onlyIf?` and `altDomainIf?`), every `TargetSpec`
     (empty, single-slot, multi-slot static, and multi-slot target-dependent
     backtracking), `Game.legalTargets`, and `Game.legalTriggerTargets` under
     the minimal zone-isolation predicate `Game.StackSelfZoneIsolated` and any
     of `Game.legalTargetsForDomain`'s three `selfStackId` resolution paths
     (explicit `stackSelfId`, stack `sourceId`, or `proposedSpell` fallback).
   - Sharp positive contrasts proving that a spell on the stack *can* target a
     different spell on the stack and an ability on the stack *can* target a
     different ability on the stack (even from the same source permanent), plus
     empty-target and `Game.effectHasEnoughTargets = false` theorems when the
     object is the sole matching object on the stack.

2. **`CoreInv` & Stack-Entry Producers (`Game/State/Core.lean`,
   `Game/State/ZoneReducers.lean`, `Game/Layers/ApplyChange.lean`,
   `Game/TriggerMatch/Tasks.lean`, CR 115.5)**:
   - Proves that `Game.CoreInv` implies fresh object IDs (`≥ g.nextObjectId`)
     are absent from `g.objects` and every player's `hand`, `library`, and
     `graveyard`.
   - Proves that moving a card onto `.stack` (`applyZoneMovedEvent`), creating
     an activated or triggered ability on `.stack` (`applyZoneCreatedEvent`),
     and copying a spell or ability on `.stack` (`applyStackObjectEvent (.copied ..)`)
     all establish `Game.StackSelfZoneIsolated` on the resulting stack object
     ID, and that `applyCastTargetedEvent` and `change (.pending ..)` preserve it.

3. **Proposed-Spell, Modal & Triggered-Ability Targeting
   (`Game/SpellTargets.lean`, `Game/Triggers.lean`, `Game/CastSpell.lean`,
   CR 115.5 / 601.2b–c / 603.3c–d / 700.2)**:
   - `Game.legalProposedTargets`, `Game.legalTargetsForFace`, and
     `Game.legalSpellTargets` exclude both `Target.card o.id` and
     `Target.permanent o.id` for any stack spell, activated ability, or
     triggered ability `o`.
   - `Game.modeIsChoosable` and `Game.triggerModeChoosable` return `false` for
     required stack-targeting modes when only self is on the stack, causing
     `Game.announceMode` to reject self-only modes for both modal spells and
     modal activated abilities.
   - `Game.promptTriggerTargetsLoop` removes an `"at random"` triggered ability
     from the stack (CR 603.3d) rather than letting it target itself when it is
     the only matching stack object.

4. **Target Announcement & Public Action Boundary (`Game/CastSpell.lean`,
   `Game/Actions.lean`, CR 115.5 / 601.2c–d / 603.3d)**:
   - `Game.announceTargetChoices` rejects self-targeting across all three
     announcement paths—single-slot, divided damage/counters, and multi-slot—
     with `.error "Illegal target (CR 601.2c)"`.
   - `Game.announceTarget`, `Game.announceTargets`, `Game.announceDividedDamage`,
     `Game.applyActionFor`, `Game.applyAction`, and `Game.apply` all reject
     self-targeting at the public player-action boundary.

5. **Retargeting, Mandatory Change & Stack Copies (`Game/SpellTargets.lean`,
   `Game/ModeledTriggers.lean`, `Game/ResolutionChoices/Common.lean`,
   `Game/ResolutionChoices.lean`, `Game/Actions.lean`, CR 115.5 / 115.7 / 707.10)**:
   - `Game.validTargetArrayForEntry` returns `false` for any candidate array
     introducing `self` as a new target (or keeping `self` when
     `allowUnchangedIllegal = false`).
   - `Game.hasAlternateLegalTargetForSlot` never counts `self` as an alternate
     legal target (e.g., *Redirect* / *Deflecting Swat* cannot force a
     *Counterspell* to retarget itself).
   - `Game.retargetStackObjectAtSlot` rejects self-retargeting with
     `.error "Illegal target (CR 601.2c)"` under `strictErrors = true` (both
     single-target and bulk multi-target copy paths) and leaves targets
     unchanged under `strictErrors = false`; `Game.commitStagedSpellTargets`
     likewise leaves `g.stack` unchanged; `Game.applyActionFor` and
     `Game.applyAction` reject strict self-retargeting end-to-end.
   - CR 707.10 copy-vs-original contrast: a stack copy cannot target itself,
     while it *can* legally target the original spell on the stack.

6. **Resolution-Time Target Recheck (`Game/SpellTargets.lean`,
   `Game/SpellResolution.lean`, `Game/ResolutionHelpers.lean`,
   `Game/Interpreter/Common.lean`, CR 115.5 / 608.2b)**:
   - `Game.targetsAllIllegalForSpec`, `Game.abilityTargetsAllIllegal`, and
     `Game.sequenceAllTargetsIllegal` return `true` when all targets of a stack
     spell or ability point to itself.
   - `Game.withLegalSpecTarget` falls through to `Game.illegalAbilityTarget`
     instead of applying the effect callback to a self-target.
   - `Game.buildLegalTargetSlots` (on any non-empty stack) classifies a
     self-target into `illegals` rather than `legalSlots`.

7. **Concrete End-to-End Non-Vacuity Witnesses (CR 115.5)** (Section 7).
-/

namespace Mtg.Engine
namespace Game

/-! ## Section 1: Core Target-Domain, Slot & Spec Self-Exclusion -/

section CoreSelfExclusion

/-- Minimal zone-isolation predicate for an object `selfId` on the stack:
every object in `g.objects` with `id = selfId` is in `Zone.stack`, and `selfId`
does not appear in any player's owned zones (`hand`, `library`, or `graveyard`).
Section 2 proves this predicate is established automatically by every fresh
stack-entry transition under `Game.CoreInv`. -/
def StackSelfZoneIsolated (g : Game) (selfId : ObjectId) : Prop :=
  (∀ o ∈ g.objects, o.id = selfId → o.zone = .stack) ∧
  (∀ pl ∈ g.players, selfId ∉ pl.hand ∧ selfId ∉ pl.library ∧ selfId ∉ pl.graveyard)

/-- Exact characterization of when `Game.legalTargetsForDomain`'s internal
`selfStackId` computation resolves to `some selfId`: via explicit
`stackSelfId = some selfId`, via stack `sourceId = some selfId`, or via
`g.proposedSpell = some prop` with `prop.spellId = selfId`. -/
def SelfStackIdResolvesTo (g : Game) (sourceId stackSelfId : Option ObjectId)
    (selfId : ObjectId) : Prop :=
  (stackSelfId.orElse fun _ =>
    let stackSource? := sourceId.bind fun sid =>
      match g.findObject? sid with
      | some o => if o.zone == .stack then some o.id else none
      | none => none
    stackSource?.orElse fun _ =>
      match g.proposedSpell with
      | some prop =>
        if sourceId.isNone || prop.sourceId == sourceId then some prop.spellId else none
      | none => none) = some selfId

private theorem objectId_beq_iff_ns (a b : ObjectId) : (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ ObjectId.mk r1 = ObjectId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem playerId_beq_iff_ns (a b : PlayerId) : (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ PlayerId.mk r1 = PlayerId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg PlayerId.mk h, fun h => PlayerId.mk.inj h⟩

private theorem objectId_beq_self_ns (a : ObjectId) : (a == a) = true :=
  (objectId_beq_iff_ns a a).mpr rfl

private theorem some_objectId_beq_iff_ns (a b : ObjectId) :
    (some a == some b) = true ↔ a = b := by
  change (a == b) = true ↔ a = b
  exact objectId_beq_iff_ns a b

private theorem some_objectId_bne_iff_ns (a b : ObjectId) :
    (some a != some b) = true ↔ a ≠ b := by
  simp only [bne, Bool.not_eq_true']
  constructor
  · intro h heq
    subst heq
    have htrue : (some a == some a) = true := (some_objectId_beq_iff_ns a a).mpr rfl
    rw [htrue] at h
    exact Bool.noConfusion h
  · intro hne
    apply Bool.eq_false_iff.mpr
    intro htrue
    exact hne ((some_objectId_beq_iff_ns a b).mp htrue)

private theorem zone_beq_iff_ns (z1 z2 : Zone) : (z1 == z2) = true ↔ z1 = z2 := by
  cases z1 with
  | library p1 =>
    cases z2 with
    | library p2 =>
      change (p1 == p2) = true ↔ Zone.library p1 = Zone.library p2
      rw [playerId_beq_iff_ns]
      exact ⟨fun h => congrArg Zone.library h, fun h => Zone.library.inj h⟩
    | hand _ | battlefield | graveyard _ | stack | exile | command | ante | outside _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | hand p1 =>
    cases z2 with
    | hand p2 =>
      change (p1 == p2) = true ↔ Zone.hand p1 = Zone.hand p2
      rw [playerId_beq_iff_ns]
      exact ⟨fun h => congrArg Zone.hand h, fun h => Zone.hand.inj h⟩
    | library _ | battlefield | graveyard _ | stack | exile | command | ante | outside _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | graveyard p1 =>
    cases z2 with
    | graveyard p2 =>
      change (p1 == p2) = true ↔ Zone.graveyard p1 = Zone.graveyard p2
      rw [playerId_beq_iff_ns]
      exact ⟨fun h => congrArg Zone.graveyard h, fun h => Zone.graveyard.inj h⟩
    | library _ | hand _ | battlefield | stack | exile | command | ante | outside _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | outside p1 =>
    cases z2 with
    | outside p2 =>
      change (p1 == p2) = true ↔ Zone.outside p1 = Zone.outside p2
      rw [playerId_beq_iff_ns]
      exact ⟨fun h => congrArg Zone.outside h, fun h => Zone.outside.inj h⟩
    | library _ | hand _ | battlefield | graveyard _ | stack | exile | command | ante =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | battlefield =>
    cases z2 <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | stack =>
    cases z2 <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | exile =>
    cases z2 <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | command =>
    cases z2 <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | ante =>
    cases z2 <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem zoneKind_beq_iff_ns (z1 z2 : ZoneKind) : (z1 == z2) = true ↔ z1 = z2 := by
  cases z1 <;> cases z2 <;> decide

theorem SelfStackIdResolvesTo.of_explicit (g : Game) (sourceId : Option ObjectId)
    (selfId : ObjectId) :
    g.SelfStackIdResolvesTo sourceId (some selfId) selfId := by
  rfl

theorem SelfStackIdResolvesTo.of_stackSource (g : Game) (selfId : ObjectId) (o : GameObject)
    (hfind : g.findObject? selfId = some o) (hzone : o.zone = .stack) :
    g.SelfStackIdResolvesTo (some selfId) none selfId := by
  have hid : o.id = selfId := g.findObject?_get_id selfId o hfind
  unfold SelfStackIdResolvesTo
  simp only [Option.orElse, Option.bind, hfind, hzone, hid]
  rfl

theorem SelfStackIdResolvesTo.of_proposedSpell_noneSource (g : Game) (prop : ProposedSpell)
    (hprop : g.proposedSpell = some prop) :
    g.SelfStackIdResolvesTo none none prop.spellId := by
  unfold SelfStackIdResolvesTo
  simp [Option.orElse, hprop]

theorem SelfStackIdResolvesTo.of_proposedSpell_nonStackSource (g : Game)
    (prop : ProposedSpell) (srcId : ObjectId)
    (hprop : g.proposedSpell = some prop) (hsrc : prop.sourceId = some srcId)
    (hnonStack : ∀ o, g.findObject? srcId = some o → o.zone ≠ .stack) :
    g.SelfStackIdResolvesTo (some srcId) none prop.spellId := by
  have hsrcEq : (some srcId == some srcId) = true := (some_objectId_beq_iff_ns srcId srcId).mpr rfl
  unfold SelfStackIdResolvesTo
  cases hfind : g.findObject? srcId with
  | none =>
    simp only [Option.orElse, Option.bind, hfind, hprop, hsrc, Option.isNone_some,
      Bool.false_or, hsrcEq, ↓reduceIte]
  | some o =>
    have hne : (o.zone == .stack) = false :=
      Bool.eq_false_iff.mpr fun h => hnonStack o hfind ((zone_beq_iff_ns _ _).mp h)
    simp only [Option.orElse, Option.bind, hfind, hne, Bool.false_eq_true, ↓reduceIte,
      hprop, hsrc, Option.isNone_some, Bool.false_or, hsrcEq]

/-- Predicate expressing that `t` does not target `selfId` (neither as
`Target.card selfId` nor as `Target.permanent selfId`). -/
def NotSelfTarget (selfId : ObjectId) (t : Target) : Prop :=
  t ≠ Target.card selfId ∧ t ≠ Target.permanent selfId

private theorem playerId_bne_self_ns (p : PlayerId) : (p != p) = false := by
  simp [bne, (playerId_beq_iff_ns p p).mpr rfl]

private theorem zone_beq_stack_self_ns : (Zone.stack == Zone.stack) = true := rfl

private theorem option_ite_eq_some_ns {α : Type} {c : Bool} {x : Option α} {b : α}
    (h : (if c then x else none) = some b) : c = true ∧ x = some b := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

private theorem option_ite_some_eq_some_ns {α : Type} {c : Bool} {a b : α}
    (h : (if c then some a else none) = some b) : c = true ∧ a = b := by
  cases c
  · cases h
  · exact ⟨rfl, Option.some.inj h⟩

private theorem notSelfTarget_card_ne {selfId id : ObjectId} (hne : id ≠ selfId) :
    NotSelfTarget selfId (Target.card id) :=
  And.intro (fun h => hne (Target.card.inj h)) Target.noConfusion

private theorem notSelfTarget_permanent_ne {selfId id : ObjectId} (hne : id ≠ selfId) :
    NotSelfTarget selfId (Target.permanent id) :=
  And.intro Target.noConfusion (fun h => hne (Target.permanent.inj h))

private theorem notSelfTarget_player (selfId : ObjectId) (pid : PlayerId) :
    NotSelfTarget selfId (Target.player pid) :=
  And.intro Target.noConfusion Target.noConfusion

private theorem target_beq_iff_ns (a b : Target) : (a == b) = true ↔ a = b := by
  cases a with
  | player p1 =>
    cases b with
    | player p2 =>
      change (p1 == p2) = true ↔ Target.player p1 = Target.player p2
      rw [playerId_beq_iff_ns]
      exact ⟨fun h => congrArg Target.player h, fun h => Target.player.inj h⟩
    | permanent _ | card _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | permanent id1 =>
    cases b with
    | permanent id2 =>
      change (id1 == id2) = true ↔ Target.permanent id1 = Target.permanent id2
      rw [objectId_beq_iff_ns]
      exact ⟨fun h => congrArg Target.permanent h, fun h => Target.permanent.inj h⟩
    | player _ | card _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | card id1 =>
    cases b with
    | card id2 =>
      change (id1 == id2) = true ↔ Target.card id1 = Target.card id2
      rw [objectId_beq_iff_ns]
      exact ⟨fun h => congrArg Target.card h, fun h => Target.card.inj h⟩
    | player _ | permanent _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem array_contains_target_iff_mem_ns (arr : Array Target) (t : Target) :
    arr.contains t = true ↔ t ∈ arr := by
  rw [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨x, hx, hbeq⟩
    have hxt : t = x := (target_beq_iff_ns t x).mp hbeq
    subst hxt
    exact hx
  · intro hmem
    exact ⟨t, hmem, (target_beq_iff_ns t t).mpr rfl⟩

private theorem pushUniqueTarget_preserves_ns {P : Target → Prop} {acc : Array Target} {t : Target}
    (hacc : ∀ x ∈ acc, P x) (ht : P t) :
    ∀ x ∈ pushUniqueTarget acc t, P x := by
  unfold pushUniqueTarget
  split
  · exact hacc
  · intro x hx
    rcases Array.mem_push.mp hx with h1 | rfl
    · exact hacc x h1
    · exact ht

private theorem foldl_pushUniqueTarget_preserves_ns {P : Target → Prop}
    (ts : List Target) (acc : Array Target)
    (hacc : ∀ x ∈ acc, P x) (hts : ∀ t ∈ ts, P t) :
    ∀ x ∈ ts.foldl pushUniqueTarget acc, P x := by
  induction ts generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    exact ih (pushUniqueTarget acc hd)
      (pushUniqueTarget_preserves_ns hacc (hts hd List.mem_cons_self))
      (fun t ht => hts t (List.mem_cons_of_mem _ ht))

private theorem array_foldl_pushUniqueTarget_preserves_ns {α : Type} {P : Target → Prop}
    (xs : Array α) (f : α → Array Target)
    (hf : ∀ x ∈ xs, ∀ t ∈ f x, P t) :
    ∀ t ∈ xs.foldl (fun acc x => (f x).foldl pushUniqueTarget acc) #[], P t := by
  rw [← Array.foldl_toList]
  have hgo : ∀ (ls : List α) (acc : Array Target),
      (∀ t ∈ acc, P t) →
      (∀ x ∈ ls, ∀ t ∈ f x, P t) →
      ∀ t ∈ ls.foldl (fun acc x => (f x).foldl pushUniqueTarget acc) acc, P t := by
    intro ls
    induction ls with
    | nil => intro acc hacc _; exact hacc
    | cons x rest ih =>
      intro acc hacc hls
      simp only [List.foldl_cons]
      apply ih
      · rw [← Array.foldl_toList]
        exact foldl_pushUniqueTarget_preserves_ns (f x).toList acc hacc
          (fun t ht => hls x List.mem_cons_self t (Array.mem_toList_iff.mp ht))
      · exact fun y hy => hls y (List.mem_cons_of_mem _ hy)
  exact hgo xs.toList #[] (fun _ h => by simp at h)
    (fun x hx => hf x (Array.mem_toList_iff.mp hx))

private theorem foldl_append_preserves_ns {α β : Type} {P : β → Prop}
    (xs : List α) (f : α → Array β) (acc : Array β)
    (hacc : ∀ y ∈ acc, P y) (hf : ∀ x ∈ xs, ∀ y ∈ f x, P y) :
    ∀ y ∈ xs.foldl (fun a x => a ++ f x) acc, P y := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    simp only [List.foldl_cons]
    refine ih (acc ++ f x) ?_ (fun z hz => hf z (List.mem_cons_of_mem _ hz))
    intro y hy
    rcases Array.mem_append.mp hy with h1 | h2
    · exact hacc y h1
    · exact hf x List.mem_cons_self y h2

private theorem findObject?_mem_objects_ns (g : Game) (id : ObjectId) (o : GameObject)
    (h : g.findObject? id = some o) : o ∈ g.objects := by
  unfold findObject? at h
  cases hi : g.findObjectIdx? id with
  | none => simp [hi] at h
  | some idx =>
    simp only [hi] at h
    exact Array.mem_of_getElem? h

private theorem findPlayer?_mem_players_ns (g : Game) (p : PlayerId) (pl : Player)
    (h : g.findPlayer? p = some pl) : pl ∈ g.players := by
  unfold findPlayer? at h
  exact Array.mem_of_getElem? h

private theorem mem_zoneObjects_objects_and_kind_ns (g : Game) (zk : ZoneKind) (o : GameObject)
    (h : o ∈ g.zoneObjects zk) : o ∈ g.objects ∧ o.zone.kind = zk := by
  unfold zoneObjects at h
  dsimp only at h
  split at h
  · cases hids : g.stateIndex.zoneIds? zk with
    | none =>
      simp only [hids] at h
      have hf := Array.mem_filter.mp h
      exact ⟨hf.1, (zoneKind_beq_iff_ns _ _).mp hf.2⟩
    | some ids =>
      simp only [hids] at h
      rcases Array.mem_filterMap.mp h with ⟨id, _, hres⟩
      cases hfind : g.findObject? id with
      | none => simp [hfind] at hres
      | some o' =>
        simp only [hfind] at hres
        split at hres
        · next hk =>
          simp only [Option.some.injEq] at hres
          subst hres
          exact ⟨findObject?_mem_objects_ns g id o' hfind, (zoneKind_beq_iff_ns _ _).mp hk⟩
        · cases hres
  · have hf := Array.mem_filter.mp h
    exact ⟨hf.1, (zoneKind_beq_iff_ns _ _).mp hf.2⟩

private theorem mem_battlefield_objects_and_kind_ns (g : Game) (o : GameObject)
    (h : o ∈ g.battlefield) : o ∈ g.objects ∧ o.zone.kind = .battlefield := by
  unfold battlefield at h
  exact mem_zoneObjects_objects_and_kind_ns g .battlefield o (Array.mem_filter.mp h).1

private theorem legalPlayerTargets_notSelf_ns (g : Game) (caster : PlayerId) (ps : Array Player)
    (sourceId : Option ObjectId) (selfId : ObjectId) :
    ∀ t ∈ g.legalPlayerTargets caster ps sourceId, NotSelfTarget selfId t := by
  intro t ht
  unfold legalPlayerTargets playerTargets at ht
  rcases Array.mem_map.mp ht with ⟨pl, _, rfl⟩
  exact notSelfTarget_player selfId pl.id

private theorem legalPermanentTargets_notSelf_ns (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId) (selfId : ObjectId)
    (hobjs : ∀ o ∈ g.objects, o.id = selfId → o.zone = .stack) :
    ∀ t ∈ g.legalPermanentTargets caster pred sourceId, NotSelfTarget selfId t := by
  intro t ht
  unfold legalPermanentTargets at ht
  rcases Array.mem_map.mp ht with ⟨o, hfilt, rfl⟩
  have ⟨hmem, hkind⟩ := mem_battlefield_objects_and_kind_ns g o (Array.mem_filter.mp hfilt).1
  apply notSelfTarget_permanent_ne
  intro hid
  have hz := hobjs o hmem hid
  rw [hz] at hkind
  cases hkind

private theorem legalGraveyardCardTargets_notSelf_ns (g : Game) (p : PlayerId)
    (pred : GameObject → Bool) (selfId : ObjectId)
    (hgy : ∀ pl ∈ g.players, selfId ∉ pl.graveyard) :
    ∀ t ∈ g.legalGraveyardCardTargets p pred, NotSelfTarget selfId t := by
  intro t ht
  unfold legalGraveyardCardTargets at ht
  cases hpl : g.findPlayer? p with
  | none => simp [hpl] at ht
  | some pl =>
    simp only [hpl, Option.map_some, Option.getD_some] at ht
    rcases Array.mem_filterMap.mp ht with ⟨id, hidMem, hres⟩
    cases hfind : g.findObject? id with
    | none => simp [hfind] at hres
    | some o =>
      simp only [hfind] at hres
      split at hres
      · simp only [Option.some.injEq] at hres
        subst hres
        have hoid : o.id = id := g.findObject?_get_id id o hfind
        apply notSelfTarget_card_ne
        intro heq
        rw [hoid] at heq
        subst heq
        exact hgy pl (findPlayer?_mem_players_ns g p pl hpl) hidMem
      · cases hres

private theorem some_ne_some_implies_ne_ns {a b : ObjectId}
    (h : (some a != some b) = true) : a ≠ b :=
  (some_objectId_bne_iff_ns a b).mp h

/-- CR 115.5: Unconditional self-exclusion for `Game.legalStackSpellTargets`
when `excludeId = some selfId` — a spell on the stack cannot target itself. -/
theorem legalStackSpellTargets_not_mem_self_explicit (g : Game) (pred : GameObject → Bool)
    (selfId : ObjectId) :
    Target.card selfId ∉ g.legalStackSpellTargets pred (some selfId) := by
  intro hmem
  unfold legalStackSpellTargets stackSpells at hmem
  rcases Array.mem_map.mp hmem with ⟨o, hfilt, heq⟩
  have hoid : o.id = selfId := Target.card.inj heq
  rcases Array.mem_filterMap.mp hfilt with ⟨e, _, hres⟩
  cases hfind : g.findObject? e.objectId with
  | none => simp [hfind] at hres
  | some o' =>
    simp only [hfind] at hres
    split at hres
    · next hcond =>
      simp only [Option.some.injEq] at hres
      subst hres
      simp only [Bool.and_eq_true, Option.orElse] at hcond
      exact some_ne_some_implies_ne_ns hcond.2.1 hoid
    · cases hres

/-- CR 115.5: `Game.legalStackSpellTargets` never returns a `Target.permanent`. -/
theorem legalStackSpellTargets_not_mem_permanent (g : Game) (pred : GameObject → Bool)
    (excludeId : Option ObjectId) (id : ObjectId) :
    Target.permanent id ∉ g.legalStackSpellTargets pred excludeId := by
  intro hmem
  unfold legalStackSpellTargets at hmem
  rcases Array.mem_map.mp hmem with ⟨_, _, heq⟩
  cases heq

/-- CR 115.5: When `g.proposedSpell = some prop` and `excludeId = none`,
`Game.legalStackSpellTargets` falls back to `some prop.spellId` and excludes
the proposed spell itself. -/
theorem legalStackSpellTargets_not_mem_self_proposed (g : Game) (pred : GameObject → Bool)
    (prop : ProposedSpell) (hprop : g.proposedSpell = some prop) :
    Target.card prop.spellId ∉ g.legalStackSpellTargets pred none := by
  intro hmem
  unfold legalStackSpellTargets stackSpells at hmem
  rcases Array.mem_map.mp hmem with ⟨o, hfilt, heq⟩
  have hoid : o.id = prop.spellId := Target.card.inj heq
  rcases Array.mem_filterMap.mp hfilt with ⟨e, _, hres⟩
  cases hfind : g.findObject? e.objectId with
  | none => simp [hfind] at hres
  | some o' =>
    simp only [hfind] at hres
    split at hres
    · next hcond =>
      simp only [Option.some.injEq] at hres
      subst hres
      simp only [Bool.and_eq_true, Option.orElse, hprop, Option.map_some] at hcond
      exact some_ne_some_implies_ne_ns hcond.2.1 hoid
    · cases hres

/-- CR 115.5 positive contrast: `Game.legalStackSpellTargets` *does* include a
different spell `other` on the stack (`other.id ≠ selfId`) matching `pred`. -/
theorem legalStackSpellTargets_mem_other (g : Game) (pred : GameObject → Bool)
    (selfId : ObjectId) (e : StackEntry) (other : GameObject)
    (hstk : e ∈ g.stack) (hfind : g.findObject? e.objectId = some other)
    (hnoAb : other.abilityEffect.isNone = true)
    (hnoTr : other.triggeredAbility.isNone = true)
    (hne : other.id ≠ selfId) (hpred : pred other = true) :
    Target.card other.id ∈ g.legalStackSpellTargets pred (some selfId) := by
  unfold legalStackSpellTargets stackSpells
  apply Array.mem_map.mpr
  refine ⟨other, ?_, rfl⟩
  apply Array.mem_filterMap.mpr
  refine ⟨e, hstk, ?_⟩
  have hneBool : (some other.id != some selfId) = true :=
    (some_objectId_bne_iff_ns other.id selfId).mpr hne
  simp [hfind, Option.orElse, hnoAb, hnoTr, hneBool, hpred]

/-- CR 115.5: Unconditional self-exclusion for `TargetDomain.stackAbility` —
no activated or triggered ability (or spell) on the stack is ever a legal target
for itself under `.stackAbility`, regardless of controller/source filters or
state invariants. -/
theorem legalTargetsForDomainLeaf_stackAbility_not_mem_self (g : Game) (caster : PlayerId)
    (ctrl : PlayerFilter) (srcPred : ObjectPred) (kind : StackAbilityTargetKind)
    (singleTargetOnly : Bool) (targets? : Option ObjectOrPlayerExpr)
    (sourceId : Option ObjectId) (selfId : ObjectId) (env : EvalEnv) :
    ∀ t ∈ legalTargetsForDomainLeaf g caster
        (.stackAbility ctrl srcPred kind singleTargetOnly targets?)
        sourceId (some selfId) env,
      NotSelfTarget selfId t := by
  intro t ht
  unfold legalTargetsForDomainLeaf at ht
  dsimp only at ht
  rcases Array.mem_filterMap.mp ht with ⟨e, _, hres⟩
  cases hfind : g.findObject? e.objectId with
  | none => rw [hfind] at hres; cases hres
  | some o =>
    rw [hfind] at hres
    dsimp only at hres
    have ⟨hcond, hbody⟩ := option_ite_eq_some_ns hres
    have hneSelf : o.id ≠ selfId := by
      simp only [Bool.and_eq_true] at hcond
      exact some_ne_some_implies_ne_ns hcond.1.1.1.1.2
    cases hpred : (srcPred == ObjectPred.anyObject) with
    | true =>
      rw [hpred] at hbody
      simp only [↓reduceIte, Option.some.injEq] at hbody
      subst hbody
      exact notSelfTarget_card_ne hneSelf
    | false =>
      rw [hpred] at hbody
      simp only [Bool.false_eq_true, ↓reduceIte] at hbody
      cases hsrc : o.sourceId.bind g.damageSourceById? with
      | none => rw [hsrc] at hbody; cases hbody
      | some src =>
        rw [hsrc] at hbody
        have ⟨_, htEq⟩ := option_ite_some_eq_some_ns hbody
        subst htEq
        exact notSelfTarget_card_ne hneSelf

/-- CR 115.5: Unconditional self-exclusion for stack-only `TargetDomain.object`
domains (covering `"target spell"`, `"target instant spell"`, `"target spell or
ability"`, etc.) — requires zero state invariants. -/
theorem legalTargetsForDomainLeaf_object_stack_not_mem_self (g : Game) (caster : PlayerId)
    (zs : ZoneSetSpec) (pred : ObjectPred) (sourceId : Option ObjectId)
    (selfId : ObjectId) (env : EvalEnv)
    (hzones : ∀ zk ∈ zs.zones, zk = .stack) :
    ∀ t ∈ legalTargetsForDomainLeaf g caster (.object zs pred) sourceId (some selfId) env,
      NotSelfTarget selfId t := by
  intro t ht
  unfold legalTargetsForDomainLeaf at ht
  dsimp only at ht
  refine array_foldl_pushUniqueTarget_preserves_ns zs.zones _ ?_ t ht
  intro zk hzk y hy
  have hzkEq : zk = .stack := hzones zk hzk
  subst hzkEq
  dsimp only at hy
  rcases Array.mem_filterMap.mp hy with ⟨e, _, hres⟩
  cases hfind : g.findObject? e.objectId with
  | none => rw [hfind] at hres; cases hres
  | some o =>
    rw [hfind] at hres
    dsimp only at hres
    have ⟨hcond, hyEq⟩ := option_ite_some_eq_some_ns hres
    subst hyEq
    simp only [Bool.and_eq_true] at hcond
    exact notSelfTarget_card_ne (some_ne_some_implies_ne_ns hcond.1.1.2)

/-- CR 115.5 positive contrast: A spell or ability on the stack *can* legally
target a different spell/object `other` on the stack (`other.id ≠ selfId`)
matching `.object { zones := #[.stack], owner := .any } pred`. -/
theorem legalTargetsForDomainLeaf_object_stack_mem_other (g : Game) (caster : PlayerId)
    (pred : ObjectPred) (sourceId : Option ObjectId) (selfId : ObjectId) (env : EvalEnv)
    (e : StackEntry) (other : GameObject)
    (hstk : e ∈ g.stack) (hfind : g.findObject? e.objectId = some other)
    (hzone : other.zone = .stack) (hne : other.id ≠ selfId)
    (hpred : EvalExpr.evalObjectPred g env (.live other) pred = true) :
    Target.card other.id ∈
      legalTargetsForDomainLeaf g caster (.object { zones := #[.stack], owner := .any } pred)
        sourceId (some selfId) env := by
  unfold legalTargetsForDomainLeaf
  dsimp only
  rw [← Array.foldl_toList]
  have hlist : (#[ZoneKind.stack] : Array ZoneKind).toList = [ZoneKind.stack] := rfl
  rw [hlist, List.foldl_cons, List.foldl_nil]
  have hneBool : (some other.id != some selfId) = true :=
    (some_objectId_bne_iff_ns other.id selfId).mpr hne
  have hzSelf : (Zone.stack == Zone.stack) = true := rfl
  have hin : Target.card other.id ∈ g.stack.filterMap (fun e =>
      match g.findObject? e.objectId with
      | some o =>
        if o.zone == .stack && some o.id != some selfId && true &&
            EvalExpr.evalObjectPred g env (.live o) pred then
          some (Target.card o.id)
        else none
      | none => none) := by
    apply Array.mem_filterMap.mpr
    refine ⟨e, hstk, ?_⟩
    simp only [hfind, hzone, hzSelf, hneBool, hpred, Bool.and_self, ↓reduceIte]
  have hfoldMem : ∀ (ts : List Target) (acc : Array Target) (x : Target),
      (x ∈ acc ∨ x ∈ ts) → x ∈ ts.foldl pushUniqueTarget acc := by
    intro ts
    induction ts with
    | nil => intro acc x hx; rcases hx with h | h; exact h; cases h
    | cons hd tl ih =>
      intro acc x hx
      simp only [List.foldl_cons]
      apply ih
      rcases hx with hacc | hmem
      · left
        unfold pushUniqueTarget
        split
        · exact hacc
        · exact Array.mem_push.mpr (Or.inl hacc)
      · rcases List.mem_cons.mp hmem with rfl | htl
        · left
          unfold pushUniqueTarget
          split
          · next hc => exact (array_contains_target_iff_mem_ns acc x).mp hc
          · exact Array.mem_push.mpr (Or.inr rfl)
        · right; exact htl
  rw [← Array.foldl_toList]
  exact hfoldMem _ #[] (Target.card other.id) (Or.inr (Array.mem_toList_iff.mpr hin))

private theorem evalObjectPred_anyObject_ns (g : Game) (env : EvalEnv) (v : ObjectView) :
    EvalExpr.evalObjectPred g env v .anyObject = true := by
  unfold EvalExpr.evalObjectPred EvalExpr.evalObjectPredWith ObjectPred.anyObject
  rw [show EvalExpr.defaultEvalFuel = 4095 + 1 from rfl]
  unfold EvalExpr.evalObjectPredFuel
  simp

/-- CR 115.5 positive contrast: An activated or triggered ability on the stack
*can* legally target a different activated/triggered ability `other` on the
stack (`other.id ≠ selfId`), even if both abilities came from the *same*
source permanent (`other.sourceId = sourceId`). -/
theorem legalTargetsForDomainLeaf_stackAbility_mem_other (g : Game) (caster : PlayerId)
    (ctrl : PlayerFilter) (kind : StackAbilityTargetKind)
    (sourceId : Option ObjectId) (selfId : ObjectId) (env : EvalEnv)
    (e : StackEntry) (other src : GameObject)
    (hstk : e ∈ g.stack) (hfind : g.findObject? e.objectId = some other)
    (hzone : other.zone = .stack) (hne : other.id ≠ selfId)
    (hsrc : other.sourceId.bind g.damageSourceById? = some src)
    (hkind : (match kind with
      | .activatedOrTriggered => other.abilityEffect.isSome || other.triggeredAbility.isSome
      | .activated => other.abilityEffect.isSome && other.triggeredAbility.isNone
      | .triggered => other.triggeredAbility.isSome) = true)
    (hctrl : (g.controllerOf other).any (EvalExpr.matchesPlayerFilter g env ctrl) = true) :
    Target.card other.id ∈
      legalTargetsForDomainLeaf g caster (.stackAbility ctrl .anyObject kind false none)
        sourceId (some selfId) env := by
  unfold legalTargetsForDomainLeaf
  dsimp only
  apply Array.mem_filterMap.mpr
  refine ⟨e, hstk, ?_⟩
  have hneBool : (some other.id != some selfId) = true :=
    (some_objectId_bne_iff_ns other.id selfId).mpr hne
  have hzSelf : (Zone.stack == Zone.stack) = true := rfl
  rw [hfind]
  dsimp only
  rw [hzone, hzSelf, hneBool, hctrl]
  cases kind with
  | activatedOrTriggered =>
    dsimp only at hkind ⊢
    rw [hkind]
    simp only [Bool.not_false, Bool.true_or, Bool.and_self, ↓reduceIte]
    cases (ObjectPred.anyObject == ObjectPred.anyObject) with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, hsrc, evalObjectPred_anyObject_ns]
  | activated =>
    dsimp only at hkind ⊢
    rw [hkind]
    simp only [Bool.not_false, Bool.true_or, Bool.and_self, ↓reduceIte]
    cases (ObjectPred.anyObject == ObjectPred.anyObject) with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, hsrc, evalObjectPred_anyObject_ns]
  | triggered =>
    dsimp only at hkind ⊢
    rw [hkind]
    simp only [Bool.not_false, Bool.true_or, Bool.and_self, ↓reduceIte]
    cases (ObjectPred.anyObject == ObjectPred.anyObject) with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, hsrc, evalObjectPred_anyObject_ns]

/-- CR 115.5: Universal self-exclusion across *every* `TargetDomain` leaf under
`StackSelfZoneIsolated g selfId` — neither `Target.card selfId` nor
`Target.permanent selfId` is ever returned by `legalTargetsForDomainLeaf`. -/
theorem legalTargetsForDomainLeaf_not_mem_self (g : Game) (caster : PlayerId)
    (domain : TargetDomain) (sourceId : Option ObjectId) (selfId : ObjectId) (env : EvalEnv)
    (hiso : g.StackSelfZoneIsolated selfId) :
    ∀ t ∈ legalTargetsForDomainLeaf g caster domain sourceId (some selfId) env,
      NotSelfTarget selfId t := by
  rcases hiso with ⟨hobjs, howned⟩
  cases domain with
  | player pf =>
    unfold legalTargetsForDomainLeaf
    exact legalPlayerTargets_notSelf_ns g caster _ sourceId selfId
  | gameZone =>
    unfold legalTargetsForDomainLeaf
    exact legalPlayerTargets_notSelf_ns g caster _ sourceId selfId
  | emblemOrTracker =>
    unfold legalTargetsForDomainLeaf
    dsimp only
    intro t ht
    rcases Array.mem_filterMap.mp ht with ⟨o, hoMem, hres⟩
    have ⟨hmem, hkind⟩ := mem_zoneObjects_objects_and_kind_ns g .command o hoMem
    split at hres
    · simp only [Option.some.injEq] at hres
      subst hres
      apply notSelfTarget_card_ne
      intro hid
      have hz := hobjs o hmem hid
      rw [hz] at hkind
      cases hkind
    · cases hres
  | anyOf _ =>
    unfold legalTargetsForDomainLeaf
    intro _ h; simp at h
  | anyTarget rp =>
    unfold legalTargetsForDomainLeaf
    cases rp with
    | any | otherThan _ | filtered _ _ =>
      dsimp only
      intro t ht
      rcases Array.mem_append.mp ht with h1 | h2
      · exact legalPlayerTargets_notSelf_ns g caster _ sourceId selfId t h1
      · exact legalPermanentTargets_notSelf_ns g caster _ sourceId selfId hobjs t h2
  | stackAbility ctrl srcPred kind singleOnly targets? =>
    exact legalTargetsForDomainLeaf_stackAbility_not_mem_self g caster ctrl srcPred kind
      singleOnly targets? sourceId selfId env
  | object zs pred =>
    unfold legalTargetsForDomainLeaf
    intro t ht
    dsimp only at ht
    refine array_foldl_pushUniqueTarget_preserves_ns zs.zones _ ?_ t ht
    intro zk _ y hy
    cases zk with
    | battlefield =>
      exact legalPermanentTargets_notSelf_ns g caster _ sourceId selfId hobjs y hy
    | stack =>
      dsimp only at hy
      rcases Array.mem_filterMap.mp hy with ⟨e, _, hres⟩
      cases hfind : g.findObject? e.objectId with
      | none => rw [hfind] at hres; cases hres
      | some o =>
        rw [hfind] at hres
        dsimp only at hres
        have ⟨hcond, hyEq⟩ := option_ite_some_eq_some_ns hres
        subst hyEq
        simp only [Bool.and_eq_true] at hcond
        exact notSelfTarget_card_ne (some_ne_some_implies_ne_ns hcond.1.1.2)
    | graveyard =>
      dsimp only at hy
      rw [← Array.foldl_toList] at hy
      exact foldl_append_preserves_ns _ _ #[] (fun _ h => by simp at h)
        (fun pid _ z hz => legalGraveyardCardTargets_notSelf_ns g pid _ selfId
          (fun pl hpl => (howned pl hpl).2.2) z hz)
        y hy
    | hand =>
      dsimp only at hy
      rw [← Array.foldl_toList] at hy
      refine foldl_append_preserves_ns _ _ #[] (fun _ h => by simp at h) ?_ y hy
      intro pid _ z hz
      cases hpl : g.findPlayer? pid with
      | none => simp [hpl] at hz
      | some pl =>
        simp only [hpl, Option.map_some, Option.getD_some] at hz
        rcases Array.mem_filterMap.mp hz with ⟨id, hidMem, hres⟩
        cases hfind : g.findObject? id with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          split at hres
          · simp only [Option.some.injEq] at hres
            subst hres
            have hoid : o.id = id := g.findObject?_get_id id o hfind
            apply notSelfTarget_card_ne
            intro heq
            rw [hoid] at heq
            subst heq
            exact (howned pl (findPlayer?_mem_players_ns g pid pl hpl)).1 hidMem
          · cases hres
    | library =>
      dsimp only at hy
      rw [← Array.foldl_toList] at hy
      refine foldl_append_preserves_ns _ _ #[] (fun _ h => by simp at h) ?_ y hy
      intro pid _ z hz
      cases hpl : g.findPlayer? pid with
      | none => simp [hpl] at hz
      | some pl =>
        simp only [hpl, Option.map_some, Option.getD_some] at hz
        rcases Array.mem_filterMap.mp hz with ⟨id, hidMem, hres⟩
        cases hfind : g.findObject? id with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          split at hres
          · simp only [Option.some.injEq] at hres
            subst hres
            have hoid : o.id = id := g.findObject?_get_id id o hfind
            apply notSelfTarget_card_ne
            intro heq
            rw [hoid] at heq
            subst heq
            exact (howned pl (findPlayer?_mem_players_ns g pid pl hpl)).2.1 hidMem
          · cases hres
    | exile =>
      dsimp only at hy
      rcases Array.mem_filterMap.mp hy with ⟨o, hoMem, hres⟩
      have ⟨hmem, hkind⟩ := mem_zoneObjects_objects_and_kind_ns g .exile o hoMem
      have ⟨_, hyEq⟩ := option_ite_some_eq_some_ns hres
      subst hyEq
      apply notSelfTarget_card_ne
      intro hid
      have hz := hobjs o hmem hid
      rw [hz] at hkind
      cases hkind
    | command =>
      dsimp only at hy
      rcases Array.mem_filterMap.mp hy with ⟨o, hoMem, hres⟩
      have ⟨hmem, hkind⟩ := mem_zoneObjects_objects_and_kind_ns g .command o hoMem
      have ⟨_, hyEq⟩ := option_ite_some_eq_some_ns hres
      subst hyEq
      apply notSelfTarget_card_ne
      intro hid
      have hz := hobjs o hmem hid
      rw [hz] at hkind
      cases hkind
    | ante | outside =>
      simp at hy

private theorem legalTargetsForDomain_nonAnyOf_eq_ns (g : Game) (caster : PlayerId)
    (domain : TargetDomain) (sourceId stackSelfId : Option ObjectId)
    (priorTargetSlots : Array (Array Target)) (chosenXOverride : Option Nat) (selfId : ObjectId)
    (hnotAny : ∀ ds, domain ≠ .anyOf ds)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId) :
    ∃ env, g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride =
      legalTargetsForDomainLeaf g caster domain sourceId (some selfId) env := by
  have hleaf : ∀ (d : TargetDomain), (∀ ds, d ≠ .anyOf ds) →
      ∃ env, g.legalTargetsForDomain caster d sourceId stackSelfId priorTargetSlots chosenXOverride =
        legalTargetsForDomainLeaf g caster d sourceId (some selfId) env := by
    intro d hd
    cases d with
    | anyOf ds => exact False.elim (hd ds rfl)
    | player _ | anyTarget _ | stackAbility _ _ _ _ _ | object _ _ | gameZone | emblemOrTracker =>
      unfold legalTargetsForDomain
      dsimp only
      exact ⟨_, congrArg (fun sid => legalTargetsForDomainLeaf g caster _ sourceId sid _) hres⟩
  exact hleaf domain hnotAny

private theorem legalTargetsForDomain_aux_ns (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (selfId : ObjectId)
    (priorTargetSlots : Array (Array Target)) (chosenXOverride : Option Nat)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (hiso : g.StackSelfZoneIsolated selfId) :
    ∀ (n : Nat) (domain : TargetDomain), sizeOf domain ≤ n →
      ∀ t ∈ g.legalTargetsForDomain caster domain sourceId stackSelfId
          priorTargetSlots chosenXOverride,
        NotSelfTarget selfId t := by
  intro n
  induction n with
  | zero =>
    intro domain hle
    have hpos : 0 < sizeOf domain := by cases domain <;> simp <;> omega
    omega
  | succ m ih =>
    intro domain hle
    cases domain with
    | anyOf ds =>
      unfold legalTargetsForDomain
      dsimp only
      rw [← Array.foldl_toList]
      have hfold : ∀ (ls : List { d : TargetDomain // d ∈ ds }) (acc : Array Target),
          (∀ x ∈ acc, NotSelfTarget selfId x) →
          ∀ x ∈ ls.foldl (fun acc ⟨d, _⟩ =>
            (g.legalTargetsForDomain caster d sourceId stackSelfId
              priorTargetSlots chosenXOverride).foldl pushUniqueTarget acc) acc,
            NotSelfTarget selfId x := by
        intro ls
        induction ls with
        | nil => intro acc hacc; exact hacc
        | cons hd rest ihr =>
          intro acc hacc
          rcases hd with ⟨d, hdMem⟩
          simp only [List.foldl_cons]
          apply ihr
          rw [← Array.foldl_toList]
          apply foldl_pushUniqueTarget_preserves_ns _ acc hacc
          have hsz : sizeOf d < sizeOf (TargetDomain.anyOf ds) := by
            have h1 : sizeOf d < sizeOf ds := Array.sizeOf_lt_of_mem hdMem
            simp only [TargetDomain.anyOf.sizeOf_spec]
            omega
          intro x hx
          exact ih d (by omega) x (Array.mem_toList_iff.mp hx)
      exact hfold ds.attach.toList #[] (fun _ h => by simp at h)
    | player pf =>
      rcases legalTargetsForDomain_nonAnyOf_eq_ns g caster (.player pf) sourceId stackSelfId
        priorTargetSlots chosenXOverride selfId (fun _ h => by cases h) hres with ⟨env, heq⟩
      rw [heq]
      exact legalTargetsForDomainLeaf_not_mem_self g caster (.player pf) sourceId selfId env hiso
    | anyTarget rp =>
      rcases legalTargetsForDomain_nonAnyOf_eq_ns g caster (.anyTarget rp) sourceId stackSelfId
        priorTargetSlots chosenXOverride selfId (fun _ h => by cases h) hres with ⟨env, heq⟩
      rw [heq]
      exact legalTargetsForDomainLeaf_not_mem_self g caster (.anyTarget rp) sourceId selfId env hiso
    | stackAbility ctrl srcPred kind singleOnly targets? =>
      rcases legalTargetsForDomain_nonAnyOf_eq_ns g caster
        (.stackAbility ctrl srcPred kind singleOnly targets?) sourceId stackSelfId
        priorTargetSlots chosenXOverride selfId (fun _ h => by cases h) hres with ⟨env, heq⟩
      rw [heq]
      exact legalTargetsForDomainLeaf_not_mem_self g caster
        (.stackAbility ctrl srcPred kind singleOnly targets?) sourceId selfId env hiso
    | object zs pred =>
      rcases legalTargetsForDomain_nonAnyOf_eq_ns g caster (.object zs pred) sourceId stackSelfId
        priorTargetSlots chosenXOverride selfId (fun _ h => by cases h) hres with ⟨env, heq⟩
      rw [heq]
      exact legalTargetsForDomainLeaf_not_mem_self g caster (.object zs pred) sourceId selfId env hiso
    | gameZone =>
      rcases legalTargetsForDomain_nonAnyOf_eq_ns g caster .gameZone sourceId stackSelfId
        priorTargetSlots chosenXOverride selfId (fun _ h => by cases h) hres with ⟨env, heq⟩
      rw [heq]
      exact legalTargetsForDomainLeaf_not_mem_self g caster .gameZone sourceId selfId env hiso
    | emblemOrTracker =>
      rcases legalTargetsForDomain_nonAnyOf_eq_ns g caster .emblemOrTracker sourceId stackSelfId
        priorTargetSlots chosenXOverride selfId (fun _ h => by cases h) hres with ⟨env, heq⟩
      rw [heq]
      exact legalTargetsForDomainLeaf_not_mem_self g caster .emblemOrTracker sourceId selfId env hiso

/-- CR 115.5: For *every* `TargetDomain` (including nested `.anyOf`), whenever
`selfStackId` resolves to `some selfId` and `StackSelfZoneIsolated g selfId`
holds, `Game.legalTargetsForDomain` contains neither `Target.card selfId` nor
`Target.permanent selfId`. -/
theorem legalTargetsForDomain_not_mem_self (g : Game) (caster : PlayerId)
    (domain : TargetDomain) (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none) (selfId : ObjectId)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (hiso : g.StackSelfZoneIsolated selfId) :
    Target.card selfId ∉
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride ∧
    Target.permanent selfId ∉
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride := by
  have hall := legalTargetsForDomain_aux_ns g caster sourceId stackSelfId selfId
    priorTargetSlots chosenXOverride hres hiso (sizeOf domain) domain (Nat.le_refl _)
  exact ⟨fun h => (hall _ h).1 rfl, fun h => (hall _ h).2 rfl⟩

/-- Predicate identifying purely stack-targeting `TargetDomain`s (`.stackAbility`,
`.object` over `.stack` only, or `.anyOf` of stack-only domains). -/
def _root_.Mtg.Engine.TargetDomain.IsStackOnly : TargetDomain → Prop
  | .stackAbility _ _ _ _ _ => True
  | .object zs _ => ∀ zk ∈ zs.zones, zk = .stack
  | .anyOf ds => ∀ d ∈ ds, d.IsStackOnly
  | _ => False

private theorem legalTargetsForDomain_stackOnly_aux_ns (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (selfId : ObjectId)
    (priorTargetSlots : Array (Array Target)) (chosenXOverride : Option Nat)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId) :
    ∀ (n : Nat) (domain : TargetDomain), sizeOf domain ≤ n → domain.IsStackOnly →
      ∀ t ∈ g.legalTargetsForDomain caster domain sourceId stackSelfId
          priorTargetSlots chosenXOverride,
        NotSelfTarget selfId t := by
  intro n
  induction n with
  | zero =>
    intro domain hle
    have hpos : 0 < sizeOf domain := by cases domain <;> simp <;> omega
    omega
  | succ m ih =>
    intro domain hle hso
    cases domain with
    | anyOf ds =>
      unfold TargetDomain.IsStackOnly at hso
      unfold legalTargetsForDomain
      dsimp only
      rw [← Array.foldl_toList]
      have hfold : ∀ (ls : List { d : TargetDomain // d ∈ ds }) (acc : Array Target),
          (∀ x ∈ acc, NotSelfTarget selfId x) →
          ∀ x ∈ ls.foldl (fun acc ⟨d, _⟩ =>
            (g.legalTargetsForDomain caster d sourceId stackSelfId
              priorTargetSlots chosenXOverride).foldl pushUniqueTarget acc) acc,
            NotSelfTarget selfId x := by
        intro ls
        induction ls with
        | nil => intro acc hacc; exact hacc
        | cons hd rest ihr =>
          intro acc hacc
          rcases hd with ⟨d, hdMem⟩
          simp only [List.foldl_cons]
          apply ihr
          rw [← Array.foldl_toList]
          apply foldl_pushUniqueTarget_preserves_ns _ acc hacc
          have hsz : sizeOf d < sizeOf (TargetDomain.anyOf ds) := by
            have h1 : sizeOf d < sizeOf ds := Array.sizeOf_lt_of_mem hdMem
            simp only [TargetDomain.anyOf.sizeOf_spec]
            omega
          intro x hx
          have hsub : d.IsStackOnly := hso d hdMem
          exact ih d (by omega) hsub x (Array.mem_toList_iff.mp hx)
      exact hfold ds.attach.toList #[] (fun _ h => by simp at h)
    | stackAbility ctrl srcPred kind singleOnly targets? =>
      rcases legalTargetsForDomain_nonAnyOf_eq_ns g caster
        (.stackAbility ctrl srcPred kind singleOnly targets?) sourceId stackSelfId
        priorTargetSlots chosenXOverride selfId (fun _ h => by cases h) hres with ⟨env, heq⟩
      rw [heq]
      exact legalTargetsForDomainLeaf_stackAbility_not_mem_self g caster ctrl srcPred kind
        singleOnly targets? sourceId selfId env
    | object zs pred =>
      unfold TargetDomain.IsStackOnly at hso
      rcases legalTargetsForDomain_nonAnyOf_eq_ns g caster (.object zs pred) sourceId stackSelfId
        priorTargetSlots chosenXOverride selfId (fun _ h => by cases h) hres with ⟨env, heq⟩
      rw [heq]
      exact legalTargetsForDomainLeaf_object_stack_not_mem_self g caster zs pred sourceId selfId env hso
    | player _ | anyTarget _ | gameZone | emblemOrTracker =>
      unfold TargetDomain.IsStackOnly at hso
      exact False.elim hso

/-- CR 115.5: Unconditional (zero-invariant) self-exclusion in
`Game.legalTargetsForDomain` for any stack-only domain (`.stackAbility`,
`.object` over `.stack`, or `.anyOf` thereof, such as `"target spell or
activated or triggered ability"`). -/
theorem legalTargetsForDomain_stackOnly_not_mem_self (g : Game) (caster : PlayerId)
    (domain : TargetDomain) (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none) (selfId : ObjectId)
    (hso : domain.IsStackOnly)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId) :
    Target.card selfId ∉
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride ∧
    Target.permanent selfId ∉
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride := by
  have hall := legalTargetsForDomain_stackOnly_aux_ns g caster sourceId stackSelfId selfId
    priorTargetSlots chosenXOverride hres (sizeOf domain) domain (Nat.le_refl _) hso
  exact ⟨fun h => (hall _ h).1 rfl, fun h => (hall _ h).2 rfl⟩

private theorem legalTargetsForSlot_notSelf_ns (g : Game) (caster : PlayerId) (slot : TargetSlot)
    (sourceId stackSelfId : Option ObjectId) (priorTargetSlots : Array (Array Target))
    (chosenXOverride : Option Nat) (selfId : ObjectId)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (hiso : g.StackSelfZoneIsolated selfId) :
    ∀ t ∈ g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride,
      NotSelfTarget selfId t := by
  intro t hmem
  unfold legalTargetsForSlot at hmem
  dsimp only at hmem
  cases honly : slot.onlyIf? with
  | none =>
    simp only [honly] at hmem
    exact legalTargetsForDomain_aux_ns g caster sourceId stackSelfId selfId priorTargetSlots
      chosenXOverride hres hiso _ _ (Nat.le_refl _) t hmem
  | some cond =>
    simp only [honly] at hmem
    split at hmem
    · simp at hmem
    · exact legalTargetsForDomain_aux_ns g caster sourceId stackSelfId selfId priorTargetSlots
        chosenXOverride hres hiso _ _ (Nat.le_refl _) t hmem

/-- CR 115.5: For any `TargetSlot`, `Game.legalTargetsForSlot` never contains
`Target.card selfId` or `Target.permanent selfId`. -/
theorem legalTargetsForSlot_not_mem_self (g : Game) (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none) (selfId : ObjectId)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (hiso : g.StackSelfZoneIsolated selfId) :
    Target.card selfId ∉
      g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride ∧
    Target.permanent selfId ∉
      g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride := by
  have hall := legalTargetsForSlot_notSelf_ns g caster slot sourceId stackSelfId
    priorTargetSlots chosenXOverride selfId hres hiso
  exact ⟨fun h => (hall _ h).1 rfl, fun h => (hall _ h).2 rfl⟩

/-- CR 115.5: Boolean `contains` form of `legalTargetsForSlot_not_mem_self`. -/
theorem legalTargetsForSlot_contains_self_false (g : Game) (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none) (selfId : ObjectId)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (hiso : g.StackSelfZoneIsolated selfId) :
    (g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride).contains
      (Target.card selfId) = false ∧
    (g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride).contains
      (Target.permanent selfId) = false := by
  have ⟨hcard, hperm⟩ := legalTargetsForSlot_not_mem_self g caster slot sourceId stackSelfId
    priorTargetSlots chosenXOverride selfId hres hiso
  exact ⟨Bool.eq_false_iff.mpr fun h => hcard ((array_contains_target_iff_mem_ns _ _).mp h),
    Bool.eq_false_iff.mpr fun h => hperm ((array_contains_target_iff_mem_ns _ _).mp h)⟩

private theorem cands_of_slot_notSelf_ns (g : Game) (caster : PlayerId)
    (slot : TargetSlot) (sourceId stackSelfId : Option ObjectId)
    (priorSlots : Array (Array Target)) (chosenXOverride : Option Nat) (selfId : ObjectId)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (hiso : g.StackSelfZoneIsolated selfId) :
    ∀ t ∈ (let raw := g.legalTargetsForSlot caster slot sourceId stackSelfId priorSlots chosenXOverride
           match slot.groupConstraint? with
           | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
           | none => raw),
      NotSelfTarget selfId t := by
  intro t ht
  cases hgc : slot.groupConstraint? with
  | none =>
    simp only [hgc] at ht
    exact legalTargetsForSlot_notSelf_ns g caster slot sourceId stackSelfId priorSlots
      chosenXOverride selfId hres hiso t ht
  | some gc =>
    simp only [hgc] at ht
    exact legalTargetsForSlot_notSelf_ns g caster slot sourceId stackSelfId priorSlots
      chosenXOverride selfId hres hiso t (Array.mem_filter.mp ht).1

private theorem list_forIn_opt_unit_preserves_ns {α β : Type} {P : β → Prop}
    (xs : List α)
    (f : α → Option (Option β) × Unit → Id (ForInStep (Option (Option β) × Unit)))
    (hf : ∀ x ∈ xs,
      match (f x (none, ())).run with
      | .done (some (some b), ()) => P b
      | .done (some none, ()) => True
      | .done (none, ()) => True
      | .yield (none, ()) => True
      | .yield (some _, ()) => False)
    (ans : β)
    (hres : (forIn (m := Id) xs (none, ()) f).run.fst = some (some ans)) : P ans := by
  induction xs with
  | nil =>
    simp only [List.forIn_nil, Id.run_pure] at hres
    cases hres
  | cons hd rest ih =>
    simp only [List.forIn_cons] at hres
    rw [Id.run_bind] at hres
    have hhd := hf hd List.mem_cons_self
    cases hstep : (f hd (none, ())).run with
    | done st =>
      rw [hstep] at hhd hres
      rcases st with ⟨o, u⟩
      cases u
      cases o with
      | none => simp only [Id.run_pure] at hres; cases hres
      | some r =>
        cases r with
        | none => simp only [Id.run_pure] at hres; cases hres
        | some b =>
          simp only [Id.run_pure, Option.some.injEq] at hres
          subst hres
          exact hhd
    | yield st =>
      rw [hstep] at hhd hres
      rcases st with ⟨o, u⟩
      cases u
      cases o with
      | some _ => exact False.elim hhd
      | none => exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hres

private theorem list_forIn_pushUniqueTarget_preserves_ns {α : Type} {P : Target → Prop}
    (pushFn : Array Target → Target → Array Target)
    (hpush : ∀ acc t, (∀ z ∈ acc, P z) → P t → ∀ z ∈ pushFn acc t, P z)
    (xs : List α) (f : α → Target) (init : Array Target)
    (hinit : ∀ y ∈ init, P y) (hf : ∀ x ∈ xs, P (f x)) :
    ∀ y ∈ (forIn (m := Id) xs init fun (x : α) (acc : Array Target) =>
      pure (ForInStep.yield (pushFn acc (f x)))).run,
      P y := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.forIn_cons, pure_bind]
    exact ih _ (hpush init (f x) hinit (hf x List.mem_cons_self))
      (fun z hz => hf z (List.mem_cons_of_mem _ hz))

private theorem list_forIn_nested_pushUniqueTarget_preserves_ns {α : Type} {P : Target → Prop}
    (pushFn : Array Target → Target → Array Target)
    (hpush : ∀ acc t, (∀ z ∈ acc, P z) → P t → ∀ z ∈ pushFn acc t, P z)
    (xs : List α) (f : α → Array Target) (init : Array Target)
    (hinit : ∀ y ∈ init, P y) (hf : ∀ x ∈ xs, ∀ t ∈ f x, P t) :
    ∀ y ∈ (forIn (m := Id) xs init fun (x : α) (acc : Array Target) => do
      let __s ← forIn (m := Id) (f x) acc fun (t : Target) (__s : Array Target) =>
        pure (ForInStep.yield (pushFn __s t))
      pure (ForInStep.yield __s)).run,
      P y := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.forIn_cons]
    rw [Id.run_bind]
    have hinner :
        ∀ y ∈ (forIn (m := Id) (f x) init fun (t : Target) (acc : Array Target) =>
          pure (ForInStep.yield (pushFn acc t))).run,
          P y := by
      rw [← Array.forIn_toList]
      exact list_forIn_pushUniqueTarget_preserves_ns pushFn hpush (f x).toList id init hinit
        (fun t ht => hf x List.mem_cons_self t (Array.mem_toList_iff.mp ht))
    exact ih _ hinner (fun z hz => hf z (List.mem_cons_of_mem _ hz))

private theorem forIn_two_stage_pushUniqueTarget_preserves_ns {P : Target → Prop}
    {n : Nat} {f : Nat → Array Target} {pushFn : Array Target → Target → Array Target}
    {ans : Array (Nat × Target)} {y : Target}
    (hmem : y ∈ (do
      let __s ← forIn (m := Id) [:n] #[] fun (si : Nat) (__s : Array Target) => do
        let __s ← forIn (m := Id) (f si) __s fun (t : Target) (__s : Array Target) =>
          pure (ForInStep.yield (pushFn __s t))
        pure (ForInStep.yield __s)
      let __s ← forIn (m := Id) ans __s fun (x : Nat × Target) (__s : Array Target) =>
        pure (ForInStep.yield (pushFn __s x.snd))
      pure __s).run)
    (hpush : ∀ acc t, (∀ z ∈ acc, P z) → P t → ∀ z ∈ pushFn acc t, P z)
    (hf : ∀ (si : Nat), ∀ t ∈ f si, P t)
    (hans : ∀ p ∈ ans, P p.2) : P y := by
  rw [Id.run_bind] at hmem
  have h1 : ∀ z ∈ (forIn (m := Id) [:n] #[] fun (si : Nat) (__s : Array Target) => do
      let __s ← forIn (m := Id) (f si) __s fun (t : Target) (__s : Array Target) =>
        pure (ForInStep.yield (pushFn __s t))
      pure (ForInStep.yield __s)).run, P z := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    exact list_forIn_nested_pushUniqueTarget_preserves_ns pushFn hpush _ f #[]
      (fun z hz => by simp at hz)
      (fun si _ t ht => hf si t ht)
  rw [← Array.forIn_toList] at hmem
  exact list_forIn_pushUniqueTarget_preserves_ns pushFn hpush ans.toList Prod.snd _ h1
    (fun p hp => hans p (Array.mem_toList_iff.mp hp)) y hmem

private theorem foldl_append_arrays_preserves_ns {α : Type} {P : α → Prop}
    (xs : List (Array α)) (acc : Array α)
    (hacc : ∀ y ∈ acc, P y) (hxs : ∀ a ∈ xs, ∀ y ∈ a, P y) :
    ∀ y ∈ xs.foldl (· ++ ·) acc, P y := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons a rest ih =>
    simp only [List.foldl_cons]
    refine ih (acc ++ a) ?_ (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
    intro y hy
    rcases Array.mem_append.mp hy with h1 | h2
    · exact hacc y h1
    · exact hxs a List.mem_cons_self y h2

private theorem staticSlotCands_notSelf_ns (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat)
    (spec' : TargetSpec) (mentions : TargetSlot → Bool) (selfId : ObjectId)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (hiso : g.StackSelfZoneIsolated selfId) :
    ∀ (si : Nat), ∀ t ∈ (spec'.slots.map fun s =>
      if mentions s then #[]
      else
        let raw := g.legalTargetsForSlot caster s sourceId stackSelfId (chosenXOverride := chosenXOverride)
        match s.groupConstraint? with
        | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
        | none => raw)[si]?.getD #[],
      NotSelfTarget selfId t := by
  intro si t ht
  cases hget : spec'.slots[si]? with
  | none => simp [Array.getElem?_map, hget] at ht
  | some s =>
    simp only [Array.getElem?_map, hget, Option.map_some, Option.getD_some] at ht
    split at ht
    · simp at ht
    · exact cands_of_slot_notSelf_ns g caster s sourceId stackSelfId #[] chosenXOverride
        selfId hres hiso t ht

private theorem candsForSlot_notSelf_ns (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat)
    (spec' : TargetSpec) (mentions : TargetSlot → Bool) (selfId : ObjectId)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (hiso : g.StackSelfZoneIsolated selfId)
    (staticSlotCands : Array (Array Target))
    (hstat : ∀ (si : Nat), ∀ t ∈ staticSlotCands[si]?.getD #[], NotSelfTarget selfId t) :
    ∀ (si : Nat) (prior : Array (Array Target)), ∀ t ∈ (match spec'.slots[si]? with
      | none => #[]
      | some s =>
        if !mentions s then staticSlotCands[si]?.getD #[]
        else
          let raw := g.legalTargetsForSlot caster s sourceId stackSelfId prior chosenXOverride
          match s.groupConstraint? with
          | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
          | none => raw),
      NotSelfTarget selfId t := by
  intro si prior t ht
  cases hget : spec'.slots[si]? with
  | none => simp [hget] at ht
  | some s =>
    simp only [hget] at ht
    split at ht
    · exact hstat si t ht
    · exact cands_of_slot_notSelf_ns g caster s sourceId stackSelfId prior chosenXOverride
        selfId hres hiso t ht

private theorem legalTargetsForSpec_go_preserves_ns {P : Target → Prop}
    (g : Game) (caster : PlayerId) (sourceId : Option ObjectId) (spec' : TargetSpec)
    (staticSlotCands : Array (Array Target))
    (candsForSlot : Nat → Array (Array Target) → Array Target)
    (bucketChosen : Array (Nat × Target) → Array (Array Target))
    (totalPos : Nat) (distinctGrps : Array (Array Nat))
    (rawConstraintGrps : Array (GroupTargetConstraint × Array Nat))
    (hstat : ∀ (si : Nat), ∀ t ∈ staticSlotCands[si]?.getD #[], P t)
    (hcands : ∀ (si : Nat) (prior : Array (Array Target)), ∀ t ∈ candsForSlot si prior, P t)
    (fuel : Nat) (pos : Nat) (chosen : Array (Nat × Target))
    (prevSym? : Option (Nat × Nat × Array Target × Nat))
    (ans : Array (Nat × Target))
    (hch : ∀ p ∈ chosen, P p.2)
    (hres : legalTargetsForSpec.go g caster sourceId spec' staticSlotCands candsForSlot
      bucketChosen totalPos distinctGrps rawConstraintGrps fuel pos chosen prevSym? = some ans) :
    ∀ p ∈ ans, P p.2 := by
  induction fuel generalizing pos chosen prevSym? ans with
  | zero =>
    unfold legalTargetsForSpec.go at hres
    cases hres
  | succ f ihf =>
    unfold legalTargetsForSpec.go at hres
    dsimp only at hres
    split at hres
    · simp only [Option.some.injEq] at hres
      subst hres
      exact hch
    · split at hres
      · next hskip =>
        simp only [Option.some.injEq] at hres
        subst hres
        split at hskip
        · exact ihf _ chosen none _ hch hskip
        · cases hskip
      · have hcur : ∀ (b : Bool), ∀ t ∈ (if b = true then
            candsForSlot (spec'.slotIndexOfPos pos) (bucketChosen chosen)
          else staticSlotCands[spec'.slotIndexOfPos pos]?.getD #[]), P t := by
          intro b t ht
          cases b with
          | false => exact hstat (spec'.slotIndexOfPos pos) t ht
          | true => exact hcands (spec'.slotIndexOfPos pos) (bucketChosen chosen) t ht
        rw [Id.run_bind] at hres
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hres
        split at hres
        · next r hloop =>
          cases r with
          | none =>
            simp only [Id.run_pure] at hres
            cases hres
          | some b =>
            simp only [Id.run_pure, Option.some.injEq] at hres
            subst hres
            refine list_forIn_opt_unit_preserves_ns (P := fun a => ∀ p ∈ a, P p.2) _ _ ?_ b hloop
            intro idx _
            split
            · next ansStep hstep =>
              split at hstep
              · next t hget =>
                split at hstep
                · split at hstep
                  · next subAns hrec =>
                    simp only [Id.run_pure, ForInStep.done.injEq, Prod.mk.injEq,
                      Option.some.injEq] at hstep
                    rcases hstep with ⟨rfl, _⟩
                    refine ihf (pos + 1) (chosen.push (pos, t)) _ subAns ?_ hrec
                    intro p hp
                    rcases Array.mem_push.mp hp with hpOld | rfl
                    · exact hch p hpOld
                    · exact hcur _ t (Array.mem_of_getElem? hget)
                  · simp only [Id.run_pure] at hstep; cases hstep
                · simp only [Id.run_pure] at hstep; cases hstep
              · simp only [Id.run_pure] at hstep; cases hstep
            · trivial
            · trivial
            · trivial
            · next val hstep =>
              split at hstep
              · split at hstep
                · split at hstep
                  · simp only [Id.run_pure] at hstep; cases hstep
                  · simp only [Id.run_pure] at hstep; cases hstep
                · simp only [Id.run_pure] at hstep; cases hstep
              · simp only [Id.run_pure] at hstep; cases hstep
        · simp only [Id.run_pure] at hres
          cases hres

private theorem legalTargetsForSpec_notSelf_ns (g : Game) (caster : PlayerId) (spec : TargetSpec)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat) (selfId : ObjectId)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (hiso : g.StackSelfZoneIsolated selfId) :
    ∀ t ∈ g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride,
      NotSelfTarget selfId t := by
  intro t hmem
  unfold legalTargetsForSpec at hmem
  dsimp only at hmem
  generalize g.pruneInactiveOnlyIfSpec caster
    (g.expandForEachSpec caster spec false stackSelfId sourceId)
    sourceId stackSelfId chosenXOverride = spec' at hmem
  cases hlist : spec'.slots.toList with
  | nil =>
    rw [hlist] at hmem
    simp at hmem
  | cons s0 rest =>
    cases rest with
    | nil =>
      rw [hlist] at hmem
      dsimp only at hmem
      have hraw := legalTargetsForSlot_notSelf_ns g caster s0 sourceId stackSelfId #[]
        chosenXOverride selfId hres hiso
      cases hgc : s0.groupConstraint? with
      | none =>
        simp only [hgc] at hmem
        split at hmem
        · split at hmem
          · exact hraw t hmem
          · simp at hmem
        · split at hmem
          · split at hmem
            · exact hraw t hmem
            · simp at hmem
          · split at hmem
            · exact hraw t hmem
            · simp at hmem
      | some gc =>
        simp only [hgc] at hmem
        split at hmem
        · split at hmem
          · exact hraw t (Array.mem_filter.mp hmem).1
          · simp at hmem
        · split at hmem
          · split at hmem
            · exact hraw t (Array.mem_filter.mp hmem).1
            · simp at hmem
          · split at hmem
            · exact hraw t (Array.mem_filter.mp hmem).1
            · simp at hmem
    | cons s1 tail =>
      rw [hlist] at hmem
      dsimp only at hmem
      split at hmem
      · split at hmem
        · rw [← Array.foldl_toList] at hmem
          exact foldl_append_arrays_preserves_ns
            (P := NotSelfTarget selfId)
            (spec'.slots.map fun s =>
              let raw := g.legalTargetsForSlot caster s sourceId stackSelfId (chosenXOverride := chosenXOverride)
              match s.groupConstraint? with
              | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
              | none => raw).toList #[]
            (fun y hy => by simp at hy)
            (fun cs hcs => by
              have hcsArr := Array.mem_toList_iff.mp hcs
              rcases Array.mem_map.mp hcsArr with ⟨s, _, rfl⟩
              exact cands_of_slot_notSelf_ns g caster s sourceId stackSelfId #[]
                chosenXOverride selfId hres hiso)
            t hmem
        · simp at hmem
      · split at hmem
        · simp at hmem
        · next ans hgoRes =>
          have hans : ∀ p ∈ ans, NotSelfTarget selfId p.2 :=
            legalTargetsForSpec_go_preserves_ns g caster sourceId spec' _ _ _ _ _ _
              (staticSlotCands_notSelf_ns g caster sourceId stackSelfId chosenXOverride spec' _
                selfId hres hiso)
              (candsForSlot_notSelf_ns g caster sourceId stackSelfId chosenXOverride spec' _ selfId
                hres hiso _
                (staticSlotCands_notSelf_ns g caster sourceId stackSelfId chosenXOverride spec' _
                  selfId hres hiso))
              _ 0 #[] none ans (fun p hp => by simp at hp) hgoRes
          exact forIn_two_stage_pushUniqueTarget_preserves_ns hmem
            (fun acc t' hacc ht' => pushUniqueTarget_preserves_ns hacc ht')
            (fun si t' ht' =>
              candsForSlot_notSelf_ns g caster sourceId stackSelfId chosenXOverride spec' _ selfId
                hres hiso _
                (staticSlotCands_notSelf_ns g caster sourceId stackSelfId chosenXOverride spec' _
                  selfId hres hiso)
                si _ t' ht')
            hans

/-- CR 115.5: For *every* `TargetSpec`, `Game.legalTargetsForSpec` excludes
both `Target.card selfId` and `Target.permanent selfId`. -/
theorem legalTargetsForSpec_not_mem_self (g : Game) (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none) (selfId : ObjectId)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (hiso : g.StackSelfZoneIsolated selfId) :
    Target.card selfId ∉
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride ∧
    Target.permanent selfId ∉
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride := by
  have hall := legalTargetsForSpec_notSelf_ns g caster spec sourceId stackSelfId
    chosenXOverride selfId hres hiso
  exact ⟨fun h => (hall _ h).1 rfl, fun h => (hall _ h).2 rfl⟩

/-- CR 115.5: `Game.legalTargets` excludes both `Target.card selfId` and
`Target.permanent selfId` whenever `selfStackId` resolves to `some selfId`. -/
theorem legalTargets_not_mem_self (g : Game) (caster : PlayerId) (effect : Effect)
    (sourceId : Option ObjectId := none) (selfId : ObjectId)
    (hres : g.SelfStackIdResolvesTo sourceId none selfId)
    (hiso : g.StackSelfZoneIsolated selfId) :
    Target.card selfId ∉ g.legalTargets caster effect sourceId ∧
    Target.permanent selfId ∉ g.legalTargets caster effect sourceId :=
  legalTargetsForSpec_not_mem_self g caster effect.effectiveTargetSpec sourceId none none
    selfId hres hiso

/-- CR 115.5 / 603.3d: `Game.legalTriggerTargets` for a triggered ability `selfId`
on the stack excludes both `Target.card selfId` and `Target.permanent selfId`. -/
theorem legalTriggerTargets_not_mem_self (g : Game) (p : PlayerId) (ab : TriggeredAbility)
    (sourceId : Option ObjectId := none) (selfId : ObjectId)
    (hiso : g.StackSelfZoneIsolated selfId) :
    Target.card selfId ∉ g.legalTriggerTargets p ab sourceId (some selfId) ∧
    Target.permanent selfId ∉ g.legalTriggerTargets p ab sourceId (some selfId) :=
  legalTargetsForSpec_not_mem_self g p ab.targetSpec sourceId (some selfId) none selfId
    (SelfStackIdResolvesTo.of_explicit g sourceId selfId) hiso

/-! ### Sole-Stack-Object Emptiness & `effectHasEnoughTargets` -/

private theorem foldl_pushUniqueTarget_empty_of_all_empty_ns {α : Type}
    (xs : Array α) (f : α → Array Target)
    (hf : ∀ x ∈ xs, f x = #[]) :
    xs.foldl (fun acc x => (f x).foldl pushUniqueTarget acc) #[] = #[] := by
  rw [← Array.foldl_toList]
  have hgo : ∀ (ls : List α), (∀ x ∈ ls, f x = #[]) →
      ls.foldl (fun acc x => (f x).foldl pushUniqueTarget acc) #[] = #[] := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hls
      simp only [List.foldl_cons, hls x List.mem_cons_self]
      exact ih (fun y hy => hls y (List.mem_cons_of_mem _ hy))
  exact hgo xs.toList (fun x hx => hf x (Array.mem_toList_iff.mp hx))

private theorem filterMap_eq_empty_of_all_none_ns {α β : Type} (xs : Array α)
    (f : α → Option β) (hall : ∀ x ∈ xs, f x = none) :
    xs.filterMap f = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  cases hsz : (xs.filterMap f).size with
  | zero => rfl
  | succ n =>
    exfalso
    have hpos : 0 < (xs.filterMap f).size := by omega
    rcases Array.mem_filterMap.mp (Array.getElem_mem hpos) with ⟨x, hx, hfx⟩
    rw [hall x hx] at hfx
    cases hfx

/-- CR 115.5: If `selfId` is the only object on `g.stack` (every stack entry
has `objectId = selfId`), then `legalTargetsForDomainLeaf` for any stack-only
`.object` domain returns `#[]`. -/
theorem legalTargetsForDomainLeaf_object_stack_empty_of_only_self (g : Game) (caster : PlayerId)
    (zs : ZoneSetSpec) (pred : ObjectPred) (sourceId : Option ObjectId)
    (selfId : ObjectId) (env : EvalEnv)
    (hzones : ∀ zk ∈ zs.zones, zk = .stack)
    (honly : ∀ e ∈ g.stack, e.objectId = selfId) :
    legalTargetsForDomainLeaf g caster (.object zs pred) sourceId (some selfId) env = #[] := by
  unfold legalTargetsForDomainLeaf
  dsimp only
  apply foldl_pushUniqueTarget_empty_of_all_empty_ns
  intro zk hzk
  have hzkEq : zk = .stack := hzones zk hzk
  subst hzkEq
  apply filterMap_eq_empty_of_all_none_ns
  intro e he
  have hid : e.objectId = selfId := honly e he
  cases hfind : g.findObject? e.objectId with
  | none => simp
  | some o =>
    have hoid : o.id = selfId := (g.findObject?_get_id e.objectId o hfind).trans hid
    have hbeq : (some o.id == some selfId) = true :=
      (some_objectId_beq_iff_ns o.id selfId).mpr hoid
    simp [bne, hbeq]

/-- CR 115.5: If `selfId` is the only object on `g.stack`, then
`legalTargetsForDomainLeaf` for any `.stackAbility` domain returns `#[]`. -/
theorem legalTargetsForDomainLeaf_stackAbility_empty_of_only_self (g : Game) (caster : PlayerId)
    (ctrl : PlayerFilter) (srcPred : ObjectPred) (kind : StackAbilityTargetKind)
    (singleOnly : Bool) (targets? : Option ObjectOrPlayerExpr)
    (sourceId : Option ObjectId) (selfId : ObjectId) (env : EvalEnv)
    (honly : ∀ e ∈ g.stack, e.objectId = selfId) :
    legalTargetsForDomainLeaf g caster
      (.stackAbility ctrl srcPred kind singleOnly targets?)
      sourceId (some selfId) env = #[] := by
  unfold legalTargetsForDomainLeaf
  dsimp only
  apply filterMap_eq_empty_of_all_none_ns
  intro e he
  have hid : e.objectId = selfId := honly e he
  cases hfind : g.findObject? e.objectId with
  | none => simp
  | some o =>
    have hoid : o.id = selfId := (g.findObject?_get_id e.objectId o hfind).trans hid
    have hbeq : (some o.id == some selfId) = true :=
      (some_objectId_beq_iff_ns o.id selfId).mpr hoid
    simp [bne, hbeq]

/-- CR 115.5: If `selfId` is the only object on `g.stack`, then
`Game.legalTargetsForDomain` returns `#[]` for any stack-only `TargetDomain`
(including `.anyOf` combinations of spells and abilities). -/
theorem legalTargetsForDomain_stackOnly_empty_of_only_self (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (selfId : ObjectId)
    (priorTargetSlots : Array (Array Target)) (chosenXOverride : Option Nat)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (honly : ∀ e ∈ g.stack, e.objectId = selfId) :
    ∀ (domain : TargetDomain), domain.IsStackOnly →
      g.legalTargetsForDomain caster domain sourceId stackSelfId
        priorTargetSlots chosenXOverride = #[] := by
  intro domain hso
  have haux : ∀ (n : Nat) (d : TargetDomain), sizeOf d ≤ n → d.IsStackOnly →
      g.legalTargetsForDomain caster d sourceId stackSelfId
        priorTargetSlots chosenXOverride = #[] := by
    intro n
    induction n with
    | zero =>
      intro d hle
      have hpos : 0 < sizeOf d := by cases d <;> simp <;> omega
      omega
    | succ m ih =>
      intro d hle hdso
      cases d with
      | anyOf ds =>
        unfold TargetDomain.IsStackOnly at hdso
        unfold legalTargetsForDomain
        dsimp only
        apply foldl_pushUniqueTarget_empty_of_all_empty_ns ds.attach
        intro ⟨sub, hsub⟩ _
        have hsz : sizeOf sub < sizeOf (TargetDomain.anyOf ds) := by
          have h1 : sizeOf sub < sizeOf ds := Array.sizeOf_lt_of_mem hsub
          simp only [TargetDomain.anyOf.sizeOf_spec]
          omega
        have hsubSo : sub.IsStackOnly := hdso sub hsub
        exact ih sub (by omega) hsubSo
      | stackAbility ctrl srcPred kind singleOnly targets? =>
        rcases legalTargetsForDomain_nonAnyOf_eq_ns g caster
          (.stackAbility ctrl srcPred kind singleOnly targets?) sourceId stackSelfId
          priorTargetSlots chosenXOverride selfId (fun _ h => by cases h) hres with ⟨env, heq⟩
        rw [heq]
        exact legalTargetsForDomainLeaf_stackAbility_empty_of_only_self g caster ctrl srcPred kind
          singleOnly targets? sourceId selfId env honly
      | object zs pred =>
        unfold TargetDomain.IsStackOnly at hdso
        rcases legalTargetsForDomain_nonAnyOf_eq_ns g caster (.object zs pred) sourceId stackSelfId
          priorTargetSlots chosenXOverride selfId (fun _ h => by cases h) hres with ⟨env, heq⟩
        rw [heq]
        exact legalTargetsForDomainLeaf_object_stack_empty_of_only_self g caster zs pred sourceId
          selfId env hdso honly
      | player _ | anyTarget _ | gameZone | emblemOrTracker =>
        unfold TargetDomain.IsStackOnly at hdso
        exact False.elim hdso
  exact haux (sizeOf domain) domain (Nat.le_refl _) hso

/-- CR 115.5: A single-slot required stack-only `TargetSpec` (e.g., `"target
spell"` or `"target activated ability"`) has empty `legalTargetsForSpec` when
`selfId` is the only object on `g.stack`. -/
theorem legalTargetsForSpec_single_stackOnly_empty_of_only_self (g : Game) (caster : PlayerId)
    (slot : TargetSlot) (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat)
    (selfId : ObjectId)
    (hso : slot.domain.IsStackOnly)
    (hnoForEach : slot.forEach? = none) (hnoXBound : slot.xBound? = none)
    (hnoOnlyIf : slot.onlyIf? = none) (hnoAlt : slot.altDomainIf? = none)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (honly : ∀ e ∈ g.stack, e.objectId = selfId) :
    g.legalTargetsForSpec caster { slots := #[slot] } sourceId stackSelfId chosenXOverride = #[] := by
  have hexp : g.expandForEachSpec caster { slots := #[slot] } false stackSelfId sourceId =
      { slots := #[slot] } := by
    unfold expandForEachSpec
    simp [hnoForEach, hnoXBound]
  have hprune : g.pruneInactiveOnlyIfSpec caster { slots := #[slot] } sourceId stackSelfId
      chosenXOverride = { slots := #[slot] } := by
    unfold pruneInactiveOnlyIfSpec
    simp [hnoOnlyIf]
  have hslotEmpty : g.legalTargetsForSlot caster slot sourceId stackSelfId #[] chosenXOverride = #[] := by
    unfold legalTargetsForSlot effectiveSlotDomain
    simp only [hnoOnlyIf, hnoAlt]
    exact legalTargetsForDomain_stackOnly_empty_of_only_self g caster sourceId stackSelfId
      selfId #[] chosenXOverride hres honly slot.domain hso
  unfold legalTargetsForSpec
  rw [hexp]
  dsimp only
  rw [hprune]
  dsimp only
  rw [hslotEmpty]
  cases slot.groupConstraint? <;> simp

/-- CR 115.5: A required single-slot stack-only effect (`minCount ≥ 1`,
`allowsZeroTargets = false`) has `effectHasEnoughTargets = false` when `selfId`
is the only object on `g.stack` (and either `allowFreeX = false`,
`stackSelfId = some selfId`, or `g.proposedSpell.isSome`). -/
theorem effectHasEnoughTargets_single_stackOnly_false_of_only_self (g : Game) (p : PlayerId)
    (e : Effect) (slot : TargetSlot)
    (sourceId stackSelfId : Option ObjectId) (selfId : ObjectId)
    (allowFreeX : Bool := true)
    (heff : e.effectiveTargetSpec = { slots := #[slot] })
    (htgts : e.targets = { slots := #[slot] })
    (hso : slot.domain.IsStackOnly)
    (hnoForEach : slot.forEach? = none) (hnoXBound : slot.xBound? = none)
    (hnoOnlyIf : slot.onlyIf? = none) (hnoAlt : slot.altDomainIf? = none)
    (hnoDiv : slot.division? = none)
    (hmin : 1 ≤ slot.minCount) (hmax : 0 < slot.maxCount)
    (hnoZero : e.allowsZeroTargets = false)
    (hnoFreeX : allowFreeX = false ∨ stackSelfId.isSome = true ∨ g.proposedSpell.isSome = true)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (honly : ∀ se ∈ g.stack, se.objectId = selfId) :
    g.effectHasEnoughTargets p e sourceId stackSelfId allowFreeX = false := by
  have hexpE : g.expandEachOpponentEffect p e stackSelfId sourceId = e := by
    unfold expandEachOpponentEffect
    simp [htgts, hnoForEach, hnoXBound]
  have hprune : g.pruneInactiveOnlyIfSpec p { slots := #[slot] } sourceId stackSelfId none =
      { slots := #[slot] } := by
    unfold pruneInactiveOnlyIfSpec
    simp [hnoOnlyIf]
  have hspecEmpty : g.legalTargetsForSpec p { slots := #[slot] } sourceId stackSelfId none = #[] :=
    legalTargetsForSpec_single_stackOnly_empty_of_only_self g p slot sourceId stackSelfId none
      selfId hso hnoForEach hnoXBound hnoOnlyIf hnoAlt hres honly
  have hnotEmpty : ({ slots := #[slot] } : TargetSpec).isEmpty = false := by
    simp [TargetSpec.isEmpty]
  have hmaxNe : ({ slots := #[slot] } : TargetSpec).maxTargetCount ≠ 0 := by
    unfold TargetSpec.maxTargetCount
    rw [← Array.foldl_toList]
    have h1 : (#[slot] : Array TargetSlot).toList = [slot] := rfl
    rw [h1]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
    omega
  have hmaxEqFalse : (({ slots := #[slot] } : TargetSpec).maxTargetCount == 0) = false :=
    beq_false_of_ne hmaxNe
  have hnoDivSpec : ({ slots := #[slot] } : TargetSpec).dividedDamage? = none := by
    unfold TargetSpec.dividedDamage? TargetSpec.divisionInfo?
    simp [hnoDiv]
  have hnoZeroSpec : ({ slots := #[slot] } : TargetSpec).allowsZero = false := by
    unfold TargetSpec.allowsZero TargetSlot.allowsZero CountRange.allowsZero
    have hne : slot.count.minCount ≠ 0 := by
      have : slot.minCount = slot.count.minCount := rfl
      omega
    simp [beq_false_of_ne hne]
  unfold effectHasEnoughTargets
  rw [hexpE]
  dsimp only
  rw [heff, hprune]
  simp only [hnotEmpty, hmaxEqFalse, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hnoDivSpec, hnoZero, hnoZeroSpec, hspecEmpty, Array.isEmpty_empty, Bool.not_true]
  rcases hnoFreeX with h1 | h2 | h3
  · simp [h1]
  · cases stackSelfId with
    | none => simp at h2
    | some _ => simp
  · cases hprop : g.proposedSpell with
    | none => simp [hprop] at h3
    | some _ => simp

end CoreSelfExclusion

/-! ## Section 2: `CoreInv` & Stack-Entry Producers Establish `StackSelfZoneIsolated` -/

section CoreInvAndProducers

/-- Under `Game.CoreInv`, any fresh `ObjectId` with `g.nextObjectId ≤ newId.raw`
is absent from `g.objects` and from every player's `hand`, `library`, and
`graveyard`. -/
theorem coreInv_fresh_id_absent (g : Game) (hinv : g.CoreInv) (newId : ObjectId)
    (hfresh : g.nextObjectId ≤ newId.raw) :
    (∀ o ∈ g.objects, o.id ≠ newId) ∧
    (∀ pl ∈ g.players, newId ∉ pl.hand ∧ newId ∉ pl.library ∧ newId ∉ pl.graveyard) := by
  have hnoObj : ∀ o ∈ g.objects, o.id ≠ newId := by
    intro o ho heq
    have hlt := hinv.objIdBounds o ho
    rw [heq] at hlt
    omega
  have hnotHas : ¬ g.HasObject newId := by
    intro hhas
    unfold HasObject at hhas
    cases hfind : g.findObject? newId with
    | none => simp [hfind] at hhas
    | some o =>
      exact hnoObj o (findObject?_mem_objects_ns g newId o hfind)
        (g.findObject?_get_id newId o hfind)
  refine ⟨hnoObj, fun pl hpl => ?_⟩
  have ⟨hlib, hhand, hgy⟩ := hinv.ownedZonesIntegrity pl hpl
  exact ⟨fun h => hnotHas (hhand newId h),
    fun h => hnotHas (hlib newId h),
    fun h => hnotHas (hgy newId h)⟩

private theorem putObject_objects_mem_ns (g : Game) (o x : GameObject)
    (hx : x ∈ (g.putObject o).objects) : x ∈ g.objects ∨ x = o := by
  unfold putObject at hx
  dsimp only at hx
  cases hcond : (g.stateIndex.objCount == g.objects.size) with
  | true =>
    simp only [hcond, ↓reduceIte] at hx
    split at hx
    · next i hfind =>
      rcases Array.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      have hj' : j < g.objects.size := by simpa using hj
      by_cases hij : i = j
      · right; subst hij; rw [Array.getElem_set_self]
      · left; simp only [Array.getElem_set, hij, ↓reduceIte]; exact Array.getElem_mem hj'
    · rcases Array.mem_push.mp hx with h1 | rfl
      · exact Or.inl h1
      · exact Or.inr rfl
  | false =>
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hx
    split at hx
    · next i hfind =>
      rcases Array.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      have hj' : j < g.objects.size := by simpa using hj
      by_cases hij : i = j
      · right; subst hij; rw [Array.getElem_set_self]
      · left; simp only [Array.getElem_set, hij, ↓reduceIte]; exact Array.getElem_mem hj'
    · rcases Array.mem_push.mp hx with h1 | rfl
      · exact Or.inl h1
      · exact Or.inr rfl

private theorem putObject_players_ns (g : Game) (o : GameObject) :
    (g.putObject o).players = g.players := by
  unfold putObject
  dsimp only
  by_cases hcond : (g.stateIndex.objCount == g.objects.size) = true <;>
    (simp only [hcond, ↓reduceIte]; split <;> rfl)

private theorem removeObjectById_objects_mem_ns (g : Game) (id : ObjectId) (x : GameObject)
    (hx : x ∈ (g.removeObjectById id).objects) : x ∈ g.objects := by
  unfold removeObjectById at hx
  dsimp only at hx
  by_cases hcond : (g.stateIndex.objCount == g.objects.size) = true
  · simp only [hcond] at hx
    split at hx
    · exact Array.mem_of_mem_eraseIdx hx
    · exact hx
  · simp only [hcond] at hx
    split at hx
    · exact Array.mem_of_mem_eraseIdx hx
    · exact hx

private theorem removeObjectById_players_ns (g : Game) (id : ObjectId) :
    (g.removeObjectById id).players = g.players := by
  unfold removeObjectById
  dsimp only
  by_cases hcond : (g.stateIndex.objCount == g.objects.size) = true <;>
    (simp only [hcond, ↓reduceIte]; split <;> rfl)

private theorem insertIntoZoneList_stack_eq_ns (g : Game) (id : ObjectId)
    (libPos : Option LibraryPosition) :
    g.insertIntoZoneList id .stack libPos = g := by
  rfl

private theorem stripFromZoneList_preserves_not_mem_ns (g : Game) (oldId newId : ObjectId)
    (z : Zone)
    (hnot : ∀ pl ∈ g.players, newId ∉ pl.hand ∧ newId ∉ pl.library ∧ newId ∉ pl.graveyard) :
    ∀ pl ∈ (g.stripFromZoneList oldId z).players,
      newId ∉ pl.hand ∧ newId ∉ pl.library ∧ newId ∉ pl.graveyard := by
  have hfilter : ∀ (xs : Array ObjectId), newId ∉ xs → newId ∉ xs.filter (· != oldId) :=
    fun xs h hmem => h (Array.mem_filter.mp hmem).1
  have hsetPlayer : ∀ (p : PlayerId) (f : Player → Player),
      (∀ pl ∈ g.players,
        (newId ∉ pl.hand ∧ newId ∉ pl.library ∧ newId ∉ pl.graveyard) →
        (newId ∉ (f pl).hand ∧ newId ∉ (f pl).library ∧ newId ∉ (f pl).graveyard)) →
      ∀ pl ∈ (g.modifyPlayer p f).players,
        newId ∉ pl.hand ∧ newId ∉ pl.library ∧ newId ∉ pl.graveyard := by
    intro p f hf pl hpl
    unfold modifyPlayer at hpl
    dsimp only at hpl
    split at hpl
    · next hp =>
      rcases Array.mem_iff_getElem.mp hpl with ⟨i, hi, rfl⟩
      have hi' : i < g.players.size := by simpa using hi
      by_cases heq : p.idx = i
      · subst heq
        rw [Array.getElem_set_self]
        exact hf g.players[p.idx] (Array.getElem_mem hp) (hnot _ (Array.getElem_mem hp))
      · simp only [Array.getElem_set, heq, ↓reduceIte]
        exact hnot _ (Array.getElem_mem hi')
    · exact hnot pl hpl
  unfold stripFromZoneList
  cases z with
  | library p =>
    exact hsetPlayer p _ fun pl _ ⟨hh, hl, hg⟩ => ⟨hh, hfilter pl.library hl, hg⟩
  | hand p =>
    exact hsetPlayer p _ fun pl _ ⟨hh, hl, hg⟩ => ⟨hfilter pl.hand hh, hl, hg⟩
  | graveyard p =>
    exact hsetPlayer p _ fun pl _ ⟨hh, hl, hg⟩ => ⟨hh, hl, hfilter pl.graveyard hg⟩
  | battlefield | stack | exile | command | ante | outside _ =>
    exact hnot

private theorem remapPerpetualEffects_objects_ns (g : Game) (oldId newId : ObjectId) :
    (g.remapPerpetualEffects oldId newId).objects = g.objects := by
  unfold remapPerpetualEffects
  split
  · rfl
  · split <;> rfl

private theorem remapPerpetualEffects_players_ns (g : Game) (oldId newId : ObjectId) :
    (g.remapPerpetualEffects oldId newId).players = g.players := by
  unfold remapPerpetualEffects
  split
  · rfl
  · split <;> rfl

private theorem replaceObjectMoved_objects_mem_ns (g : Game) (oldId : ObjectId) (fresh : GameObject)
    (x : GameObject) (hx : x ∈ (g.replaceObjectMoved oldId fresh).objects) :
    x ∈ g.objects ∨ x = fresh := by
  unfold replaceObjectMoved at hx
  rcases putObject_objects_mem_ns (g.removeObjectById oldId) fresh x hx with h1 | rfl
  · exact Or.inl (removeObjectById_objects_mem_ns g oldId x h1)
  · exact Or.inr rfl

private theorem replaceObjectMoved_players_ns (g : Game) (oldId : ObjectId) (fresh : GameObject) :
    (g.replaceObjectMoved oldId fresh).players = g.players := by
  unfold replaceObjectMoved
  rw [putObject_players_ns, removeObjectById_players_ns]

/-- CR 115.5: Under `Game.CoreInv`, creating an activated or triggered ability
(or any stack object) via `applyZoneCreatedEvent` with `object.zone = .stack`
and fresh `newId` establishes `StackSelfZoneIsolated` on the resulting game. -/
theorem applyZoneCreatedEvent_stack_isolated (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat)
    (hinv : g.CoreInv) (hzone : object.zone = .stack)
    (hfresh : g.nextObjectId ≤ (object.id.getD ⟨g.nextObjectId⟩).raw) :
    (g.applyZoneCreatedEvent object controller evIdx?).StackSelfZoneIsolated
      (object.id.getD ⟨g.nextObjectId⟩) := by
  let newId := object.id.getD ⟨g.nextObjectId⟩
  have ⟨hnoObj, hnoOwned⟩ := coreInv_fresh_id_absent g hinv newId hfresh
  have heff : object.zone.toOwnerZone object.owner = .stack := by rw [hzone]; rfl
  unfold applyZoneCreatedEvent
  dsimp only
  simp only [heff]
  rw [insertIntoZoneList_stack_eq_ns]
  constructor
  · intro x hx hEq
    rcases putObject_objects_mem_ns g _ x hx with hOld | rfl
    · exact False.elim (hnoObj x hOld hEq)
    · rfl
  · rw [putObject_players_ns]
    exact hnoOwned

/-- CR 115.5 / 707.10: Under `Game.CoreInv`, copying a spell or ability on the
stack via `applyStackObjectEvent (.copied ..)` with fresh `newId` establishes
`StackSelfZoneIsolated` on the resulting game. -/
theorem applyStackObjectEvent_copied_isolated (g : Game) (original : ObjectId)
    (copy : EventObject) (controller : PlayerId) (evIdx? : Option Nat)
    (hinv : g.CoreInv)
    (hfresh : g.nextObjectId ≤ (copy.id.getD ⟨g.nextObjectId⟩).raw) :
    (g.applyStackObjectEvent (.copied original copy controller) evIdx?).StackSelfZoneIsolated
      (copy.id.getD ⟨g.nextObjectId⟩) := by
  let newId := copy.id.getD ⟨g.nextObjectId⟩
  have ⟨hnoObj, hnoOwned⟩ := coreInv_fresh_id_absent g hinv newId hfresh
  unfold applyStackObjectEvent
  dsimp only
  constructor
  · intro x hx hEq
    rcases putObject_objects_mem_ns g _ x hx with hOld | rfl
    · exact False.elim (hnoObj x hOld hEq)
    · cases (g.findObject? original).filter (·.zone == .stack) <;> rfl
  · rw [putObject_players_ns]
    exact hnoOwned

/-- CR 115.5: Under `Game.CoreInv`, moving a card onto the stack via
`applyZoneMovedEvent` with `toZone = .stack` and fresh `newId` establishes
`StackSelfZoneIsolated` on the resulting game (across both existing-object and
fresh-object branches). -/
theorem applyZoneMovedEvent_stack_isolated (g : Game) (before after : EventObject)
    (fromZone : Zone) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (evIdx? : Option Nat)
    (hinv : g.CoreInv)
    (hfresh : g.nextObjectId ≤ (after.id.getD ⟨g.nextObjectId⟩).raw) :
    (g.applyZoneMovedEvent before after fromZone .stack entersWith libPos evIdx?).StackSelfZoneIsolated
      (after.id.getD ⟨g.nextObjectId⟩) := by
  let newId := after.id.getD ⟨g.nextObjectId⟩
  have ⟨hnoObj, hnoOwned⟩ := coreInv_fresh_id_absent g hinv newId hfresh
  have heff : Zone.stack.toOwnerZone after.owner = .stack := rfl
  have hzb : (Zone.stack == Zone.battlefield) = false := rfl
  have hstripObjsEq : ∀ (oid : ObjectId), (g.stripFromZoneList oid fromZone).objects = g.objects := by
    intro oid
    unfold stripFromZoneList
    cases fromZone <;> simp only [modifyPlayer] <;> first | rfl | (split <;> rfl)
  unfold applyZoneMovedEvent
  dsimp only
  simp only [heff, hzb, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hexist : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == fromZone)) with
  | some existing =>
    dsimp only
    rw [insertIntoZoneList_stack_eq_ns]
    have hstripOwned := stripFromZoneList_preserves_not_mem_ns g existing.id newId fromZone hnoOwned
    have hstripObj : ∀ x ∈ (g.stripFromZoneList existing.id fromZone).objects, x.id ≠ newId := by
      rw [hstripObjsEq]; exact hnoObj
    constructor
    · intro x hx hEq
      change x ∈ (((g.stripFromZoneList existing.id fromZone).replaceObjectMoved existing.id _).remapPerpetualEffects existing.id newId).objects at hx
      rw [remapPerpetualEffects_objects_ns] at hx
      rcases replaceObjectMoved_objects_mem_ns _ _ _ x hx with hOld | rfl
      · exact False.elim (hstripObj x hOld hEq)
      · unfold materializeMovedObject; rfl
    · intro pl hpl
      change pl ∈ (((g.stripFromZoneList existing.id fromZone).replaceObjectMoved existing.id _).remapPerpetualEffects existing.id newId).players at hpl
      rw [remapPerpetualEffects_players_ns, replaceObjectMoved_players_ns] at hpl
      exact hstripOwned pl hpl
  | none =>
    dsimp only
    split
    · rw [insertIntoZoneList_stack_eq_ns]
      have hstripOwned : ∀ pl ∈ (match before.id with
          | some bid => g.stripFromZoneList bid fromZone
          | none => g).players,
          newId ∉ pl.hand ∧ newId ∉ pl.library ∧ newId ∉ pl.graveyard := by
        cases before.id with
        | none => exact hnoOwned
        | some bid => exact stripFromZoneList_preserves_not_mem_ns g bid newId fromZone hnoOwned
      have hstripObj : ∀ x ∈ (match before.id with
          | some bid => g.stripFromZoneList bid fromZone
          | none => g).objects, x.id ≠ newId := by
        cases before.id with
        | none => exact hnoObj
        | some bid =>
          rw [hstripObjsEq]; exact hnoObj
      constructor
      · intro x hx hEq
        cases hbid : before.id with
        | none =>
          simp only [hbid] at hx
          rcases putObject_objects_mem_ns g _ x hx with hOld | rfl
          · exact False.elim (hnoObj x hOld hEq)
          · unfold materializeMovedObject; rfl
        | some bid =>
          simp only [hbid] at hx
          change x ∈ (((g.stripFromZoneList bid fromZone).putObject _).remapPerpetualEffects bid newId).objects at hx
          rw [remapPerpetualEffects_objects_ns] at hx
          rcases putObject_objects_mem_ns (g.stripFromZoneList bid fromZone) _ x hx with hOld | rfl
          · rw [hstripObjsEq] at hOld
            exact False.elim (hnoObj x hOld hEq)
          · unfold materializeMovedObject; rfl
      · intro pl hpl
        cases hbid : before.id with
        | none =>
          simp only [hbid] at hpl
          change pl ∈ (g.putObject _).players at hpl
          rw [putObject_players_ns] at hpl
          exact hnoOwned pl hpl
        | some bid =>
          simp only [hbid] at hpl
          change pl ∈ (((g.stripFromZoneList bid fromZone).putObject _).remapPerpetualEffects bid newId).players at hpl
          rw [remapPerpetualEffects_players_ns, putObject_players_ns] at hpl
          exact stripFromZoneList_preserves_not_mem_ns g bid newId fromZone hnoOwned pl hpl
    · exact ⟨fun o ho hEq => False.elim (hnoObj o ho hEq), hnoOwned⟩

/-- `StackSelfZoneIsolated` is preserved by `change (.pending ..)`. -/
theorem StackSelfZoneIsolated.of_change_pending (g : Game) (selfId : ObjectId) (pend : Pending)
    (hiso : g.StackSelfZoneIsolated selfId) :
    (g.change (.pending pend)).StackSelfZoneIsolated selfId := by
  have hobjs : (g.change (.pending pend)).objects = g.objects := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    unfold applyChange
    dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
      updatePhasedOutTracking, pushEvent]; rfl
  have hpls : (g.change (.pending pend)).players = g.players := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    unfold applyChange
    dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
      updatePhasedOutTracking, pushEvent]; rfl
  exact ⟨by rw [hobjs]; exact hiso.1, by rw [hpls]; exact hiso.2⟩

/-- `StackSelfZoneIsolated` is preserved by `Game.applyCastTargetedEvent`. -/
theorem StackSelfZoneIsolated.of_applyCastTargetedEvent (g : Game) (selfId spellId : ObjectId)
    (targets : Array Target) (division skipped : Array Nat)
    (hiso : g.StackSelfZoneIsolated selfId) :
    (g.applyCastTargetedEvent spellId targets division skipped).StackSelfZoneIsolated selfId := by
  unfold applyCastTargetedEvent
  split <;> exact hiso

end CoreInvAndProducers

/-! ## Section 3: Proposed-Spell, Modal & Triggered-Ability Targeting -/

section ProposedModalAndTriggers

/-- CR 115.5 / 601.2c / 602.2b / 603.3d: For any stack spell, activated ability,
or triggered ability `o` (`o.zone = .stack`) satisfying `StackSelfZoneIsolated g o.id`,
`Game.legalProposedTargets p o` contains neither `Target.card o.id` nor
`Target.permanent o.id`. -/
theorem legalProposedTargets_not_mem_self (g : Game) (p : PlayerId) (o : GameObject)
    (hzone : o.zone = .stack) (hiso : g.StackSelfZoneIsolated o.id) :
    Target.card o.id ∉ g.legalProposedTargets p o ∧
    Target.permanent o.id ∉ g.legalProposedTargets p o := by
  have hbase : ∀ t ∈ g.legalProposedTargets p o, NotSelfTarget o.id t := by
    intro t ht
    unfold legalProposedTargets at ht
    dsimp only at ht
    have hself : (if o.zone == .stack then some o.id else none) = some o.id := by
      rw [hzone, zone_beq_stack_self_ns]; rfl
    have hsubFilter : ∀ {xs : Array Target} {f : Target → Bool},
        (∀ x ∈ xs, NotSelfTarget o.id x) → ∀ x ∈ xs.filter f, NotSelfTarget o.id x :=
      fun hxs x hx => hxs x (Array.mem_filter.mp hx).1
    have hstep0 : ∀ (slot : TargetSlot) (src : Option ObjectId)
        (prior : Array (Array Target)) (f : Target → Bool),
        ∀ x ∈ (g.legalTargetsForSlot p slot src (if o.zone == .stack then some o.id else none) prior).filter f,
          NotSelfTarget o.id x := by
      intro slot src prior f
      apply hsubFilter
      rw [hself]
      exact legalTargetsForSlot_notSelf_ns g p slot src (some o.id) prior none o.id
        (SelfStackIdResolvesTo.of_explicit g src o.id) hiso
    -- Every subsequent stage of `legalProposedTargets` either returns `#[]`,
    -- leaves `legal` unchanged, or filters `legal`.
    have hstep1 : ∀ (legal : Array Target), (∀ x ∈ legal, NotSelfTarget o.id x) →
        ∀ x ∈ (if g.currentTargetSlot o != 0 then legal
          else match g.proposedSpell with
          | some prop =>
            if prop.kind == .spell && prop.spellId == o.id &&
                !(prop.resolutionCast && prop.resolutionIgnoreTiming) &&
                !prop.origPerm.any (fun pm => pm.ignoreTiming || pm.asFlash) then
              match (g.staticAbilities o).findSome? fun ab =>
                match ab with
                | .ruleModifying (some (.exists (.filter (.target 0) tgtPred)))
                    (.play (.castAsThoughFlash _ _ true _ _ _ _)) => some tgtPred
                | _ => none with
              | none => legal
              | some tgtPred =>
                let bc := g.baseCard o
                let sorceryNow :=
                  !g.over && !(g.stack.any (·.objectId != o.id)) &&
                    g.step.isMainPhase && g.activePlayer == p
                let hasOtherFlash :=
                  bc.types.contains .instant || KeywordAbility.hasFlash (g.currentKeywords o)
                if sorceryNow || hasOtherFlash then legal
                else
                  let selfEnv : EvalEnv := { controller := p, sourceId := some o.id }
                  legal.filter fun
                    | .permanent tid => (g.findObject? tid).any (fun tObj => EvalExpr.evalObjectPred g selfEnv (.live tObj) tgtPred)
                    | _ => false
            else legal
          | none => legal), NotSelfTarget o.id x := by
      intro legal hleg x hx
      split at hx
      · exact hleg x hx
      · cases hprop : g.proposedSpell with
        | none => simp only [hprop] at hx; exact hleg x hx
        | some prop =>
          simp only [hprop] at hx
          split at hx
          · split at hx
            · exact hleg x hx
            · split at hx
              · exact hleg x hx
              · exact hsubFilter hleg x hx
          · exact hleg x hx
    have hstep2 : ∀ (legal : Array Target) (c : Bool) (f : Target → Bool),
        (∀ x ∈ legal, NotSelfTarget o.id x) →
        ∀ x ∈ (if c then legal.filter f else legal), NotSelfTarget o.id x := by
      intro legal c f hleg x hx
      cases c with
      | false => exact hleg x hx
      | true => exact hsubFilter hleg x hx
    have hstep3 : ∀ (legal : Array Target) (c1 c2 : Bool) (c3 : Prop) [Decidable c3]
        (c4 c5 c6 : Bool) (f1 f2 : Target → Bool),
        (∀ x ∈ legal, NotSelfTarget o.id x) →
        ∀ x ∈ (if c1 then
            if c2 then legal.filter f1 else legal
          else if c3 then legal
          else if c4 then legal
          else if c5 then (if c6 then legal else #[])
          else legal.filter f2), NotSelfTarget o.id x := by
      intro legal c1 c2 c3 _ c4 c5 c6 f1 f2 hleg x hx
      cases c1 with
      | true =>
        cases c2 with
        | true => exact hsubFilter hleg x hx
        | false => exact hleg x hx
      | false =>
        by_cases hc3 : c3
        · simp only [hc3, ↓reduceIte] at hx; exact hleg x hx
        · simp only [hc3, ↓reduceIte] at hx
          cases c4 with
          | true => exact hleg x hx
          | false =>
            cases c5 with
            | true =>
              cases c6 with
              | true => exact hleg x hx
              | false => simp at hx
            | false => exact hsubFilter hleg x hx
    exact hstep3 _ _ _ _ _ _ _ _ _ (hstep2 _ _ _ (hstep1 _ (hstep0 _ _ _ _))) t ht
  exact ⟨fun h => (hbase _ h).1 rfl, fun h => (hbase _ h).2 rfl⟩

/-- CR 115.5: Boolean `contains` form of `legalProposedTargets_not_mem_self`. -/
theorem legalProposedTargets_contains_self_false (g : Game) (p : PlayerId) (o : GameObject)
    (hzone : o.zone = .stack) (hiso : g.StackSelfZoneIsolated o.id) :
    (g.legalProposedTargets p o).contains (Target.card o.id) = false ∧
    (g.legalProposedTargets p o).contains (Target.permanent o.id) = false := by
  have ⟨hcard, hperm⟩ := legalProposedTargets_not_mem_self g p o hzone hiso
  exact ⟨Bool.eq_false_iff.mpr fun h => hcard ((array_contains_target_iff_mem_ns _ _).mp h),
    Bool.eq_false_iff.mpr fun h => hperm ((array_contains_target_iff_mem_ns _ _).mp h)⟩

/-- CR 115.5: For any card face `c` checked for a stack object `selfId`
(`g.findObject? selfId = some o`, `o.zone = .stack`, `StackSelfZoneIsolated g selfId`),
`Game.legalTargetsForFace` excludes both `Target.card selfId` and
`Target.permanent selfId`. -/
theorem legalTargetsForFace_not_mem_self (g : Game) (p : PlayerId) (c : CardDef)
    (chosenMode : Option Nat := none) (tcs : Array TextChange := #[])
    (selfId : ObjectId) (o : GameObject)
    (hfind : g.findObject? selfId = some o) (hzone : o.zone = .stack)
    (hiso : g.StackSelfZoneIsolated selfId) :
    Target.card selfId ∉ g.legalTargetsForFace p c chosenMode tcs (some selfId) ∧
    Target.permanent selfId ∉ g.legalTargetsForFace p c chosenMode tcs (some selfId) := by
  have hres := SelfStackIdResolvesTo.of_stackSource g selfId o hfind hzone
  have hid : o.id = selfId := g.findObject?_get_id selfId o hfind
  have hall : ∀ t ∈ g.legalTargetsForFace p c chosenMode tcs (some selfId),
      NotSelfTarget selfId t := by
    intro t ht
    unfold legalTargetsForFace at ht
    dsimp only at ht
    split at ht
    · rw [← Array.foldl_toList] at ht
      exact foldl_append_preserves_ns _ _ #[] (fun _ h => by simp at h)
        (fun e _ y hy => legalTargetsForSpec_notSelf_ns g p _ (some selfId) none none
          selfId hres hiso y hy) t ht
    · split at ht
      · exact legalTargetsForSpec_notSelf_ns g p _ (some selfId) none none selfId hres hiso t ht
      · split at ht
        · simp only [Option.bind, hfind] at ht
          unfold legalAuraTargetsOf at ht
          have hresAura : g.SelfStackIdResolvesTo
              (some (if c == g.baseCard o then o else { o with printed := c, status := { o.status with faceDown := (c.name == "") } }).id)
              none selfId := by
            split <;> simp only [hid] <;> exact hres
          exact legalTargetsForSpec_notSelf_ns g p _ _ none none selfId hresAura hiso t ht
        · simp at ht
  exact ⟨fun h => (hall _ h).1 rfl, fun h => (hall _ h).2 rfl⟩

/-- CR 115.5: `Game.legalSpellTargets` for a spell `o` on the stack excludes
both `Target.card o.id` and `Target.permanent o.id`. -/
theorem legalSpellTargets_not_mem_self (g : Game) (p : PlayerId) (o : GameObject)
    (hfind : g.findObject? o.id = some o) (hzone : o.zone = .stack)
    (hiso : g.StackSelfZoneIsolated o.id) :
    Target.card o.id ∉ g.legalSpellTargets p o ∧
    Target.permanent o.id ∉ g.legalSpellTargets p o :=
  legalTargetsForFace_not_mem_self g p (g.baseCard o) (g.chosenModeOf o) (g.evalLayer3 o)
    o.id o hfind hzone hiso

/-- CR 115.5 / 700.2a: A modal spell or activated ability on the stack cannot
choose a required single-slot stack-only mode when it is the only object on
`g.stack` (`Game.modeIsChoosable = false`). -/
theorem modeIsChoosable_single_stackOnly_false_of_only_self (g : Game) (p : PlayerId)
    (e : Effect) (slot : TargetSlot)
    (sourceId stackSelfId : Option ObjectId) (selfId : ObjectId)
    (allowFreeX : Bool := true)
    (hreq : e.requiresTarget = true)
    (heff : e.effectiveTargetSpec = { slots := #[slot] })
    (htgts : e.targets = { slots := #[slot] })
    (hso : slot.domain.IsStackOnly)
    (hnoForEach : slot.forEach? = none) (hnoXBound : slot.xBound? = none)
    (hnoOnlyIf : slot.onlyIf? = none) (hnoAlt : slot.altDomainIf? = none)
    (hnoDiv : slot.division? = none)
    (hmin : 1 ≤ slot.minCount) (hmax : 0 < slot.maxCount)
    (hnoZero : e.allowsZeroTargets = false)
    (hnoFreeX : allowFreeX = false ∨ stackSelfId.isSome = true ∨ g.proposedSpell.isSome = true)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (honly : ∀ se ∈ g.stack, se.objectId = selfId) :
    g.modeIsChoosable p e sourceId stackSelfId allowFreeX = false := by
  have hexpE : g.expandEachOpponentEffect p e stackSelfId sourceId = e := by
    unfold expandEachOpponentEffect
    simp [htgts, hnoForEach, hnoXBound]
  have hmaxNe : ({ slots := #[slot] } : TargetSpec).maxTargetCount ≠ 0 := by
    unfold TargetSpec.maxTargetCount
    rw [← Array.foldl_toList]
    have h1 : (#[slot] : Array TargetSlot).toList = [slot] := rfl
    rw [h1]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
    omega
  have hmaxEqFalse : (({ slots := #[slot] } : TargetSpec).maxTargetCount == 0) = false :=
    beq_false_of_ne hmaxNe
  have hnoDivSpec : ({ slots := #[slot] } : TargetSpec).dividedDamage? = none := by
    unfold TargetSpec.dividedDamage? TargetSpec.divisionInfo?
    simp [hnoDiv]
  have hnoZeroSpec : ({ slots := #[slot] } : TargetSpec).allowsZero = false := by
    unfold TargetSpec.allowsZero TargetSlot.allowsZero CountRange.allowsZero
    have hne : slot.count.minCount ≠ 0 := by
      have : slot.minCount = slot.count.minCount := rfl
      omega
    simp [beq_false_of_ne hne]
  have hnotEnough := effectHasEnoughTargets_single_stackOnly_false_of_only_self g p e slot
    sourceId stackSelfId selfId allowFreeX heff htgts hso hnoForEach hnoXBound hnoOnlyIf
    hnoAlt hnoDiv hmin hmax hnoZero hnoFreeX hres honly
  unfold modeIsChoosable
  rw [hexpE]
  dsimp only
  simp only [hreq, Bool.not_true, htgts, hmaxEqFalse, Bool.or_self, Bool.false_or,
    hnoDivSpec, hnoZeroSpec]
  exact hnotEnough

/-- CR 115.5 / 603.3c / 700.2b: A modal triggered ability `obj` on the stack
cannot choose a required single-slot stack-only mode when `obj.id` is the only
object on `g.stack` (`Game.triggerModeChoosable = false`). -/
theorem triggerModeChoosable_single_stackOnly_false_of_only_self (g : Game) (p : PlayerId)
    (obj : GameObject) (e : Effect) (slot : TargetSlot)
    (hzone : obj.zone = .stack)
    (hreq : e.requiresTarget = true)
    (heff : e.effectiveTargetSpec = { slots := #[slot] })
    (htgts : e.targets = { slots := #[slot] })
    (hso : slot.domain.IsStackOnly)
    (hnoForEach : slot.forEach? = none) (hnoXBound : slot.xBound? = none)
    (hnoOnlyIf : slot.onlyIf? = none) (hnoAlt : slot.altDomainIf? = none)
    (hnoDiv : slot.division? = none)
    (hmin : 1 ≤ slot.minCount) (hmax : 0 < slot.maxCount)
    (hnoZero : e.allowsZeroTargets = false)
    (honly : ∀ se ∈ g.stack, se.objectId = obj.id) :
    g.triggerModeChoosable p obj e = false := by
  have hexpE : g.expandEachOpponentEffect p e (some obj.id) obj.sourceId = e := by
    unfold expandEachOpponentEffect
    simp [htgts, hnoForEach, hnoXBound]
  have hnoZeroSpec : ({ slots := #[slot] } : TargetSpec).allowsZero = false := by
    unfold TargetSpec.allowsZero TargetSlot.allowsZero CountRange.allowsZero
    have hne : slot.count.minCount ≠ 0 := by
      have : slot.minCount = slot.count.minCount := rfl
      omega
    simp [beq_false_of_ne hne]
  have hnotEnough := effectHasEnoughTargets_single_stackOnly_false_of_only_self g p e slot
    obj.sourceId (some obj.id) obj.id true heff htgts hso hnoForEach hnoXBound hnoOnlyIf
    hnoAlt hnoDiv hmin hmax hnoZero (Or.inr (Or.inl rfl))
    (SelfStackIdResolvesTo.of_explicit g obj.sourceId obj.id) honly
  unfold triggerModeChoosable
  rw [hexpE]
  dsimp only
  simp only [hzone, zone_beq_stack_self_ns, ↓reduceIte, hreq, Bool.not_true, htgts, hnoZeroSpec,
    Bool.false_or]
  rw [← htgts, hnotEnough, Bool.and_false]

/-- CR 115.5 / 601.2b / 700.2a: `Game.announceMode` rejects choosing a mode of
a modal spell on the stack when the spell itself is the only matching stack
object (`"That mode has no legal target (CR 700.2a)"`). -/
theorem announceMode_spell_self_only_error (g : Game) (p : PlayerId) (mode : Nat)
    (prop : ProposedSpell) (spell : GameObject) (effect : Effect) (slot : TargetSlot)
    (hpend : g.pending = .chooseMode p)
    (hprop : g.proposedSpell = some prop)
    (hkind : prop.kind = .spell)
    (hfind : g.findObject? prop.spellId = some spell)
    (hzone : spell.zone = .stack)
    (hmodal : (g.baseCard spell).isModal = true)
    (hmode : (g.evalSpellModes p spell)[mode]? = some effect)
    (hpay : g.sourceStillPayable prop = true)
    (hreq : effect.requiresTarget = true)
    (heff : effect.effectiveTargetSpec = { slots := #[slot] })
    (htgts : effect.targets = { slots := #[slot] })
    (hso : slot.domain.IsStackOnly)
    (hnoForEach : slot.forEach? = none) (hnoXBound : slot.xBound? = none)
    (hnoOnlyIf : slot.onlyIf? = none) (hnoAlt : slot.altDomainIf? = none)
    (hnoDiv : slot.division? = none)
    (hmin : 1 ≤ slot.minCount) (hmax : 0 < slot.maxCount)
    (hnoZero : effect.allowsZeroTargets = false)
    (honly : ∀ se ∈ g.stack, se.objectId = spell.id) :
    g.announceMode p mode = .error "That mode has no legal target (CR 700.2a)" := by
  have hoid : spell.id = prop.spellId := g.findObject?_get_id prop.spellId spell hfind
  have hfindSelf : g.findObject? spell.id = some spell := by rw [hoid]; exact hfind
  have hmc := modeIsChoosable_single_stackOnly_false_of_only_self g p effect slot
    (some spell.id) none spell.id true hreq heff htgts hso hnoForEach hnoXBound hnoOnlyIf
    hnoAlt hnoDiv hmin hmax hnoZero (Or.inr (Or.inr (by simp [hprop])))
    (SelfStackIdResolvesTo.of_stackSource g spell.id spell hfindSelf hzone) honly
  unfold announceMode
  simp only [hpend, playerId_bne_self_ns, Bool.false_eq_true, ↓reduceIte, hprop, hkind, hfind,
    hmodal, Bool.not_true, hmode, hpay, hmc, Bool.not_false]
  rfl

/-- CR 115.5 / 602.2b / 700.2a: `Game.announceMode` rejects choosing a mode of
a modal activated ability on the stack when the ability itself is the only
matching stack object (`"That mode requires a target (CR 700.2a)"`). -/
theorem announceMode_activatedAbility_self_only_error (g : Game) (p : PlayerId) (mode : Nat)
    (prop : ProposedSpell) (abObj : GameObject) (rawChosen : Effect) (slot : TargetSlot)
    (hpend : g.pending = .chooseMode p)
    (hprop : g.proposedSpell = some prop)
    (hkind : prop.kind = .activatedAbility)
    (hmode : prop.abilityModes[mode]? = some rawChosen)
    (hfind : g.findObject? prop.spellId = some abObj)
    (hpay : g.sourceStillPayable prop = true)
    (hreq : rawChosen.requiresTarget = true)
    (heff : rawChosen.effectiveTargetSpec = { slots := #[slot] })
    (htgts : rawChosen.targets = { slots := #[slot] })
    (hso : slot.domain.IsStackOnly)
    (hnoForEach : slot.forEach? = none) (hnoXBound : slot.xBound? = none)
    (hnoOnlyIf : slot.onlyIf? = none) (hnoAlt : slot.altDomainIf? = none)
    (hnoDiv : slot.division? = none)
    (hmin : 1 ≤ slot.minCount) (hmax : 0 < slot.maxCount)
    (hnoZero : rawChosen.allowsZeroTargets = false)
    (honly : ∀ se ∈ g.stack, se.objectId = prop.spellId) :
    g.announceMode p mode = .error "That mode requires a target (CR 700.2a)" := by
  have hexp : g.expandEachOpponentEffect p rawChosen (some prop.spellId) prop.sourceId = rawChosen := by
    unfold expandEachOpponentEffect
    simp [htgts, hnoForEach, hnoXBound]
  have hmc := modeIsChoosable_single_stackOnly_false_of_only_self g p rawChosen slot
    prop.sourceId (some prop.spellId) prop.spellId true hreq heff htgts hso hnoForEach hnoXBound
    hnoOnlyIf hnoAlt hnoDiv hmin hmax hnoZero (Or.inr (Or.inl rfl))
    (SelfStackIdResolvesTo.of_explicit g prop.sourceId prop.spellId) honly
  unfold announceMode
  simp only [hpend, playerId_bne_self_ns, Bool.false_eq_true, ↓reduceIte, hprop, hkind, hmode,
    hfind, hpay, Bool.not_true, hexp, hmc, Bool.not_false]
  rfl

/-- CR 115.5 / 603.3d: Even when a triggered ability's target is chosen
`"at random"` (`slot.atRandom = true`), if the trigger itself is the only
object on `g.stack` matching its stack-only domain, `promptTriggerTargetsLoop`
computes an empty `legal` array and removes the trigger from the stack rather
than letting it target itself. -/
theorem promptTriggerTargetsLoop_atRandom_self_only_ceases (g : Game) (fuel : Nat)
    (e : StackEntry) (o : GameObject) (eff : Effect) (slot : TargetSlot)
    (hneed : g.triggerNeedingTargets = some e)
    (hpend : g.pending = .none)
    (hfind : g.findObject? e.objectId = some o)
    (habEff : o.abilityEffect = some eff)
    (hspec : eff.effectiveTargetSpec = { slots := #[slot] })
    (htgtsEmpty : e.targets = #[])
    (hatRand : slot.atRandom = true)
    (hso : slot.domain.IsStackOnly)
    (hnoOnlyIf : slot.onlyIf? = none) (hnoAlt : slot.altDomainIf? = none)
    (honly : ∀ se ∈ g.stack, se.objectId = e.objectId) :
    promptTriggerTargetsLoop (fuel + 1) g =
      let g' := g.ceaseToExist e.objectId (cause := some (.gameRule .noLegalMode))
      promptTriggerTargetsLoop fuel
        (g'.logMsg s!"{g'.name o} has no legal target and is removed from the stack (CR 603.3d)") := by
  have hslotEmpty : g.legalTargetsForSlot e.controller slot o.sourceId (some e.objectId)
      ((#[] : Array Target).map fun t => #[t]) none = #[] := by
    unfold legalTargetsForSlot effectiveSlotDomain
    simp only [hnoOnlyIf, hnoAlt]
    exact legalTargetsForDomain_stackOnly_empty_of_only_self g e.controller o.sourceId
      (some e.objectId) e.objectId ((#[] : Array Target).map fun t => #[t]) none
      (SelfStackIdResolvesTo.of_explicit g o.sourceId e.objectId) honly slot.domain hso
  have hpendBne : (Pending.none != Pending.none) = false := rfl
  have hslot0 : (#[slot] : Array TargetSlot)[0]? = some slot := rfl
  have hfmEmpty : ∀ (f : Target → Option ObjectId), (Array.filterMap f #[] 0 0).isEmpty = true :=
    fun _ => rfl
  conv => lhs; unfold promptTriggerTargetsLoop
  simp only [hneed, hpend, hpendBne, Bool.false_eq_true, ↓reduceIte,
    hfind, Option.bind_some, habEff, Option.map_some, Option.orElse, Option.getD_some,
    hspec, htgtsEmpty, Array.size_empty, hslot0, hatRand, hslotEmpty, hfmEmpty]

end ProposedModalAndTriggers

/-! ## Section 4: Target Announcement & Public `Game.applyAction` Boundary -/

section TargetAnnouncementAndActions

private theorem list_forIn_except_error_of_mem_bad_ns {α σ : Type} (err : String)
    (xs : List α) (init : σ) (bad : α → Prop)
    (step : α → σ → Except String (ForInStep σ))
    (hbad : ∀ x ∈ xs, bad x → ∀ s, step x s = .error err)
    (hstepErr : ∀ x ∈ xs, ∀ s,
      (∃ s', step x s = .ok (.yield s')) ∨ step x s = .error err)
    (hex : ∃ x ∈ xs, bad x) :
    forIn (m := Except String) xs init step = .error err := by
  induction xs generalizing init with
  | nil =>
    rcases hex with ⟨_, h, _⟩
    cases h
  | cons hd tl ih =>
    simp only [List.forIn_cons]
    rcases hex with ⟨x, hx, hxb⟩
    rcases List.mem_cons.mp hx with rfl | htl
    · rw [hbad x List.mem_cons_self hxb init]
      rfl
    · rcases hstepErr hd List.mem_cons_self init with ⟨s', hs'⟩ | herr
      · rw [hs']
        exact ih s'
          (fun y hy => hbad y (List.mem_cons_of_mem _ hy))
          (fun y hy => hstepErr y (List.mem_cons_of_mem _ hy))
          ⟨x, htl, hxb⟩
      · rw [herr]
        rfl

private theorem announceTargetChoices_singleSlot_self_error_aux (g : Game) (p : PlayerId)
    (obj : GameObject) (e : StackEntry) (choices : Array (Target × Option Nat))
    (hpend : g.pending = .chooseTargets p)
    (hawait : g.objectAwaitingTargets = some obj)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hnoDiv : (g.targetSpecOf obj).divisionInfo? = none)
    (hne : choices.isEmpty = false)
    (hnoAmt : choices.any (fun c => c.2.isSome) = false)
    (hse : g.stackEntry? obj.id = some e)
    (hsingle : (g.targetSpecOf obj).isMultiSlot = false)
    (hcurEmpty : e.targets.isEmpty = true)
    (hge : (g.announcedTargetBounds obj).1 ≤ choices.size)
    (hle : choices.size ≤ (g.announcedTargetBounds obj).2)
    (hhasSelf : ∃ c ∈ choices, c.1 = Target.card obj.id ∨ c.1 = Target.permanent obj.id) :
    g.announceTargetChoices p choices = .error "Illegal target (CR 601.2c)" := by
  have ⟨hnotCard, hnotPerm⟩ := legalProposedTargets_contains_self_false g e.controller obj hzone hiso
  unfold announceTargetChoices
  simp only [hpend, playerId_bne_self_ns, Bool.false_eq_true, ↓reduceIte, hawait, hnoDiv,
    hne, hnoAmt, hse, hsingle, Bool.not_false, hcurEmpty, Bool.not_true,
    Nat.not_lt.mpr hge, Nat.not_lt.mpr hle]
  rw [← Array.forIn_toList]
  have hloop :
      forIn (m := Except String) choices.toList (#[] : Array Target)
        (fun x targets => do
          if !(g.legalProposedTargets e.controller obj).contains x.1 then
            throw "Illegal target (CR 601.2c)"
          if targets.contains x.1 then
            throw "Illegal target (CR 601.2c)"
          pure (ForInStep.yield (targets.push x.1))) =
        .error "Illegal target (CR 601.2c)" := by
    apply list_forIn_except_error_of_mem_bad_ns "Illegal target (CR 601.2c)" choices.toList #[]
      (fun c => c.1 = Target.card obj.id ∨ c.1 = Target.permanent obj.id)
    · intro x _ hx s
      rcases hx with hc | hp
      · simp [hc, hnotCard]; rfl
      · simp [hp, hnotPerm]; rfl
    · intro x _ s
      cases h1 : (g.legalProposedTargets e.controller obj).contains x.1
      · right; simp only [Bool.not_false, ↓reduceIte]; rfl
      · cases h2 : s.contains x.1
        · left; exact ⟨s.push x.1, by simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl⟩
        · right; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    · rcases hhasSelf with ⟨c, hc, hb⟩
      exact ⟨c, Array.mem_toList_iff.mpr hc, hb⟩
  have hbind : ∀ {α β : Type} (x : Except String α) (f : α → Except String β) (msg : String),
      x = .error msg → (x >>= f) = .error msg := by
    intro _ _ x f msg hx; rw [hx]; rfl
  exact hbind _ _ "Illegal target (CR 601.2c)" hloop

/-- CR 115.5 / 601.2c: Single-slot `Game.announceTargetChoices` rejects any
announcement containing `Target.card obj.id` or `Target.permanent obj.id` for
the stack spell or ability `obj` awaiting targets, returning
`.error "Illegal target (CR 601.2c)"`. -/
theorem announceTargetChoices_singleSlot_self_error (g : Game) (p : PlayerId)
    (obj : GameObject) (e : StackEntry) (choices : Array (Target × Option Nat))
    (hpend : g.pending = .chooseTargets p)
    (hawait : g.objectAwaitingTargets = some obj)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hnoDiv : (g.targetSpecOf obj).divisionInfo? = none)
    (hne : choices.isEmpty = false)
    (hnoAmt : choices.any (fun c => c.2.isSome) = false)
    (hse : g.stackEntry? obj.id = some e)
    (hsingle : (g.targetSpecOf obj).isMultiSlot = false)
    (hcurEmpty : e.targets.isEmpty = true)
    (hge : (g.announcedTargetBounds obj).1 ≤ choices.size)
    (hle : choices.size ≤ (g.announcedTargetBounds obj).2)
    (hhasSelf : ∃ c ∈ choices, c.1 = Target.card obj.id ∨ c.1 = Target.permanent obj.id) :
    g.announceTargetChoices p choices = .error "Illegal target (CR 601.2c)" :=
  announceTargetChoices_singleSlot_self_error_aux g p obj e choices hpend hawait hzone hiso
    hnoDiv hne hnoAmt hse hsingle hcurEmpty hge hle hhasSelf

/-- CR 115.5 / 601.2c–d: Divided-damage / divided-counters
`Game.announceTargetChoices` rejects `Target.card obj.id` or
`Target.permanent obj.id` with `.error "Illegal target (CR 601.2c)"`. -/
theorem announceTargetChoices_divided_single_self_error (g : Game) (p : PlayerId)
    (obj : GameObject) (e : StackEntry) (kind : DivisionKind) (total maxTargets : Nat)
    (t : Target) (amt? : Option Nat)
    (hpend : g.pending = .chooseTargets p)
    (hawait : g.objectAwaitingTargets = some obj)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hdiv : (g.targetSpecOf obj).divisionInfo? = some (kind, total, maxTargets))
    (hse : g.stackEntry? obj.id = some e)
    (hcurEmpty : e.targets.isEmpty = true)
    (hassigned : assignedDividedDamage e = 0)
    (htotal : total ≠ 0)
    (hmin : (g.announcedTargetBounds obj).1 ≤ 1)
    (hmax : 1 ≤ maxTargets)
    (hself : t = Target.card obj.id ∨ t = Target.permanent obj.id) :
    g.announceTargetChoices p #[(t, amt?)] = .error "Illegal target (CR 601.2c)" := by
  have ⟨hnotCard, hnotPerm⟩ := legalProposedTargets_contains_self_false g e.controller obj hzone hiso
  have hnotT : (g.legalProposedTargets e.controller obj).contains t = false := by
    rcases hself with rfl | rfl
    · exact hnotCard
    · exact hnotPerm
  have htotF : (total == 0) = false := beq_false_of_ne htotal
  have hchEmpty : (#[(t, amt?)] : Array (Target × Option Nat)).isEmpty = false := rfl
  have hchSz : (#[(t, amt?)] : Array (Target × Option Nat)).size = 1 := rfl
  unfold announceTargetChoices
  simp only [hpend, playerId_bne_self_ns, Bool.false_eq_true, ↓reduceIte, hawait, hdiv, hse,
    hcurEmpty, hassigned, bne_self_eq_false, Bool.not_true, Bool.or_self, hchEmpty,
    Bool.false_and, htotF, hchSz]
  cases amt? with
  | none =>
    have h0 : (#[(t, (none : Option Nat))] : Array (Target × Option Nat))[0] = (t, none) := rfl
    have hszT : (#[(t, total)] : Array (Target × Nat)).size = 1 := rfl
    simp only [↓reduceDIte, h0, hszT, Nat.not_lt.mpr hmin, Nat.not_lt.mpr hmax, ↓reduceIte,
      pure, Except.pure, bind, Except.bind]
    have hlist : (#[(t, total)] : Array (Target × Nat)).toList = [(t, total)] := rfl
    rw [← Array.forIn_toList, hlist]
    simp only [List.forIn_cons, hnotT, Bool.not_false, ↓reduceIte]
    rfl
  | some n =>
    have h0 : (#[(t, some n)] : Array (Target × Option Nat))[0] = (t, some n) := rfl
    have hszN : (#[(t, n)] : Array (Target × Nat)).size = 1 := rfl
    simp only [↓reduceDIte, h0, hszN, Nat.not_lt.mpr hmin, Nat.not_lt.mpr hmax, ↓reduceIte,
      pure, Except.pure, bind, Except.bind]
    have hlist : (#[(t, n)] : Array (Target × Nat)).toList = [(t, n)] := rfl
    rw [← Array.forIn_toList, hlist]
    simp only [List.forIn_cons, hnotT, Bool.not_false, ↓reduceIte]
    rfl

/-- CR 115.5 / 601.2c: Multi-slot `Game.announceTargetChoices` rejects
announcing `Target.card obj.id` or `Target.permanent obj.id` for the current
slot with `.error "Illegal target (CR 601.2c)"`. -/
theorem announceTargetChoices_multiSlot_single_self_error (g : Game) (p : PlayerId)
    (obj : GameObject) (e : StackEntry) (t : Target)
    (hpend : g.pending = .chooseTargets p)
    (hawait : g.objectAwaitingTargets = some obj)
    (hfind : g.findObject? obj.id = some obj)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hnoDiv : (g.targetSpecOf obj).divisionInfo? = none)
    (hse : g.stackEntry? obj.id = some e)
    (hmulti : (g.targetSpecOf obj).isMultiSlot = true)
    (hgrpStart : g.currentTargetSlot obj = ((g.targetSpecOf obj).instanceGroupBounds (g.currentTargetSlot obj)).1)
    (hgrpSize : 1 ≤ ((g.targetSpecOf obj).instanceGroupBounds (g.currentTargetSlot obj)).2 -
      ((g.targetSpecOf obj).instanceGroupBounds (g.currentTargetSlot obj)).1)
    (htrail : ((List.range ((g.targetSpecOf obj).instanceGroupBounds (g.currentTargetSlot obj)).2).drop
      (g.currentTargetSlot obj + 1)).all (g.targetSpecOf obj).isOptionalPos = true)
    (hself : t = Target.card obj.id ∨ t = Target.permanent obj.id) :
    g.announceTargetChoices p #[(t, none)] = .error "Illegal target (CR 601.2c)" := by
  have ⟨hnotCard, hnotPerm⟩ := legalProposedTargets_contains_self_false g e.controller obj hzone hiso
  have hnotT : (g.legalProposedTargets e.controller obj).contains t = false := by
    rcases hself with rfl | rfl
    · exact hnotCard
    · exact hnotPerm
  have hneStart : (g.currentTargetSlot obj != ((g.targetSpecOf obj).instanceGroupBounds (g.currentTargetSlot obj)).1) = false := by
    rw [← hgrpStart]; simp
  have hchEmpty : (#[(t, (none : Option Nat))] : Array (Target × Option Nat)).isEmpty = false := rfl
  have hchAny : (#[(t, (none : Option Nat))] : Array (Target × Option Nat)).any (fun c => c.2.isSome) 0 1 = false := by simp
  have hchSz : (#[(t, (none : Option Nat))] : Array (Target × Option Nat)).size = 1 := rfl
  unfold announceTargetChoices
  simp only [hpend, playerId_bne_self_ns, Bool.false_eq_true, ↓reduceIte, hawait, hnoDiv,
    hchEmpty, hchSz, hchAny, hse, hmulti, Bool.not_true, hneStart, Bool.false_or,
    Nat.not_lt.mpr hgrpSize, htrail]
  have hlist : (#[(t, (none : Option Nat))] : Array (Target × Option Nat)).toList = [(t, none)] := rfl
  rw [← Array.forIn_toList, hlist]
  simp only [List.forIn_cons, hfind, hnotT, Bool.not_false, ↓reduceIte]
  rfl

/-- CR 115.5 / 601.2c: `Game.announceTarget` rejects self-targeting on a
single-slot stack spell or ability. -/
theorem announceTarget_singleSlot_self_error (g : Game) (p : PlayerId)
    (obj : GameObject) (e : StackEntry) (t : Target)
    (hpend : g.pending = .chooseTargets p)
    (hawait : g.objectAwaitingTargets = some obj)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hnoDiv : (g.targetSpecOf obj).divisionInfo? = none)
    (hse : g.stackEntry? obj.id = some e)
    (hsingle : (g.targetSpecOf obj).isMultiSlot = false)
    (hcurEmpty : e.targets.isEmpty = true)
    (hge : (g.announcedTargetBounds obj).1 ≤ 1)
    (hle : 1 ≤ (g.announcedTargetBounds obj).2)
    (hself : t = Target.card obj.id ∨ t = Target.permanent obj.id) :
    g.announceTarget p t = .error "Illegal target (CR 601.2c)" :=
  announceTargetChoices_singleSlot_self_error g p obj e #[(t, none)] hpend hawait hzone hiso
    hnoDiv rfl (by simp) hse hsingle hcurEmpty hge hle ⟨(t, none), by simp, hself⟩

/-- CR 115.5 / 601.2c: `Game.announceTargets` rejects any target list containing
self on a single-slot stack spell or ability. -/
theorem announceTargets_singleSlot_self_error (g : Game) (p : PlayerId)
    (obj : GameObject) (e : StackEntry) (ts : Array Target)
    (hpend : g.pending = .chooseTargets p)
    (hawait : g.objectAwaitingTargets = some obj)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hnoDiv : (g.targetSpecOf obj).divisionInfo? = none)
    (hne : ts.isEmpty = false)
    (hse : g.stackEntry? obj.id = some e)
    (hsingle : (g.targetSpecOf obj).isMultiSlot = false)
    (hcurEmpty : e.targets.isEmpty = true)
    (hge : (g.announcedTargetBounds obj).1 ≤ ts.size)
    (hle : ts.size ≤ (g.announcedTargetBounds obj).2)
    (hhasSelf : ∃ t ∈ ts, t = Target.card obj.id ∨ t = Target.permanent obj.id) :
    g.announceTargets p ts = .error "Illegal target (CR 601.2c)" := by
  unfold announceTargets
  apply announceTargetChoices_singleSlot_self_error g p obj e (ts.map fun t => (t, none))
    hpend hawait hzone hiso hnoDiv
  · simp at hne ⊢; exact hne
  · simp
  · exact hse
  · exact hsingle
  · exact hcurEmpty
  · simpa using hge
  · simpa using hle
  · rcases hhasSelf with ⟨t, ht, hs⟩
    exact ⟨(t, none), Array.mem_map.mpr ⟨t, ht, rfl⟩, hs⟩

/-- CR 115.5 / 601.2d: `Game.announceDividedDamage` rejects assigning divided
damage or counters to the stack spell or ability itself. -/
theorem announceDividedDamage_single_self_error (g : Game) (p : PlayerId)
    (obj : GameObject) (e : StackEntry) (kind : DivisionKind) (total maxTargets : Nat)
    (t : Target) (n : Nat)
    (hpend : g.pending = .chooseTargets p)
    (hawait : g.objectAwaitingTargets = some obj)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hdiv : (g.targetSpecOf obj).divisionInfo? = some (kind, total, maxTargets))
    (hse : g.stackEntry? obj.id = some e)
    (hcurEmpty : e.targets.isEmpty = true)
    (hassigned : assignedDividedDamage e = 0)
    (htotal : total ≠ 0)
    (hmin : (g.announcedTargetBounds obj).1 ≤ 1)
    (hmax : 1 ≤ maxTargets)
    (hself : t = Target.card obj.id ∨ t = Target.permanent obj.id) :
    g.announceDividedDamage p #[(t, n)] = .error "Illegal target (CR 601.2c)" := by
  unfold announceDividedDamage
  have hmap : (#[(t, n)] : Array (Target × Nat)).map (fun (t, n) => (t, some n)) = #[(t, some n)] := by simp
  rw [hmap]
  exact announceTargetChoices_divided_single_self_error g p obj e kind total maxTargets t (some n)
    hpend hawait hzone hiso hdiv hse hcurEmpty hassigned htotal hmin hmax hself

/-- CR 115.5: Through `Game.applyActionFor`, `.target t` delegates directly to
`Game.announceTarget` and rejects self-targeting. -/
theorem applyActionFor_target_self_error (g : Game) (p : PlayerId)
    (obj : GameObject) (e : StackEntry) (t : Target)
    (hpend : g.pending = .chooseTargets p)
    (hawait : g.objectAwaitingTargets = some obj)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hnoDiv : (g.targetSpecOf obj).divisionInfo? = none)
    (hse : g.stackEntry? obj.id = some e)
    (hsingle : (g.targetSpecOf obj).isMultiSlot = false)
    (hcurEmpty : e.targets.isEmpty = true)
    (hge : (g.announcedTargetBounds obj).1 ≤ 1)
    (hle : 1 ≤ (g.announcedTargetBounds obj).2)
    (hself : t = Target.card obj.id ∨ t = Target.permanent obj.id) :
    g.applyActionFor p (.target t) = .error "Illegal target (CR 601.2c)" :=
  announceTarget_singleSlot_self_error g p obj e t hpend hawait hzone hiso hnoDiv hse hsingle
    hcurEmpty hge hle hself

/-- CR 115.5: Through `Game.applyActionFor`, `.targets ts` during
`Pending.chooseTargets` delegates to `Game.announceTargets` and rejects
self-targeting. -/
theorem applyActionFor_targets_self_error (g : Game) (p : PlayerId)
    (obj : GameObject) (e : StackEntry) (ts : Array Target)
    (hpend : g.pending = .chooseTargets p)
    (hawait : g.objectAwaitingTargets = some obj)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hnoDiv : (g.targetSpecOf obj).divisionInfo? = none)
    (hne : ts.isEmpty = false)
    (hse : g.stackEntry? obj.id = some e)
    (hsingle : (g.targetSpecOf obj).isMultiSlot = false)
    (hcurEmpty : e.targets.isEmpty = true)
    (hge : (g.announcedTargetBounds obj).1 ≤ ts.size)
    (hle : ts.size ≤ (g.announcedTargetBounds obj).2)
    (hhasSelf : ∃ t ∈ ts, t = Target.card obj.id ∨ t = Target.permanent obj.id) :
    g.applyActionFor p (.targets ts) = .error "Illegal target (CR 601.2c)" := by
  unfold applyActionFor
  simp only [hpend]
  exact announceTargets_singleSlot_self_error g p obj e ts hpend hawait hzone hiso hnoDiv hne
    hse hsingle hcurEmpty hge hle hhasSelf

/-- CR 115.5: End-to-end public action boundary (`Game.applyAction` and
`Game.apply`): announcing `Action.target t` with `t` targeting the stack spell
or ability itself is rejected with `.error "Illegal target (CR 601.2c)"`. -/
theorem applyAction_target_self_error (g : Game) (p : PlayerId)
    (obj : GameObject) (e : StackEntry) (t : Target)
    (hover : g.over = false)
    (hliv : g.stillInGame p = true)
    (hdec : g.decidesFor p p = true)
    (hpend : g.pending = .chooseTargets p)
    (hawait : g.objectAwaitingTargets = some obj)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hnoDiv : (g.targetSpecOf obj).divisionInfo? = none)
    (hse : g.stackEntry? obj.id = some e)
    (hsingle : (g.targetSpecOf obj).isMultiSlot = false)
    (hcurEmpty : e.targets.isEmpty = true)
    (hge : (g.announcedTargetBounds obj).1 ≤ 1)
    (hle : 1 ≤ (g.announcedTargetBounds obj).2)
    (hself : t = Target.card obj.id ∨ t = Target.permanent obj.id) :
    g.applyAction p (.target t) = .error "Illegal target (CR 601.2c)" ∧
    g.apply p (.target t) = .error "Illegal target (CR 601.2c)" := by
  have hraw : g.rawActor = some p := by
    unfold rawActor
    simp [hover, hpend, hliv]
  have hact : g.applyAction p (.target t) = .error "Illegal target (CR 601.2c)" := by
    unfold applyAction
    simp only [hover, Bool.false_eq_true, ↓reduceIte, hraw, hdec, pure, Except.pure, bind, Except.bind]
    exact applyActionFor_target_self_error g p obj e t hpend hawait hzone hiso hnoDiv hse hsingle
      hcurEmpty hge hle hself
  refine ⟨hact, ?_⟩
  unfold apply
  rw [hact]
  rfl

end TargetAnnouncementAndActions

/-! ## Section 5: Retargeting, Mandatory Change & Stack Copies -/

section RetargetingAndCopies

private theorem list_all_finRange_false_of_witness_ns {n : Nat} (f : Fin n → Bool)
    (i : Fin n) (hfi : f i = false) :
    (List.finRange n).all f = false := by
  apply Bool.eq_false_iff.mpr
  intro hall
  have := List.all_eq_true.mp hall i (List.mem_finRange i)
  rw [hfi] at this
  exact Bool.noConfusion this

/-- CR 115.5 / 115.7d–e / 707.10c: `Game.validTargetArrayForEntry` returns
`false` whenever `candidate` places `Target.card obj.id` or
`Target.permanent obj.id` at a slot `idx` (assuming either
`allowUnchangedIllegal = false` or `candidate[idx] ≠ e.targets[idx]`, i.e., a
new target targeting self is never legal). -/
theorem validTargetArrayForEntry_self_false (g : Game) (e : StackEntry) (obj : GameObject)
    (spec : TargetSpec) (candidate : Array Target) (allowUnchangedIllegal : Bool := false)
    (idx : Nat) (hidx : idx < candidate.size)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hself : candidate[idx] = Target.card obj.id ∨ candidate[idx] = Target.permanent obj.id)
    (hnotKept : allowUnchangedIllegal = false ∨
      ∀ (he : idx < e.targets.size), candidate[idx] ≠ e.targets[idx]) :
    g.validTargetArrayForEntry e obj spec candidate allowUnchangedIllegal = false := by
  unfold validTargetArrayForEntry
  dsimp only
  by_cases hsz : candidate.size = e.targets.size
  · simp only [hsz, ↓reduceDIte]
    let posIndices : Array Nat :=
      if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
      else ((List.range (e.targets.size + e.skippedOptionalSlots.size)).filter
        (fun s => !e.skippedOptionalSlots.contains s)).toArray
    by_cases hpos : posIndices.size = e.targets.size
    · change (if h : posIndices.size = e.targets.size then _ else false) = false
      simp only [hpos, ↓reduceDIte]
      have hselfId : (if obj.zone == .stack then some obj.id else none) = some obj.id := by
        rw [hzone, zone_beq_stack_self_ns]; rfl
      apply Bool.and_eq_false_iff.mpr
      left
      apply Bool.and_eq_false_iff.mpr
      left
      apply list_all_finRange_false_of_witness_ns _ ⟨idx, hidx⟩
      dsimp only
      have hkeepFalse : ∀ (b : Bool),
          (allowUnchangedIllegal && (candidate[idx]'hidx == e.targets[idx]'(by omega)) && b) = false := by
        intro b
        rcases hnotKept with hfalse | hne
        · simp [hfalse]
        · have hbeq : (candidate[idx]'hidx == e.targets[idx]'(by omega)) = false :=
            Bool.eq_false_iff.mpr fun h => hne (by omega) ((target_beq_iff_ns _ _).mp h)
          simp [hbeq]
      have hlegalFalse : ∀ (sl : TargetSlot) (src : Option ObjectId) (prior : Array (Array Target)),
          (g.legalTargetsForSlot ((g.controllerOf obj).getD e.controller) sl src
            (if obj.zone == .stack then some obj.id else none) prior).contains (candidate[idx]'hidx) = false := by
        intro sl src prior
        rw [hselfId]
        have ⟨hc, hp⟩ := legalTargetsForSlot_contains_self_false g
          ((g.controllerOf obj).getD e.controller) sl src (some obj.id) prior none
          obj.id (SelfStackIdResolvesTo.of_explicit g src obj.id) hiso
        rcases hself with hcEq | hpEq
        · rw [hcEq]; exact hc
        · rw [hpEq]; exact hp
      rw [hkeepFalse, hlegalFalse]
      rfl
    · change (if h : posIndices.size = e.targets.size then _ else false) = false
      simp only [hpos, ↓reduceDIte]
  · simp only [hsz, ↓reduceDIte]

/-- CR 115.5 / 115.7a: When a stack spell or ability `obj` targets a stack-only
slot whose only objects on `g.stack` are `obj` itself and its current target
`curId`, `hasAlternateLegalTargetForSlot` returns `false` — `obj` itself is
never counted as an alternate legal target (e.g., *Redirect* / *Deflecting Swat*
cannot force *Counterspell* to target itself when only *Counterspell* and its
target are on the stack). -/
theorem hasAlternateLegalTargetForSlot_ignores_self (g : Game) (c curId : ObjectId)
    (slotIdx : Nat) (staged : Array Target) (obj : GameObject) (e : StackEntry)
    (slot : TargetSlot)
    (hfind : g.findObject? c = some obj) (hse : g.stackEntry? c = some e)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hlt : slotIdx < e.targets.size)
    (hcur : e.targets[slotIdx] = Target.card curId)
    (hslotEq : (g.targetSpecOf obj).slotAtPos
      ((if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
        else ((List.range (e.targets.size + e.skippedOptionalSlots.size)).filter
          (fun s => !e.skippedOptionalSlots.contains s)).toArray)[slotIdx]?.getD slotIdx) = slot)
    (hnoAlt : slot.altDomainIf? = none)
    (hso : slot.domain.IsStackOnly)
    (honlyTwo : ∀ se ∈ g.stack, se.objectId = obj.id ∨ se.objectId = curId) :
    hasAlternateLegalTargetForSlot g c slotIdx staged = false := by
  have hselfId : (if obj.zone == .stack then some obj.id else none) = some obj.id := by
    rw [hzone, zone_beq_stack_self_ns]; rfl
  let selfSource := obj.sourceId.orElse (fun _ => some obj.id)
  let baseStaged := if staged.isEmpty then e.targets else staged
  let posIndices : Array Nat :=
    if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
    else ((List.range (e.targets.size + e.skippedOptionalSlots.size)).filter
      (fun s => !e.skippedOptionalSlots.contains s)).toArray
  let stagedSlots := targetSlotsForPosIndices (g.targetSpecOf obj) posIndices baseStaged
  let effCtrl := (g.controllerOf obj).getD e.controller
  unfold hasAlternateLegalTargetForSlot
  simp only [hfind, hse, hlt, ↓reduceDIte, hslotEq, hcur, hselfId]
  apply Bool.eq_false_iff.mpr
  intro hany
  rcases Array.any_iff_exists.mp hany with ⟨i, hi, hcond⟩
  simp only [Bool.and_eq_true] at hcond
  have hmem := Array.getElem_mem hi
  let t := (g.legalTargetsForSlot effCtrl slot selfSource (some obj.id) stagedSlots)[i]'hi
  have hnotSelf := legalTargetsForSlot_notSelf_ns g effCtrl slot selfSource (some obj.id) stagedSlots none obj.id
    (SelfStackIdResolvesTo.of_explicit g selfSource obj.id) hiso t hmem
  have hslotSub : ∀ x ∈ g.legalTargetsForSlot effCtrl slot selfSource (some obj.id) stagedSlots,
      x ∈ g.legalTargetsForDomain effCtrl slot.domain selfSource (some obj.id) stagedSlots none := by
    intro x hx
    unfold legalTargetsForSlot effectiveSlotDomain at hx
    simp only [hnoAlt] at hx
    cases honly : slot.onlyIf? with
    | none => simp only [honly, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx; exact hx
    | some _ =>
      simp only [honly] at hx
      split at hx
      · simp at hx
      · exact hx
  have hmemDom : t ∈ g.legalTargetsForDomain effCtrl slot.domain selfSource (some obj.id) stagedSlots none :=
    hslotSub t hmem
  have hcardFromStack : ∀ (n : Nat) (d : TargetDomain), sizeOf d ≤ n → d.IsStackOnly →
      ∀ x ∈ g.legalTargetsForDomain effCtrl d selfSource (some obj.id) stagedSlots none,
      ∃ se ∈ g.stack, x = Target.card se.objectId := by
    intro n
    induction n with
    | zero =>
      intro d hle
      have : 0 < sizeOf d := by cases d <;> simp <;> omega
      omega
    | succ m ih =>
      intro d hle hdso
      cases d with
      | anyOf ds =>
        unfold TargetDomain.IsStackOnly at hdso
        unfold legalTargetsForDomain; dsimp only
        rw [← Array.foldl_toList]
        have hfold : ∀ (ls : List { d : TargetDomain // d ∈ ds }) (acc : Array Target),
            (∀ x ∈ acc, ∃ se ∈ g.stack, x = Target.card se.objectId) →
            ∀ x ∈ ls.foldl (fun acc ⟨sub, _⟩ =>
              (g.legalTargetsForDomain effCtrl sub selfSource (some obj.id) stagedSlots none).foldl pushUniqueTarget acc) acc,
              ∃ se ∈ g.stack, x = Target.card se.objectId := by
          intro ls
          induction ls with
          | nil => intro acc hacc; exact hacc
          | cons hd rest ihr =>
            intro acc hacc
            rcases hd with ⟨sub, hsub⟩
            simp only [List.foldl_cons]
            apply ihr
            rw [← Array.foldl_toList]
            apply foldl_pushUniqueTarget_preserves_ns _ acc hacc
            have hsz : sizeOf sub < sizeOf (TargetDomain.anyOf ds) := by
              have h1 : sizeOf sub < sizeOf ds := Array.sizeOf_lt_of_mem hsub
              simp only [TargetDomain.anyOf.sizeOf_spec]; omega
            intro x hx
            have hsubSo : sub.IsStackOnly := hdso sub hsub
            exact ih sub (by omega) hsubSo x (Array.mem_toList_iff.mp hx)
        exact hfold ds.attach.toList #[] (fun _ h => by simp at h)
      | stackAbility ctrl srcPred kind singleOnly targets? =>
        rcases legalTargetsForDomain_nonAnyOf_eq_ns g effCtrl
          (.stackAbility ctrl srcPred kind singleOnly targets?) selfSource (some obj.id) stagedSlots none obj.id
          (fun _ h => by cases h) (SelfStackIdResolvesTo.of_explicit g selfSource obj.id) with ⟨env, heq⟩
        rw [heq]; unfold legalTargetsForDomainLeaf; dsimp only
        intro x hx
        rcases Array.mem_filterMap.mp hx with ⟨se, hseMem, hres⟩
        cases hf : g.findObject? se.objectId with
        | none => rw [hf] at hres; cases hres
        | some o' =>
          have ho'id : o'.id = se.objectId := g.findObject?_get_id se.objectId o' hf
          rw [hf] at hres; dsimp only at hres
          have ⟨_, hbody⟩ := option_ite_eq_some_ns hres
          cases hpred : (srcPred == ObjectPred.anyObject) with
          | true =>
            rw [hpred] at hbody; simp only [↓reduceIte, Option.some.injEq] at hbody
            subst hbody; exact ⟨se, hseMem, by rw [ho'id]⟩
          | false =>
            rw [hpred] at hbody; simp only [Bool.false_eq_true, ↓reduceIte] at hbody
            cases hs : o'.sourceId.bind g.damageSourceById? with
            | none => rw [hs] at hbody; cases hbody
            | some _ =>
              rw [hs] at hbody
              have ⟨_, hxEq⟩ := option_ite_some_eq_some_ns hbody
              subst hxEq; exact ⟨se, hseMem, by rw [ho'id]⟩
      | object zs pred =>
        unfold TargetDomain.IsStackOnly at hdso
        rcases legalTargetsForDomain_nonAnyOf_eq_ns g effCtrl (.object zs pred) selfSource (some obj.id) stagedSlots none
          obj.id (fun _ h => by cases h) (SelfStackIdResolvesTo.of_explicit g selfSource obj.id) with ⟨env, heq⟩
        rw [heq]; unfold legalTargetsForDomainLeaf; dsimp only
        intro x hx
        refine array_foldl_pushUniqueTarget_preserves_ns
          (P := fun y => ∃ se ∈ g.stack, y = Target.card se.objectId) zs.zones _ ?_ x hx
        intro zk hzk y hy
        have hzkEq : zk = .stack := hdso zk hzk
        subst hzkEq
        dsimp only at hy
        rcases Array.mem_filterMap.mp hy with ⟨se, hseMem, hres⟩
        cases hf : g.findObject? se.objectId with
        | none => rw [hf] at hres; cases hres
        | some o' =>
          have ho'id : o'.id = se.objectId := g.findObject?_get_id se.objectId o' hf
          rw [hf] at hres; dsimp only at hres
          have ⟨_, hyEq⟩ := option_ite_some_eq_some_ns hres
          subst hyEq; exact ⟨se, hseMem, by rw [ho'id]⟩
      | player _ | anyTarget _ | gameZone | emblemOrTracker =>
        unfold TargetDomain.IsStackOnly at hdso
        exact False.elim hdso
  rcases hcardFromStack (sizeOf slot.domain) slot.domain (Nat.le_refl _) hso t hmemDom with
    ⟨se, hseMem, htEq⟩
  rcases honlyTwo se hseMem with hselfSe | hcurSe
  · rw [hselfSe] at htEq
    exact hnotSelf.1 htEq
  · rw [hcurSe] at htEq
    have hbeq : (t == Target.card curId) = true := (target_beq_iff_ns _ _).mpr htEq
    have hneT : (t != Target.card curId) = true := hcond.2.2.1
    simp only [bne, hbeq, Bool.not_true] at hneT
    exact Bool.noConfusion hneT

private theorem retargetAnswerToTarget?_single_nonbf_ns (g : Game) (c : ObjectId) (obj : GameObject)
    (hfind : g.findObject? c = some obj) (hzone : obj.zone = .stack) :
    retargetAnswerToTarget? g (.objects #[c]) = some (Target.card obj.id) := by
  have hoid : obj.id = c := g.findObject?_get_id c obj hfind
  have hnotBf : obj.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield
    rw [hzone]
    rfl
  change (match g.findObject? c with
    | some o => some (if o.isOnBattlefield then Target.permanent c else Target.card c)
    | none => some (Target.permanent c)) = some (Target.card obj.id)
  rw [hfind]
  simp only [hnotBf, Bool.false_eq_true, ↓reduceIte, hoid]

/-- CR 115.5 / 115.7 / 707.10c: Under `strictErrors = true`, trying to retarget
a stack spell or ability `c` onto itself via `.objects #[c]` is rejected by
`retargetStackObjectAtSlot` with `.error "Illegal target (CR 601.2c)"`. -/
theorem retargetStackObjectAtSlot_self_strict_error (g : Game) (p : PlayerId)
    (targets : Array ObjectId) (c : ObjectId) (slotIdx : Nat) (staged : Array Target)
    (mustChange : Bool) (obj : GameObject) (e : StackEntry)
    (ht0 : targets[0]? = some c)
    (hfind : g.findObject? c = some obj) (hse : g.stackEntry? c = some e)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hlt : slotIdx < e.targets.size) :
    retargetStackObjectAtSlot g p targets slotIdx staged true (.objects #[c]) mustChange =
      .error "Illegal target (CR 601.2c)" := by
  have hans := retargetAnswerToTarget?_single_nonbf_ns g c obj hfind hzone
  have hselfId : (if obj.zone == .stack then some obj.id else none) = some obj.id := by
    rw [hzone, zone_beq_stack_self_ns]; rfl
  have hnotCard : ∀ (sl : TargetSlot) (src : Option ObjectId) (prior : Array (Array Target)),
      (g.legalTargetsForSlot ((g.controllerOf obj).getD e.controller) sl src (some obj.id) prior).contains (Target.card obj.id) = false :=
    fun sl src prior => (legalTargetsForSlot_contains_self_false g
      ((g.controllerOf obj).getD e.controller) sl src (some obj.id) prior none obj.id
      (SelfStackIdResolvesTo.of_explicit g src obj.id) hiso).1
  have hsz1 : (#[c] : Array ObjectId).size = 1 := rfl
  unfold retargetStackObjectAtSlot
  simp only [ht0, hsz1, show ¬(1 > 1) by omega, decide_false, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, hans, hfind, hse, show ¬(slotIdx ≥ e.targets.size) by omega, hselfId, hnotCard,
    Bool.not_false]
  rfl

/-- CR 115.5 / 707.10c: Bulk multi-target copy retargeting (`.objects ids` with
`ids.size > 1`, `strictErrors = true`, `mustChange = false`, `slotIdx = 0`)
rejects any target array placing `c` at a slot whose original target was not
`c`, returning `.error "Illegal target (CR 601.2c)"`. -/
theorem retargetStackObjectAtSlot_bulk_self_strict_error (g : Game) (p : PlayerId)
    (targets : Array ObjectId) (c : ObjectId) (staged : Array Target)
    (ids : Array ObjectId) (obj : GameObject) (e : StackEntry) (idx : Nat)
    (ht0 : targets[0]? = some c)
    (hgt : ids.size > 1)
    (hfind : g.findObject? c = some obj) (hse : g.stackEntry? c = some e)
    (hsz : ids.size = e.targets.size)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hidx : idx < ids.size)
    (hselfId : ids[idx] = c)
    (hnotOrig : e.targets[idx]'(by omega) ≠ Target.card obj.id) :
    retargetStackObjectAtSlot g p targets 0 staged true (.objects ids) false =
      .error "Illegal target (CR 601.2c)" := by
  have hoid : obj.id = c := g.findObject?_get_id c obj hfind
  have hnotBf : obj.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield; rw [hzone]; rfl
  let cand : Array Target := ids.map fun id =>
    match g.findObject? id with
    | some o => if o.isOnBattlefield then Target.permanent id else Target.card id
    | none => Target.permanent id
  have hcandSz : idx < cand.size := by simpa [cand] using hidx
  have hcandAt : cand[idx]'hcandSz = Target.card obj.id := by
    simp only [cand, Array.getElem_map, hselfId, hfind, hnotBf, Bool.false_eq_true, ↓reduceIte, hoid]
  have hvalFalse : g.validTargetArrayForEntry e obj (g.targetSpecOf obj) cand true = false :=
    validTargetArrayForEntry_self_false g e obj (g.targetSpecOf obj) cand true idx hcandSz
      hzone hiso (Or.inl hcandAt) (Or.inr fun _ => by rw [hcandAt]; exact hnotOrig.symm)
  have hgtE : e.targets.size > 1 := by omega
  unfold retargetStackObjectAtSlot
  simp only [ht0, hsz, hgtE, decide_true, Bool.not_false, Bool.and_self, beq_self_eq_true, ↓reduceIte,
    hfind, hse, bne_self_eq_false, Bool.false_eq_true]
  change (if !g.validTargetArrayForEntry e obj (g.targetSpecOf obj) cand true then
      throw "Illegal target (CR 601.2c)"
    else _) = Except.error "Illegal target (CR 601.2c)"
  rw [hvalFalse]
  rfl

/-- CR 115.5 / 115.7d: Under `strictErrors = false` (optional retargeting),
attempting to retarget a stack spell or ability `c` onto itself via
`.objects #[c]` does not change its staged target array (it logs that the
target stays unchanged and advances with the previous `baseStaged`). -/
theorem retargetStackObjectAtSlot_self_lenient_unchanged (g : Game) (p : PlayerId)
    (targets : Array ObjectId) (c : ObjectId) (slotIdx : Nat) (staged : Array Target)
    (mustChange : Bool) (obj : GameObject) (e : StackEntry)
    (ht0 : targets[0]? = some c)
    (hfind : g.findObject? c = some obj) (hse : g.stackEntry? c = some e)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hlt : slotIdx < e.targets.size) :
    retargetStackObjectAtSlot g p targets slotIdx staged false (.objects #[c]) mustChange =
      .ok (advanceRetarget (g.logMsg "That target stays unchanged") p targets slotIdx
        e.targets.size (if staged.isEmpty then e.targets else staged) false mustChange) := by
  have hans := retargetAnswerToTarget?_single_nonbf_ns g c obj hfind hzone
  have hselfId : (if obj.zone == .stack then some obj.id else none) = some obj.id := by
    rw [hzone, zone_beq_stack_self_ns]; rfl
  have hnotCard : ∀ (sl : TargetSlot) (src : Option ObjectId) (prior : Array (Array Target)),
      (g.legalTargetsForSlot ((g.controllerOf obj).getD e.controller) sl src (some obj.id) prior).contains (Target.card obj.id) = false :=
    fun sl src prior => (legalTargetsForSlot_contains_self_false g
      ((g.controllerOf obj).getD e.controller) sl src (some obj.id) prior none obj.id
      (SelfStackIdResolvesTo.of_explicit g src obj.id) hiso).1
  unfold retargetStackObjectAtSlot
  simp only [ht0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hse, Option.map_some,
    Option.getD_some, hans, hfind, show ¬(slotIdx ≥ e.targets.size) by omega, hselfId,
    hnotCard, Bool.not_false]
  rfl

/-- CR 115.5: `Game.commitStagedSpellTargets` refuses to commit any staged
target array that introduces `spellId` as a new target, leaving `g.stack`
unchanged. -/
theorem commitStagedSpellTargets_self_unchanged (g : Game) (spellId : ObjectId)
    (staged : Array Target) (e : StackEntry) (spell : GameObject) (idx : Nat)
    (hse : g.stack.find? (fun se => se.objectId == spellId) = some e)
    (hfind : g.findObject? spellId = some spell)
    (hzone : spell.zone = .stack)
    (hiso : g.StackSelfZoneIsolated spell.id)
    (hidx : idx < staged.size)
    (hself : staged[idx] = Target.card spell.id ∨ staged[idx] = Target.permanent spell.id)
    (hnotOrig : ∀ (he : idx < e.targets.size), staged[idx] ≠ e.targets[idx]) :
    (g.commitStagedSpellTargets spellId staged).stack = g.stack := by
  have hvalFalse : g.validTargetArrayForEntry e spell (g.targetSpecOf spell) staged true = false :=
    validTargetArrayForEntry_self_false g e spell (g.targetSpecOf spell) staged true idx hidx
      hzone hiso hself (Or.inr hnotOrig)
  unfold commitStagedSpellTargets
  split
  · rfl
  · simp only [hse, hfind]
    split
    · rfl
    · simp only [hvalFalse, Bool.false_eq_true, ↓reduceIte]
      unfold logMsg
      rfl

private theorem withFreshTaskScopeM_error_ns {ε : Type} (g : Game) (err : ε)
    (f : Game → Except ε Game)
    (h : f { g with taskInsertBase := some g.tasks.size } = .error err) :
    g.withFreshTaskScopeM f = .error err := by
  unfold withFreshTaskScopeM withFreshTaskScopeReturnM
  simp [h, bind, Except.bind]

private theorem pushEvent_objFields_ns (g : Game) (e : GameEvent) :
    (g.pushEvent e).stateIndex.objCount = g.stateIndex.objCount ∧
    (g.pushEvent e).stateIndex.objSlots = g.stateIndex.objSlots ∧
    (g.pushEvent e).stateIndex.objOverflow = g.stateIndex.objOverflow := by
  unfold pushEvent
  dsimp only
  split
  · exact StateIndex.recordEvent_objFields g.stateIndex e g.events.size
  · exact StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push e)

/-- CR 115.5 / 115.7 / 707.10c: Through `Game.applyActionFor` and
`Game.applyAction`, answering a strict `.retargetStackObjects` prompt by
selecting the stack spell or ability itself (`.choosePermanents #[c]`) is
rejected with `.error "Illegal target (CR 601.2c)"`. -/
theorem applyAction_retarget_self_strict_error (g : Game) (p : PlayerId)
    (targets : Array ObjectId) (c : ObjectId) (slotIdx : Nat) (staged : Array Target)
    (mustChange : Bool) (obj : GameObject) (e : StackEntry)
    (hover : g.over = false)
    (hliv : g.stillInGame p = true)
    (hdec : g.decidesFor p p = true)
    (hpend : g.pending = .resolutionChoice p (.retargetStackObjects targets slotIdx staged true mustChange))
    (ht0 : targets[0]? = some c)
    (hfind : g.findObject? c = some obj) (hse : g.stackEntry? c = some e)
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hlt : slotIdx < e.targets.size) :
    g.applyActionFor p (.choosePermanents #[c]) = .error "Illegal target (CR 601.2c)" ∧
    g.applyAction p (.choosePermanents #[c]) = .error "Illegal target (CR 601.2c)" := by
  have hraw : g.rawActor = some p := by
    unfold rawActor; simp [hover, hpend, hliv]
  have hactFor : g.applyActionFor p (.choosePermanents #[c]) = .error "Illegal target (CR 601.2c)" := by
    unfold applyActionFor
    simp only [hpend]
    unfold answerResolutionChoice
    simp only [hpend, playerId_bne_self_ns, Bool.false_eq_true, ↓reduceIte]
    apply withFreshTaskScopeM_error_ns
    let g0 : Game := { g with taskInsertBase := some g.tasks.size }
    let g1 : Game := g0.change (.pending .none)
    have h1objs : g1.objects = g.objects := by
      unfold g1 change applyEngineEvent; dsimp only [GameEvent.change]
      unfold applyChange
      dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
        updatePhasedOutTracking, pushEvent]; rfl
    have h1ix : g1.stateIndex.objCount = g.stateIndex.objCount ∧
        g1.stateIndex.objSlots = g.stateIndex.objSlots ∧
        g1.stateIndex.objOverflow = g.stateIndex.objOverflow := by
      unfold g1 change applyEngineEvent; dsimp only [GameEvent.change]
      unfold applyChange
      dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
        updatePhasedOutTracking]
      exact pushEvent_objFields_ns g0 (.engine g0.turnNumber (.pending .none))
    have h1stk : g1.stack = g.stack := by
      unfold g1 change applyEngineEvent; dsimp only [GameEvent.change]
      unfold applyChange
      dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
        updatePhasedOutTracking, pushEvent]; rfl
    have h1find : g1.findObject? c = some obj := by
      unfold findObject? findObjectIdx?
      dsimp only
      have hslotEq : g1.stateIndex.findObjIdx? c = g.stateIndex.findObjIdx? c := by
        unfold StateIndex.findObjIdx?; rw [h1ix.2.1, h1ix.2.2]
      rw [h1objs, h1ix.1, hslotEq]
      exact hfind
    have h1se : g1.stackEntry? c = some e := by
      unfold stackEntry?; rw [h1stk]; exact hse
    have h1iso : g1.StackSelfZoneIsolated obj.id :=
      StackSelfZoneIsolated.of_change_pending g0 obj.id .none hiso
    exact retargetStackObjectAtSlot_self_strict_error g1 p targets c slotIdx staged
      mustChange obj e ht0 h1find h1se hzone h1iso hlt
  refine ⟨hactFor, ?_⟩
  unfold applyAction
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hraw, hdec, pure, Except.pure, bind, Except.bind]
  exact hactFor

/-- CR 115.5 / 707.10 copy-vs-original contrast: When a copy `copyId` of a
stack-targeting spell `origObj` is on the stack (`copyId ≠ origObj.id`), the
copy cannot target *itself* (`Target.card copyId ∉ legal`), while it *can*
legally target the *original* spell (`Target.card origObj.id ∈ legal`). -/
theorem copy_cannot_target_self_can_target_original (g : Game) (copier : PlayerId)
    (pred : ObjectPred) (copyId : ObjectId) (origEntry : StackEntry) (origObj : GameObject)
    (horigStk : origEntry ∈ g.stack)
    (horigFind : g.findObject? origEntry.objectId = some origObj)
    (horigZone : origObj.zone = .stack)
    (hne : origObj.id ≠ copyId)
    (hpred : ∀ env : EvalEnv, EvalExpr.evalObjectPred g env (.live origObj) pred = true) :
    let dom : TargetDomain := .object { zones := #[.stack], owner := .any } pred
    Target.card copyId ∉ g.legalTargetsForDomain copier dom (some copyId) (some copyId) ∧
    Target.card origObj.id ∈ g.legalTargetsForDomain copier dom (some copyId) (some copyId) := by
  let dom : TargetDomain := .object { zones := #[.stack], owner := .any } pred
  have hso : dom.IsStackOnly := by
    unfold dom TargetDomain.IsStackOnly
    intro zk hzk; simpa using hzk
  refine ⟨?_, ?_⟩
  · exact (legalTargetsForDomain_stackOnly_not_mem_self g copier dom (some copyId) (some copyId)
      #[] none copyId hso
      (SelfStackIdResolvesTo.of_explicit g (some copyId) copyId)).1
  · rcases legalTargetsForDomain_nonAnyOf_eq_ns g copier dom (some copyId) (some copyId) #[] none
      copyId (fun _ h => by unfold dom at h; cases h) (SelfStackIdResolvesTo.of_explicit g (some copyId) copyId)
      with ⟨env, heq⟩
    rw [heq]
    exact legalTargetsForDomainLeaf_object_stack_mem_other g copier pred (some copyId) copyId env
      origEntry origObj horigStk horigFind horigZone hne (hpred env)

end RetargetingAndCopies

/-! ## Section 6: Resolution-Time Target Recheck (CR 115.5 / 608.2b) -/

section ResolutionRecheck

private theorem filterMap_mapIdx_eq_empty_of_all_none_ns {α β : Type} (xs : Array α)
    (f : Nat × α → Option β)
    (hall : ∀ i (hi : i < xs.size), f (i, xs[i]) = none) :
    ((xs.mapIdx fun i x => (i, x)).filterMap f).isEmpty = true := by
  apply Array.isEmpty_iff_size_eq_zero.mpr
  cases hsz : ((xs.mapIdx fun i x => (i, x)).filterMap f).size with
  | zero => rfl
  | succ n =>
    exfalso
    have hpos : 0 < ((xs.mapIdx fun i x => (i, x)).filterMap f).size := by omega
    obtain ⟨⟨i, t⟩, hmi, hcp⟩ := Array.mem_filterMap.mp (Array.getElem_mem hpos)
    obtain ⟨j, hj, hjEq⟩ := Array.mem_iff_getElem.mp hmi
    have hjLt : j < xs.size := by simpa using hj
    simp only [Array.getElem_mapIdx, Prod.mk.injEq] at hjEq
    obtain ⟨rfl, rfl⟩ := hjEq
    rw [hall j hjLt] at hcp
    cases hcp

/-- CR 115.5 / 608.2b: If a spell or ability has a non-empty `TargetSpec` and a
non-empty list of announced `targets`, and every announced target points to
`selfId` (`Target.card selfId` or `Target.permanent selfId`), then
`Game.targetsAllIllegalForSpec` returns `true`. -/
theorem targetsAllIllegalForSpec_self_true (g : Game) (controller : PlayerId)
    (spec : TargetSpec) (targets : Array Target)
    (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none)
    (selfId : ObjectId)
    (hspec : spec.isEmpty = false) (htgts : targets.isEmpty = false)
    (hres : g.SelfStackIdResolvesTo sourceId stackSelfId selfId)
    (hiso : g.StackSelfZoneIsolated selfId)
    (hall : ∀ t ∈ targets, t = Target.card selfId ∨ t = Target.permanent selfId) :
    g.targetsAllIllegalForSpec controller spec targets skippedOptionalSlots sourceId stackSelfId =
      true := by
  have hslotFalse : ∀ (slot : TargetSlot) (announced : Array (Array Target)) (t : Target),
      (t = Target.card selfId ∨ t = Target.permanent selfId) →
      (g.legalTargetsForSlot controller slot sourceId stackSelfId announced).contains t = false := by
    intro slot announced t ht
    have ⟨hc, hp⟩ := legalTargetsForSlot_contains_self_false g controller slot sourceId stackSelfId
      announced none selfId hres hiso
    rcases ht with rfl | rfl
    · exact hc
    · exact hp
  unfold targetsAllIllegalForSpec
  simp only [hspec, htgts, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hemp :
      ((targets.mapIdx fun i t => (i, t)).filterMap fun (i, t) =>
        let pos := (activeTargetPosIndices spec targets skippedOptionalSlots)[i]?.getD i
        let slot := spec.slotAtPos pos
        let legal := g.legalTargetsForSlot controller slot sourceId stackSelfId
          (targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skippedOptionalSlots) targets)
        if legal.contains t then some (pos, t)
        else if skippedOptionalSlots.isEmpty && spec.isMultiSlot && slot.allowsZero &&
            ((targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skippedOptionalSlots) targets)[spec.slotIndexOfPos pos + 1]?.getD #[]).isEmpty then
          let nextSi := spec.slotIndexOfPos pos + 1
          match spec.slots[nextSi]? with
          | some nextSlot =>
            let nextLegal := g.legalTargetsForSlot controller nextSlot sourceId stackSelfId
              (targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skippedOptionalSlots) targets)
            if nextLegal.contains t then some ((spec.posRangeOfSlot nextSi).1, t)
            else none
          | none => none
        else none).isEmpty = true := by
    apply filterMap_mapIdx_eq_empty_of_all_none_ns
    intro i hi
    have hti := hall targets[i] (Array.getElem_mem hi)
    dsimp only
    let pos := (activeTargetPosIndices spec targets skippedOptionalSlots)[i]?.getD i
    let announcedSlots :=
      targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skippedOptionalSlots) targets
    have hnot1 := hslotFalse (spec.slotAtPos pos) announcedSlots targets[i] hti
    change (if (g.legalTargetsForSlot controller (spec.slotAtPos pos) sourceId stackSelfId
        announcedSlots).contains targets[i] then some (pos, targets[i])
      else if skippedOptionalSlots.isEmpty && spec.isMultiSlot && (spec.slotAtPos pos).allowsZero &&
          (announcedSlots[spec.slotIndexOfPos pos + 1]?.getD #[]).isEmpty then
        let nextSi := spec.slotIndexOfPos pos + 1
        match spec.slots[nextSi]? with
        | some nextSlot =>
          let nextLegal := g.legalTargetsForSlot controller nextSlot sourceId stackSelfId announcedSlots
          if nextLegal.contains targets[i] then some ((spec.posRangeOfSlot nextSi).1, targets[i])
          else none
        | none => none
      else none) = none
    simp only [hnot1, Bool.false_eq_true, ↓reduceIte]
    split
    · cases hns : spec.slots[spec.slotIndexOfPos pos + 1]? with
      | none => rfl
      | some nextSlot =>
        dsimp only
        have hnot2 := hslotFalse nextSlot announcedSlots targets[i] hti
        simp only [hnot2, Bool.false_eq_true, ↓reduceIte]
    · rfl
  exact ite_eq_left_iff.mpr (fun h => absurd hemp h)

/-- CR 115.5 / 608.2b: `Game.abilityTargetsAllIllegal` returns `true` for any
activated or triggered ability `obj` on the stack whose announced targets all
point to `obj.id`. -/
theorem abilityTargetsAllIllegal_self_true (g : Game) (controller : PlayerId)
    (obj : GameObject) (e : Option Effect) (t : Option TriggeredAbility)
    (targets : Array Target) (skippedOptionalSlots : Array Nat := #[])
    (hzone : obj.zone = .stack)
    (hiso : g.StackSelfZoneIsolated obj.id)
    (hspec : (match e with
      | some eff => eff.effectiveTargetSpec
      | none =>
        match t with
        | some ab => (g.expandEachOpponentEffect controller ab.effect (some obj.id) obj.sourceId).effectiveTargetSpec
        | none => .none).isEmpty = false)
    (htgts : targets.isEmpty = false)
    (hall : ∀ tgt ∈ targets, tgt = Target.card obj.id ∨ tgt = Target.permanent obj.id) :
    g.abilityTargetsAllIllegal controller obj e t targets skippedOptionalSlots = true := by
  unfold abilityTargetsAllIllegal
  have hself : (if obj.zone == .stack then some obj.id else none) = some obj.id := by
    rw [hzone, zone_beq_stack_self_ns]; rfl
  rw [hself]
  exact targetsAllIllegalForSpec_self_true g controller _ targets skippedOptionalSlots
    obj.sourceId (some obj.id) obj.id hspec htgts
    (SelfStackIdResolvesTo.of_explicit g obj.sourceId obj.id) hiso hall

/-- CR 115.5 / 608.2b: `Game.sequenceAllTargetsIllegal` returns `true` when the
resolving spell or ability (`resolvingAbility <|> resolvingSpell = some selfId`)
has only self-targets. -/
theorem sequenceAllTargetsIllegal_self_true (g : Game) (controller : PlayerId)
    (effect : Effect) (targets : Array Target) (sourceId : Option ObjectId := none)
    (selfId : ObjectId)
    (hresId : g.resolvingAbility.orElse (fun _ => g.resolvingSpell) = some selfId)
    (hreq : effect.requiresTarget = true)
    (hspec : effect.effectiveTargetSpec.isEmpty = false)
    (htgts : targets.isEmpty = false)
    (hiso : g.StackSelfZoneIsolated selfId)
    (hall : ∀ t ∈ targets, t = Target.card selfId ∨ t = Target.permanent selfId) :
    g.sequenceAllTargetsIllegal controller effect targets sourceId = true := by
  unfold sequenceAllTargetsIllegal
  rw [hresId]
  have hallIll := targetsAllIllegalForSpec_self_true g controller effect.effectiveTargetSpec
    targets g.resolvingSkippedSlots sourceId (some selfId) selfId hspec htgts
    (SelfStackIdResolvesTo.of_explicit g sourceId selfId) hiso hall
  simp only [hreq, htgts, hallIll, Bool.and_false, Bool.not_false, Bool.true_and, Bool.or_true]

/-- CR 115.5 / 608.2b: `Game.withLegalSpecTarget` treats a self-target of the
currently resolving spell or ability as illegal and invokes
`Game.illegalAbilityTarget` instead of the effect callback `f`. -/
theorem withLegalSpecTarget_self_illegal (g : Game) (controller : PlayerId)
    (spec : TargetSpec) (t : Target) (rest : Array Target)
    (f : Game → Target → Game) (sourceId : Option ObjectId := none)
    (missing : Option String := none) (selfId : ObjectId)
    (hresId : g.resolvingAbility.orElse (fun _ => g.resolvingSpell) = some selfId)
    (hiso : g.StackSelfZoneIsolated selfId)
    (hself : t = Target.card selfId ∨ t = Target.permanent selfId) :
    g.withLegalSpecTarget controller spec (#[t] ++ rest) f sourceId missing =
      g.illegalAbilityTarget t := by
  have ⟨hc, hp⟩ := legalTargetsForSpec_not_mem_self g controller spec sourceId (some selfId) none
    selfId (SelfStackIdResolvesTo.of_explicit g sourceId selfId) hiso
  have hnotCont : (g.legalTargetsForSpec controller spec sourceId (some selfId) none).contains t = false := by
    apply Bool.eq_false_iff.mpr
    intro hcont
    have hmem := (array_contains_target_iff_mem_ns _ _).mp hcont
    rcases hself with rfl | rfl
    · exact hc hmem
    · exact hp hmem
  have hget0 : (#[t] ++ rest)[0]? = some t := by
    simp [Array.getElem?_append]
  unfold withLegalSpecTarget withLegalTarget
  rw [hresId]
  dsimp only
  rw [hget0]
  dsimp only
  rw [hnotCont]
  rfl

/-- CR 115.5 / 608.2b: On any non-empty stack (as holds for every real
resolving spell or ability), `Game.buildLegalTargetSlots` for a single-slot
`spec` with singleton self-target `#[t]` classifies `t` into `illegals` and
leaves `legalSlots` empty. -/
theorem buildLegalTargetSlots_singleton_self_illegal (g : Game) (controller : PlayerId)
    (slot : TargetSlot) (t : Target) (sourceId : Option ObjectId) (selfId : ObjectId)
    (hneStack : g.stack.isEmpty = false)
    (hresId : g.resolvingAbility.orElse (fun _ => g.resolvingSpell) = some selfId)
    (hnoGc : slot.groupConstraint? = none)
    (hiso : g.StackSelfZoneIsolated selfId)
    (hself : t = Target.card selfId ∨ t = Target.permanent selfId) :
    g.buildLegalTargetSlots controller { slots := #[slot] } #[t] sourceId #[] =
      (#[#[]], #[t]) := by
  have ⟨hc, hp⟩ := legalTargetsForSlot_contains_self_false g controller slot sourceId (some selfId)
    (targetSlotsForPosIndices { slots := #[slot] } (activeTargetPosIndices { slots := #[slot] } #[t] #[]) #[t])
    none selfId (SelfStackIdResolvesTo.of_explicit g sourceId selfId) hiso
  have hnotT : (g.legalTargetsForSlot controller slot sourceId (some selfId)
      (targetSlotsForPosIndices { slots := #[slot] } (activeTargetPosIndices { slots := #[slot] } #[t] #[]) #[t])).contains t = false := by
    rcases hself with rfl | rfl
    · exact hc
    · exact hp
  have hnoCon : ({ slots := #[slot] } : TargetSpec).constraintPosGroups = #[] := by
    unfold TargetSpec.constraintPosGroups
    have hgo0 : TargetSpec.constraintPosGroups.goIntra { slots := #[slot] } 0 0 #[] = #[] := by
      unfold TargetSpec.constraintPosGroups.goIntra
      simp only [show 0 < (#[slot] : Array TargetSlot).size from Nat.zero_lt_one, ↓reduceDIte,
        show (#[slot] : Array TargetSlot)[0] = slot from rfl, hnoGc]
      unfold TargetSpec.constraintPosGroups.goIntra
      simp
    rw [hgo0]
    rfl
  have hsingle : ({ slots := #[slot] } : TargetSpec).isMultiSlot = false := by
    unfold TargetSpec.isMultiSlot; rfl
  have hslotNonEmpty : (#[slot] : Array TargetSlot).isEmpty = false := rfl
  have hslotSz1 : (#[slot] : Array TargetSlot).size = 1 := rfl
  have htSz1 : (#[t] : Array Target).size = 1 := rfl
  have ht0 : (#[t] : Array Target)[0]? = some t := rfl
  have hslot0 : (#[slot] : Array TargetSlot)[0]? = some slot := rfl
  unfold buildLegalTargetSlots
  rw [hresId]
  dsimp only
  simp only [hslotNonEmpty, Bool.false_eq_true, ↓reduceIte, hslotSz1, htSz1, hsingle,
    Bool.not_false, hneStack, Bool.false_and, Bool.or_false, hnoCon, Array.isEmpty_empty,
    Bool.not_true]
  rw [Id.run_bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' [:1].start [:1].size [:1].step = [0] := rfl
  rw [hr]
  simp only [List.forIn_cons, List.forIn_nil, ht0, hslot0, Option.getD_some, hnotT,
    Bool.false_eq_true, ↓reduceIte]
  rfl

end ResolutionRecheck

/-! ## Section 7: Concrete End-to-End Non-Vacuity Witnesses (CR 115.5) -/

section ConcreteWitnesses

private def nsAlice : Player := { id := ⟨0⟩, name := "Alice", life := 20 }
private def nsBob : Player := { id := ⟨1⟩, name := "Bob", life := 20 }

private def nsAnyPlayerFilter : PlayerFilter := { relation := .anyPlayer, pred := .any }

private def nsStackSpellSlot : TargetSlot :=
  { domain := .object { zones := #[.stack], owner := .any } .anyObject, count := .exact 1 }

private def nsStackSpellSpec : TargetSpec :=
  { slots := #[nsStackSpellSlot] }

private def nsCounterspellEffect : Effect :=
  { targets := nsStackSpellSpec, body := .stack (.counterStack (.target 0)) }

private def nsCounterspellCard : CardDef :=
  { name := "Counterspell"
    types := #[.instant]
    spellAbility := some { effect := nsCounterspellEffect } }

private def nsBoltEffect : Effect :=
  { targets := TargetSpec.player, body := .damage (.deal .this (.targetSlot 0) (.const 3)) }

private def nsBoltCard : CardDef :=
  { name := "Lightning Bolt"
    types := #[.instant]
    spellAbility := some { effect := nsBoltEffect } }

private def nsModalCounterSpec : ModalSpec :=
  { modes := #[nsCounterspellEffect, { body := .noop }] }

private def nsModalCounterCard : CardDef :=
  { name := "Modal Counter"
    types := #[.instant]
    spellAbility := some { effect := { body := .chooseModes nsModalCounterSpec } } }

private def nsActivatedAbilitySlot : TargetSlot :=
  { domain := .stackAbility nsAnyPlayerFilter .anyObject .activated false none, count := .exact 1 }

private def nsActivatedAbilitySpec : TargetSpec :=
  { slots := #[nsActivatedAbilitySlot] }

private def nsStifleActivatedEffect : Effect :=
  { targets := nsActivatedAbilitySpec, body := .stack (.counterStack (.target 0)) }

private def nsTriggeredAbilitySlot : TargetSlot :=
  { domain := .stackAbility nsAnyPlayerFilter .anyObject .triggered false none, count := .exact 1 }

private def nsTriggeredAbilitySpec : TargetSpec :=
  { slots := #[nsTriggeredAbilitySlot] }

private def nsStifleTriggeredEffect : Effect :=
  { targets := nsTriggeredAbilitySpec, body := .stack (.counterStack (.target 0)) }

private def nsSourcePerm : GameObject :=
  { id := ⟨1⟩
    printed := { name := "Stifle Artifact", types := #[.artifact] }
    owner := ⟨0⟩
    controller := some ⟨0⟩
    zone := .battlefield }

private def nsCounterspellObj : GameObject :=
  { id := ⟨10⟩
    printed := nsCounterspellCard
    owner := ⟨0⟩
    controller := some ⟨0⟩
    zone := .stack }

private def nsBoltObj : GameObject :=
  { id := ⟨11⟩
    printed := nsBoltCard
    owner := ⟨1⟩
    controller := some ⟨1⟩
    zone := .stack }

private def nsModalCounterObj : GameObject :=
  { id := ⟨12⟩
    printed := nsModalCounterCard
    owner := ⟨0⟩
    controller := some ⟨0⟩
    zone := .stack }

private def nsActivatedAbObj1 : GameObject :=
  { id := ⟨20⟩
    printed := { name := "Stifle Artifact", types := #[.artifact] }
    owner := ⟨0⟩
    controller := some ⟨0⟩
    zone := .stack
    sourceId := some ⟨1⟩
    abilityEffect := some nsStifleActivatedEffect }

private def nsActivatedAbObj2 : GameObject :=
  { id := ⟨21⟩
    printed := { name := "Stifle Artifact", types := #[.artifact] }
    owner := ⟨1⟩
    controller := some ⟨1⟩
    zone := .stack
    sourceId := some ⟨1⟩
    abilityEffect := some { body := .noop } }

private def nsTriggeredAbObj : GameObject :=
  { id := ⟨30⟩
    printed := { name := "Trigger Source", types := #[.enchantment] }
    owner := ⟨0⟩
    controller := some ⟨0⟩
    zone := .stack
    sourceId := some ⟨1⟩
    abilityEffect := some nsStifleTriggeredEffect
    triggeredAbility := some { pattern := .thisEnters, effect := nsStifleTriggeredEffect } }

private def nsCopyCounterObj : GameObject :=
  { id := ⟨100⟩
    printed := nsCounterspellCard
    owner := ⟨0⟩
    controller := some ⟨0⟩
    zone := .stack
    isCopy := true }

private def mkNsGame (objs : Array GameObject) (stk : Array StackEntry)
    (pend : Pending := .none) (prop : Option ProposedSpell := none)
    (resSpell : Option ObjectId := none) (resAb : Option ObjectId := none) : Game :=
  { players := #[nsAlice, nsBob]
    objects := objs
    stack := stk
    pending := pend
    proposedSpell := prop
    continuations :=
      if resSpell.isSome || resAb.isSome then
        #[{ resolvingSpell := resSpell, resolvingAbility := resAb }]
      else #[]
    turnNumber := 1
    activePlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .precombatMain
    nextObjectId := 200 }

private theorem mkNsGame_decidesFor_self (objs : Array GameObject) (stk : Array StackEntry)
    (pend : Pending) (prop : Option ProposedSpell) (resSpell resAb : Option ObjectId) :
    (mkNsGame objs stk pend prop resSpell resAb).decidesFor ⟨0⟩ ⟨0⟩ = true := by
  unfold decidesFor controllingPlayerOf?
  rfl

private theorem mkNsGame_stillInGame_zero (objs : Array GameObject) (stk : Array StackEntry)
    (pend : Pending) (prop : Option ProposedSpell) (resSpell resAb : Option ObjectId) :
    (mkNsGame objs stk pend prop resSpell resAb).stillInGame ⟨0⟩ = true := by
  unfold stillInGame
  rfl

private theorem baseCard_clean_stack_ns (g : Game) (o : GameObject)
    (hzone : o.zone = .stack)
    (hfd : o.status.faceDown = false)
    (hae : g.activeEffects = #[]) :
    g.baseCard o = o.printed := by
  have hls : g.layerSummary = {} := by simp [layerSummary, hae]
  have hzb : (Zone.stack == Zone.battlefield) = false := rfl
  unfold baseCard copiableValues unmaskedCopiableValues isFaceDownMasked isFaceDownExiled
  simp [hzone, hfd, hls, hzb]

private theorem evalLayer3_clean_ns (g : Game) (o : GameObject)
    (hae : g.activeEffects = #[]) :
    g.evalLayer3 o = #[] := by
  have hls : g.layerSummary = {} := by simp [layerSummary, hae]
  unfold evalLayer3
  simp [hls]

private theorem expandEachOpponentEffect_static_ns (g : Game) (p : PlayerId) (m : Effect)
    (sid src : Option ObjectId)
    (hno : (m.targets.slots.any fun s => s.forEach?.isSome || s.xBound?.isSome) = false) :
    g.expandEachOpponentEffect p m sid (sourceId := src) = m := by
  unfold expandEachOpponentEffect
  simp only [hno, Bool.not_false, ↓reduceIte]

private theorem chosenXOf?_none_ns (g : Game) (id : ObjectId)
    (hobj : (g.findObject? id).bind (·.chosenX) = none)
    (hev : g.events = #[]) :
    g.chosenXOf? id = none := by
  unfold chosenXOf?
  rw [hobj, hev]
  rfl

private theorem monstrosityXOf?_none_bf_ns (g : Game) (id : ObjectId) (o : GameObject)
    (hfind : g.findObject? id = some o) (hzone : o.zone = .battlefield)
    (hmx : o.status.monstrosityX = none) :
    g.monstrosityXOf? id = none := by
  unfold monstrosityXOf?
  rw [hfind]
  dsimp only
  rw [hzone]
  exact hmx

private theorem single_slot_constraintPosGroups_ns (sl : TargetSlot)
    (hnoGc : sl.groupConstraint? = none) :
    ({ slots := #[sl] } : TargetSpec).constraintPosGroups = #[] := by
  unfold TargetSpec.constraintPosGroups TargetSpec.constraintPosGroups.goIntra
  simp only [show 0 < (#[sl] : Array TargetSlot).size from Nat.zero_lt_one, ↓reduceDIte,
    show (#[sl] : Array TargetSlot)[0] = sl from rfl, hnoGc]
  unfold TargetSpec.constraintPosGroups.goIntra
  simp

private theorem single_slot_slotAtPos_zero_ns (sl : TargetSlot)
    (hpos : 0 < sl.width) :
    ({ slots := #[sl] } : TargetSpec).slotAtPos 0 = sl := by
  unfold TargetSpec.slotAtPos TargetSpec.slotAtPos? TargetSpec.slotAtPos?.go
  simp [hpos]

private theorem resolveObjTargetSpec_static_ns (g : Game) (o : GameObject) (sl : TargetSlot)
    (hnoForEach : sl.forEach? = none) (hnoXBound : sl.xBound? = none)
    (hnoOnlyIf : sl.onlyIf? = none) (hnoDiv : sl.division? = none)
    (hnoX : g.chosenXOf? o.id = none)
    (hnoObjX : o.chosenX = none)
    (hnoSrcX : o.sourceId.bind (fun sid => (g.monstrosityXOf? sid).orElse (fun _ => g.chosenXOf? sid)) = none) :
    g.resolveObjTargetSpec o { slots := #[sl] } = { slots := #[sl] } := by
  have hnoAny : (({ slots := #[sl] } : TargetSpec).slots.any fun s => s.forEach?.isSome || s.xBound?.isSome) = false := by
    simp [hnoForEach, hnoXBound]
  have hprune : ∀ ctrl src sid, g.pruneInactiveOnlyIfSpec ctrl { slots := #[sl] } src sid = { slots := #[sl] } := by
    intro ctrl src sid; unfold pruneInactiveOnlyIfSpec; simp [hnoOnlyIf]
  have hxNone : (o.chosenX.orElse (fun _ => g.chosenXOf? o.id)).orElse (fun _ =>
      o.sourceId.bind (fun sid => (g.monstrosityXOf? sid).orElse (fun _ => g.chosenXOf? sid))) = none := by
    rw [hnoObjX, Option.orElse_none, hnoX, Option.orElse_none, hnoSrcX]
  have hnoDynDiv : ∀ (f : TargetSlot → Bool), f sl = false →
      (#[sl] : Array TargetSlot).any f = false := fun f hf => by simp [hf]
  unfold resolveObjTargetSpec
  dsimp only
  rw [hnoAny]
  have hiteF : ∀ {α : Type} (a b : α), (if false = true then a else b) = b := fun _ _ => rfl
  rw [hiteF, hprune, hxNone]
  dsimp only
  rw [hnoDynDiv _ (by rw [hnoDiv])]
  rfl

private theorem nsCounterspellCard_spellEffect_ns :
    nsCounterspellCard.spellEffect = some nsCounterspellEffect := by
  unfold CardDef.spellEffect
  simp only [nsCounterspellCard, Array.isEmpty_empty, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

private theorem nsModalCounterCard_spellEffect_ns :
    nsModalCounterCard.spellEffect = some { body := .chooseModes nsModalCounterSpec } := by
  unfold CardDef.spellEffect
  simp only [nsModalCounterCard, Array.isEmpty_empty, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

private theorem nsCounterspell_targetSpecOf (g : Game) (e : StackEntry)
    (hnoOvr : (match g.proposedSpell with
      | some prop => if prop.spellId == ⟨10⟩ then prop.targetSpecOverride else none
      | none => none) = none)
    (hnoK : g.wasKicked ⟨10⟩ = false)
    (hnoG : g.proposedSpell.any (fun p => p.spellId == ⟨10⟩ && p.giftTo.isSome) = false)
    (hnoB : g.proposedSpell.any (fun p => p.spellId == ⟨10⟩ && p.bargained) = false)
    (hse : g.stackEntry? ⟨10⟩ = some e)
    (hae : g.activeEffects = #[])
    (hev : g.events = #[])
    (hfind : g.findObject? ⟨10⟩ = some nsCounterspellObj) :
    g.targetSpecOf nsCounterspellObj = nsStackSpellSpec := by
  have hbc : g.baseCard nsCounterspellObj = nsCounterspellCard :=
    baseCard_clean_stack_ns g nsCounterspellObj rfl rfl hae
  have htc : g.evalLayer3 nsCounterspellObj = #[] := evalLayer3_clean_ns g nsCounterspellObj hae
  have hnoX : g.chosenXOf? ⟨10⟩ = none :=
    chosenXOf?_none_ns g ⟨10⟩ (by rw [hfind]; rfl) hev
  have hcur : g.currentSpellEffect nsCounterspellObj = some nsCounterspellEffect := by
    unfold currentSpellEffect
    have hstk : g.stack.find? (fun se => se.objectId == ⟨10⟩) = some e := hse
    have hnoGe : g.giftPromisedTo? ⟨10⟩ = none := by unfold giftPromisedTo?; rw [hev]; rfl
    have hnoBe : g.wasBargained ⟨10⟩ = false := by
      unfold wasBargained; rw [hev]; simp [GameEvent.wasBargained]
    have hspe := nsCounterspellCard_spellEffect_ns
    have hnotMod : nsCounterspellCard.isModal = false := by
      unfold CardDef.isModal CardDef.modalSpec?
      rw [hspe]; rfl
    have hnoX10 : (if nsCounterspellObj.zone == .stack then
        nsCounterspellObj.chosenX.orElse (fun _ => g.chosenXOf? nsCounterspellObj.id) else none) = none := by
      simp only [nsCounterspellObj, zone_beq_stack_self_ns, ↓reduceIte, Option.orElse_none, hnoX]
    have hexp : ∀ ctrl, g.expandEachOpponentEffect ctrl nsCounterspellEffect (some ⟨10⟩) (some ⟨10⟩) = nsCounterspellEffect :=
      fun ctrl => expandEachOpponentEffect_static_ns g ctrl nsCounterspellEffect (some ⟨10⟩) (some ⟨10⟩)
        (by simp [nsCounterspellEffect, nsStackSpellSpec, nsStackSpellSlot])
    change (match g.stack.find? (fun se => se.objectId == ⟨10⟩) with
      | some e => g.spellEffectOf nsCounterspellObj e.chosenMode e.extraModes
          (kicked := g.wasKicked ⟨10⟩)
          (giftPromised := (g.giftPromisedTo? ⟨10⟩).isSome ||
            g.proposedSpell.any (fun p => p.spellId == ⟨10⟩ && p.giftTo.isSome))
          (bargained := g.wasBargained ⟨10⟩ ||
            g.proposedSpell.any (fun p => p.spellId == ⟨10⟩ && p.bargained))
      | none => _) = some nsCounterspellEffect
    rw [hstk, hnoK, hnoGe, hnoG, hnoBe, hnoB]
    dsimp only [Option.isSome, Bool.false_or]
    unfold spellEffectOf
    rw [hbc, htc, hnoX10]
    simp only [hnotMod, Bool.false_eq_true, ↓reduceIte, hspe, Option.map_some,
      applyCastContextTargetMods, Bool.false_or, Bool.not_false, Bool.and_self,
      Array.isEmpty_empty]
    dsimp only [nsCounterspellObj]
    simp only [zone_beq_stack_self_ns, ↓reduceIte, Option.orElse_none]
    rw [hexp]
  unfold targetSpecOf
  rw [hcur]
  dsimp only [nsCounterspellObj, nsCounterspellEffect]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  have hraw : (match g.proposedSpell with
      | some prop =>
        if (prop.spellId == { raw := 10 }) = true then prop.targetSpecOverride.getD nsStackSpellSpec
        else nsStackSpellSpec
      | none => nsStackSpellSpec) = nsStackSpellSpec := by
    cases hpr : g.proposedSpell with
    | none => rfl
    | some prop =>
      rw [hpr] at hnoOvr
      dsimp only at hnoOvr ⊢
      by_cases hc : (prop.spellId == { raw := 10 }) = true
      · simp only [hc, ↓reduceIte] at hnoOvr ⊢
        rw [hnoOvr]; rfl
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
  change g.resolveObjTargetSpec nsCounterspellObj
    (match g.proposedSpell with
      | some prop =>
        if (prop.spellId == { raw := 10 }) = true then prop.targetSpecOverride.getD nsStackSpellSpec
        else nsStackSpellSpec
      | none => nsStackSpellSpec) = nsStackSpellSpec
  rw [hraw]
  exact resolveObjTargetSpec_static_ns g nsCounterspellObj nsStackSpellSlot rfl rfl rfl rfl
    hnoX rfl rfl

/-- Concrete Witness 1 (CR 115.5 stack spell & modal spell):
1. With Counterspell (`⟨10⟩`) and Lightning Bolt (`⟨11⟩`) on the stack,
   `Game.applyAction ⟨0⟩ (.target (.card ⟨10⟩))` is rejected with
   `"Illegal target (CR 601.2c)"`, while `Target.card ⟨11⟩` *is* in
   `legalProposedTargets`.
2. When a modal counter spell (`⟨12⟩`) is the sole spell on the stack,
   `announceMode ⟨0⟩ 0` for the `"Counter target spell"` mode is rejected with
   `"That mode has no legal target (CR 700.2a)"`. -/
theorem concrete_spell_and_modal_no_self_target_witness :
    let eCounter : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[] }
    let eBolt : StackEntry := { objectId := ⟨11⟩, controller := ⟨1⟩, targets := #[.player ⟨0⟩] }
    let propCounter : ProposedSpell :=
      { caster := ⟨0⟩, cost := ManaCost.empty, spellId := ⟨10⟩, sourceId := none,
        original := nsCounterspellObj, kind := .spell }
    let gBoth := mkNsGame #[nsCounterspellObj, nsBoltObj] #[eBolt, eCounter]
      (.chooseTargets ⟨0⟩) (some propCounter)
    let eModal : StackEntry := { objectId := ⟨12⟩, controller := ⟨0⟩, targets := #[] }
    let propModal : ProposedSpell :=
      { caster := ⟨0⟩, cost := ManaCost.empty, spellId := ⟨12⟩, sourceId := none,
        original := nsModalCounterObj, kind := .spell }
    let gModalOnly := mkNsGame #[nsModalCounterObj] #[eModal] (.chooseMode ⟨0⟩) (some propModal)
    gBoth.applyAction ⟨0⟩ (.target (.card ⟨10⟩)) = .error "Illegal target (CR 601.2c)" ∧
    Target.card ⟨11⟩ ∈ gBoth.legalProposedTargets ⟨0⟩ nsCounterspellObj ∧
    gModalOnly.announceMode ⟨0⟩ 0 = .error "That mode has no legal target (CR 700.2a)" := by
  let eCounter : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[] }
  let eBolt : StackEntry := { objectId := ⟨11⟩, controller := ⟨1⟩, targets := #[.player ⟨0⟩] }
  let propCounter : ProposedSpell :=
    { caster := ⟨0⟩, cost := ManaCost.empty, spellId := ⟨10⟩, sourceId := none,
      original := nsCounterspellObj, kind := .spell }
  let gBoth := mkNsGame #[nsCounterspellObj, nsBoltObj] #[eBolt, eCounter]
    (.chooseTargets ⟨0⟩) (some propCounter)
  let eModal : StackEntry := { objectId := ⟨12⟩, controller := ⟨0⟩, targets := #[] }
  let propModal : ProposedSpell :=
    { caster := ⟨0⟩, cost := ManaCost.empty, spellId := ⟨12⟩, sourceId := none,
      original := nsModalCounterObj, kind := .spell }
  let gModalOnly := mkNsGame #[nsModalCounterObj] #[eModal] (.chooseMode ⟨0⟩) (some propModal)
  have hfind10 : gBoth.findObject? ⟨10⟩ = some nsCounterspellObj := by
    simp [findObject?, findObjectIdx?, gBoth, mkNsGame, Array.findIdx?, Array.findIdx?.loop,
      nsCounterspellObj, nsBoltObj, objectId_beq_iff_ns]
  have hfind11 : gBoth.findObject? ⟨11⟩ = some nsBoltObj := by
    simp [findObject?, findObjectIdx?, gBoth, mkNsGame, Array.findIdx?, Array.findIdx?.loop,
      nsCounterspellObj, nsBoltObj, objectId_beq_iff_ns]
  have hse10 : gBoth.stackEntry? ⟨10⟩ = some eCounter := by
    simp [stackEntry?, gBoth, mkNsGame, eBolt, eCounter, objectId_beq_iff_ns]
  have hspec10 : gBoth.targetSpecOf nsCounterspellObj = nsStackSpellSpec :=
    nsCounterspell_targetSpecOf gBoth eCounter rfl
      (by unfold wasKicked; simp [gBoth, mkNsGame, propCounter, GameEvent.wasKicked, GameEvent.timesKicked])
      rfl rfl hse10 rfl rfl hfind10
  have hawait10 : gBoth.objectAwaitingTargets = some nsCounterspellObj := by
    unfold objectAwaitingTargets
    have hpr : gBoth.proposedSpell = some propCounter := rfl
    rw [hpr, Option.bind_some]
    change (match gBoth.findObject? ⟨10⟩ with | some o => some o | none => _) = some nsCounterspellObj
    rw [hfind10]
  have hiso10 : gBoth.StackSelfZoneIsolated ⟨10⟩ := by
    refine ⟨fun o ho hid => ?_, fun pl hpl => ?_⟩
    · simp only [gBoth, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> rfl
    · simp only [gBoth, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at hpl
      rcases hpl with rfl | rfl <;> simp [nsAlice, nsBob]
  refine ⟨?_, ?_, ?_⟩
  · exact (applyAction_target_self_error gBoth ⟨0⟩ nsCounterspellObj eCounter (.card ⟨10⟩)
      rfl (mkNsGame_stillInGame_zero ..) (mkNsGame_decidesFor_self ..) rfl hawait10 rfl hiso10
      (by rw [hspec10]; rfl) hse10 (by rw [hspec10]; rfl) rfl
      (by unfold announcedTargetBounds; rw [hspec10]; decide)
      (by unfold announcedTargetBounds; rw [hspec10]; decide)
      (Or.inl rfl)).1
  · change Target.card ⟨11⟩ ∈ gBoth.legalProposedTargets ⟨0⟩ nsCounterspellObj
    unfold legalProposedTargets
    rw [show nsCounterspellObj.id = ⟨10⟩ from rfl, hse10, hspec10]
    have hcur0 : gBoth.currentTargetSlot nsCounterspellObj = 0 := by
      unfold currentTargetSlot; rw [show nsCounterspellObj.id = ⟨10⟩ from rfl, hse10]; rfl
    rw [hcur0]
    have hcsEmpty : nsStackSpellSpec.constraintPosGroups = #[] :=
      single_slot_constraintPosGroups_ns nsStackSpellSlot rfl
    have hsingle : nsStackSpellSpec.isSingleSlot = true := rfl
    have hslot0 : nsStackSpellSpec.slotAtPos 0 = nsStackSpellSlot :=
      single_slot_slotAtPos_zero_ns nsStackSpellSlot (by decide)
    have hnotGt : ¬(nsStackSpellSlot.minCount > 1) := by decide
    have hbc10 : gBoth.baseCard nsCounterspellObj = nsCounterspellCard :=
      baseCard_clean_stack_ns gBoth nsCounterspellObj rfl rfl rfl
    have hinst10 : nsCounterspellCard.types.contains .instant = true := by
      simp [nsCounterspellCard]; rfl
    have hpropEq : gBoth.proposedSpell = some propCounter := rfl
    rw [hpropEq]
    have hanyEmpty0 : ∀ {α : Type} (f : α → Bool), (#[] : Array α).any f 0 0 = false :=
      fun _ => by simp
    simp only [eCounter, propCounter, hcsEmpty, hsingle, hslot0, hnotGt,
      decide_false, Bool.false_and, Bool.false_eq_true, bne_self_eq_false, ↓reduceIte,
      Array.isEmpty_empty, Array.size_empty, hanyEmpty0, nsCounterspellObj, zone_beq_stack_self_ns,
      Option.orElse_none]
    have hpropCond : (ProposalKind.spell == ProposalKind.spell &&
        ({ raw := 10 } : ObjectId) == { raw := 10 } &&
        !false &&
        !Option.any (fun pm : PlayPermission => pm.ignoreTiming || pm.asFlash) none) = true := rfl
    rw [hpropCond]
    have hiteT : ∀ {α : Type} (a b : α), (if true = true then a else b) = a := fun _ _ => rfl
    rw [hiteT]
    have hmemLegal : ∀ (legal : Array Target), Target.card ⟨11⟩ ∈ legal →
        ∀ (m : Option ObjectPred) (a b : Bool) (c : ObjectPred → Array Target),
        Target.card ⟨11⟩ ∈ (match m with
          | none => legal
          | some tp => if (a || (nsCounterspellCard.types.contains .instant || b)) = true then legal else c tp) := by
      intro legal hleg m a b c
      cases m with
      | none => exact hleg
      | some _ =>
        dsimp only
        rw [hinst10, show (a || (true || b)) = true by simp, hiteT]
        exact hleg
    have hbc10' : gBoth.baseCard ({ id := { raw := 10 }, printed := nsCounterspellCard, owner := { idx := 0 }, controller := some { idx := 0 }, zone := Zone.stack } : GameObject) = nsCounterspellCard := hbc10
    rw [hbc10']
    apply hmemLegal
    apply Array.mem_filter.mpr
    refine ⟨?_, by simp⟩
    unfold legalTargetsForSlot effectiveSlotDomain legalTargetsForDomain
    dsimp only [nsStackSpellSlot, Option.orElse, Option.bind]
    exact legalTargetsForDomainLeaf_object_stack_mem_other gBoth ⟨0⟩ .anyObject (some ⟨10⟩) ⟨10⟩ _
      eBolt nsBoltObj (by simp [gBoth, mkNsGame]) hfind11 rfl (by decide)
      (evalObjectPred_anyObject_ns gBoth _ (.live nsBoltObj))
  · have hfind12 : gModalOnly.findObject? ⟨12⟩ = some nsModalCounterObj := by
      simp [findObject?, findObjectIdx?, gModalOnly, mkNsGame, Array.findIdx?, Array.findIdx?.loop,
        nsModalCounterObj, objectId_beq_iff_ns]
    have hbc12 : gModalOnly.baseCard nsModalCounterObj = nsModalCounterCard :=
      baseCard_clean_stack_ns gModalOnly nsModalCounterObj rfl rfl rfl
    have htc12 : gModalOnly.evalLayer3 nsModalCounterObj = #[] :=
      evalLayer3_clean_ns gModalOnly nsModalCounterObj rfl
    have hmodes12 : gModalOnly.evalSpellModes ⟨0⟩ nsModalCounterObj = nsModalCounterSpec.modes := by
      have hm : nsModalCounterCard.modes = nsModalCounterSpec.modes := by
        unfold CardDef.modes CardDef.modalSpec?
        rw [nsModalCounterCard_spellEffect_ns]; rfl
      have hexp0 : gModalOnly.expandEachOpponentEffect ⟨0⟩ nsCounterspellEffect (some ⟨12⟩) (some ⟨12⟩) = nsCounterspellEffect :=
        expandEachOpponentEffect_static_ns gModalOnly ⟨0⟩ nsCounterspellEffect (some ⟨12⟩) (some ⟨12⟩)
          (by simp [nsCounterspellEffect, nsStackSpellSpec, nsStackSpellSlot])
      have hexp1 : gModalOnly.expandEachOpponentEffect ⟨0⟩ { body := .noop } (some ⟨12⟩) (some ⟨12⟩) = { body := .noop } :=
        expandEachOpponentEffect_static_ns gModalOnly ⟨0⟩ { body := .noop } (some ⟨12⟩) (some ⟨12⟩)
          (by simp [TargetSpec.none])
      unfold evalSpellModes
      rw [hbc12, htc12]
      dsimp only
      rw [hm]
      dsimp only [nsModalCounterObj, nsModalCounterSpec]
      simp only [Array.isEmpty_empty, ↓reduceIte, zone_beq_stack_self_ns, Option.orElse_none]
      have hmap : (#[nsCounterspellEffect, { body := .noop }] : Array Effect).map
          (fun e => gModalOnly.expandEachOpponentEffect ⟨0⟩ e (some ⟨12⟩) (some ⟨12⟩)) =
          #[nsCounterspellEffect, { body := .noop }] := by
        simp [hexp0, hexp1]
      exact hmap
    have hpay12 : gModalOnly.sourceStillPayable propModal = true := rfl
    have hmod12 : nsModalCounterCard.isModal = true := by
      unfold CardDef.isModal CardDef.modalSpec?
      rw [nsModalCounterCard_spellEffect_ns]; rfl
    have hnoZero12 : nsCounterspellEffect.allowsZeroTargets = false := by
      simp [Effect.allowsZeroTargets, TargetSpec.allowsZero, TargetSlot.allowsZero,
        CountRange.allowsZero, CountRange.minCount, nsCounterspellEffect, nsStackSpellSpec, nsStackSpellSlot]
    exact announceMode_spell_self_only_error gModalOnly ⟨0⟩ 0 propModal nsModalCounterObj
      nsCounterspellEffect nsStackSpellSlot rfl rfl rfl hfind12 rfl
      (by rw [hbc12]; exact hmod12) (by rw [hmodes12]; rfl) hpay12
      rfl rfl rfl (by unfold TargetDomain.IsStackOnly; intro zk hzk; simpa [nsStackSpellSlot] using hzk)
      rfl rfl rfl rfl rfl (by decide) (by decide) hnoZero12
      (fun se hse => by
        simp only [gModalOnly, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at hse
        rw [hse]; rfl)

/-- Concrete Witness 2 (CR 115.5 activated ability + same-source contrast):
With two activated abilities `⟨20⟩` and `⟨21⟩` from the *same* source permanent
`⟨1⟩` on the stack, `⟨20⟩` cannot target itself via `Game.applyAction`, while
`Target.card ⟨21⟩` *is* in `legalProposedTargets`. -/
theorem concrete_activated_ability_no_self_target_witness :
    let e1 : StackEntry := { objectId := ⟨20⟩, controller := ⟨0⟩, targets := #[] }
    let e2 : StackEntry := { objectId := ⟨21⟩, controller := ⟨1⟩, targets := #[], targetsAnnounced := true }
    let prop1 : ProposedSpell :=
      { caster := ⟨0⟩, cost := ManaCost.empty, spellId := ⟨20⟩, sourceId := some ⟨1⟩,
        original := nsSourcePerm, kind := .activatedAbility }
    let g := mkNsGame #[nsSourcePerm, nsActivatedAbObj1, nsActivatedAbObj2] #[e2, e1]
      (.chooseTargets ⟨0⟩) (some prop1)
    g.applyAction ⟨0⟩ (.target (.card ⟨20⟩)) = .error "Illegal target (CR 601.2c)" ∧
    Target.card ⟨21⟩ ∈ g.legalProposedTargets ⟨0⟩ nsActivatedAbObj1 := by
  let e1 : StackEntry := { objectId := ⟨20⟩, controller := ⟨0⟩, targets := #[] }
  let e2 : StackEntry := { objectId := ⟨21⟩, controller := ⟨1⟩, targets := #[], targetsAnnounced := true }
  let prop1 : ProposedSpell :=
    { caster := ⟨0⟩, cost := ManaCost.empty, spellId := ⟨20⟩, sourceId := some ⟨1⟩,
      original := nsSourcePerm, kind := .activatedAbility }
  let g := mkNsGame #[nsSourcePerm, nsActivatedAbObj1, nsActivatedAbObj2] #[e2, e1]
    (.chooseTargets ⟨0⟩) (some prop1)
  have hfind20 : g.findObject? ⟨20⟩ = some nsActivatedAbObj1 := by
    simp [findObject?, findObjectIdx?, g, mkNsGame, Array.findIdx?, Array.findIdx?.loop,
      nsSourcePerm, nsActivatedAbObj1, nsActivatedAbObj2, objectId_beq_iff_ns]
  have hfind21 : g.findObject? ⟨21⟩ = some nsActivatedAbObj2 := by
    simp [findObject?, findObjectIdx?, g, mkNsGame, Array.findIdx?, Array.findIdx?.loop,
      nsSourcePerm, nsActivatedAbObj1, nsActivatedAbObj2, objectId_beq_iff_ns]
  have hfind1 : g.findObject? ⟨1⟩ = some nsSourcePerm := by
    simp [findObject?, findObjectIdx?, g, mkNsGame, Array.findIdx?, Array.findIdx?.loop,
      nsSourcePerm, nsActivatedAbObj1, nsActivatedAbObj2, objectId_beq_iff_ns]
  have hse20 : g.stackEntry? ⟨20⟩ = some e1 := by
    simp [stackEntry?, g, mkNsGame, e1, e2, objectId_beq_iff_ns]
  have hspec20 : g.targetSpecOf nsActivatedAbObj1 = nsActivatedAbilitySpec := by
    have hnoX20 : g.chosenXOf? ⟨20⟩ = none :=
      chosenXOf?_none_ns g ⟨20⟩ (by rw [hfind20]; rfl) rfl
    have hnoX1 : g.chosenXOf? ⟨1⟩ = none :=
      chosenXOf?_none_ns g ⟨1⟩ (by rw [hfind1]; rfl) rfl
    have hnoM1 : g.monstrosityXOf? ⟨1⟩ = none :=
      monstrosityXOf?_none_bf_ns g ⟨1⟩ nsSourcePerm hfind1 rfl rfl
    unfold targetSpecOf
    have hpropEq : g.proposedSpell = some prop1 := rfl
    rw [hpropEq]
    dsimp only [nsActivatedAbObj1, prop1, nsStifleActivatedEffect]
    simp only [objectId_beq_self_ns, ↓reduceIte, Option.getD_none]
    exact resolveObjTargetSpec_static_ns g nsActivatedAbObj1 nsActivatedAbilitySlot rfl rfl rfl rfl
      hnoX20 rfl (by simp [nsActivatedAbObj1, hnoM1, hnoX1])
  have hawait20 : g.objectAwaitingTargets = some nsActivatedAbObj1 := by
    unfold objectAwaitingTargets
    have hpr : g.proposedSpell = some prop1 := rfl
    rw [hpr, Option.bind_some]
    change (match g.findObject? ⟨20⟩ with | some o => some o | none => _) = some nsActivatedAbObj1
    rw [hfind20]
  have hiso20 : g.StackSelfZoneIsolated ⟨20⟩ := by
    refine ⟨fun o ho hid => ?_, fun pl hpl => ?_⟩
    · simp only [g, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · cases hid
      · rfl
      · cases hid
    · simp only [g, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at hpl
      rcases hpl with rfl | rfl <;> simp [nsAlice, nsBob]
  refine ⟨?_, ?_⟩
  · exact (applyAction_target_self_error g ⟨0⟩ nsActivatedAbObj1 e1 (.card ⟨20⟩)
      rfl (mkNsGame_stillInGame_zero ..) (mkNsGame_decidesFor_self ..) rfl hawait20 rfl hiso20
      (by rw [hspec20]; rfl) hse20 (by rw [hspec20]; rfl) rfl
      (by unfold announcedTargetBounds; rw [hspec20]; decide)
      (by unfold announcedTargetBounds; rw [hspec20]; decide)
      (Or.inl rfl)).1
  · change Target.card ⟨21⟩ ∈ g.legalProposedTargets ⟨0⟩ nsActivatedAbObj1
    unfold legalProposedTargets
    rw [show nsActivatedAbObj1.id = ⟨20⟩ from rfl, hse20, hspec20]
    have hcur0 : g.currentTargetSlot nsActivatedAbObj1 = 0 := by
      unfold currentTargetSlot; rw [show nsActivatedAbObj1.id = ⟨20⟩ from rfl, hse20]; rfl
    rw [hcur0]
    have hpropEq : g.proposedSpell = some prop1 := rfl
    rw [hpropEq]
    have hcsEmpty : nsActivatedAbilitySpec.constraintPosGroups = #[] :=
      single_slot_constraintPosGroups_ns nsActivatedAbilitySlot rfl
    have hsingle : nsActivatedAbilitySpec.isSingleSlot = true := rfl
    have hslot0 : nsActivatedAbilitySpec.slotAtPos 0 = nsActivatedAbilitySlot :=
      single_slot_slotAtPos_zero_ns nsActivatedAbilitySlot (by decide)
    have hnotGt : ¬(nsActivatedAbilitySlot.minCount > 1) := by decide
    have hnotSpell : (ProposalKind.activatedAbility == ProposalKind.spell) = false := rfl
    have hanyEmpty0 : ∀ {α : Type} (f : α → Bool), (#[] : Array α).any f 0 0 = false :=
      fun _ => by simp
    simp only [e1, prop1, hcsEmpty, hsingle, hslot0, hnotGt, hnotSpell,
      decide_false, Bool.false_and, Bool.false_eq_true, bne_self_eq_false, ↓reduceIte,
      Array.isEmpty_empty, Array.size_empty, hanyEmpty0, nsActivatedAbObj1, zone_beq_stack_self_ns,
      Option.orElse_some]
    apply Array.mem_filter.mpr
    refine ⟨?_, by simp⟩
    unfold legalTargetsForSlot effectiveSlotDomain legalTargetsForDomain
    dsimp only [nsActivatedAbilitySlot, Option.orElse, Option.bind]
    have hsrc1 : nsActivatedAbObj2.sourceId.bind g.damageSourceById? = some nsSourcePerm := by
      dsimp only [nsActivatedAbObj2, Option.bind]
      unfold damageSourceById? findLiveSourceObject?
      rw [hfind1]; rfl
    have hctrl21 : ∀ (env : EvalEnv), EvalExpr.boardState g env = g →
        (g.controllerOf nsActivatedAbObj2).any
          (EvalExpr.matchesPlayerFilter g env nsAnyPlayerFilter) = true := by
      intro env hboard
      have hco : g.controllerOf nsActivatedAbObj2 = some ⟨1⟩ := by
        have hls : g.layerSummary = {} := rfl
        have hsb : (Zone.stack == Zone.battlefield) = false := rfl
        have hsc : (Zone.stack == Zone.command) = false := rfl
        have hnb : (Zone.stack != Zone.battlefield) = true := rfl
        unfold controllerOf effectiveController? effectiveControllerWithApplied initialControllerOf
        simp only [nsActivatedAbObj2, hls, GameObject.isOnBattlefield, hsb, hsc, hnb,
          Bool.false_and, Bool.not_false, Bool.and_self, Bool.or_true, Bool.false_eq_true,
          ↓reduceIte]
      rw [hco]
      dsimp only [Option.any]
      unfold EvalExpr.matchesPlayerFilter EvalExpr.matchesPlayerFilterWith
      rw [show EvalExpr.defaultEvalFuel = 4095 + 1 from rfl]
      unfold EvalExpr.matchesPlayerFilterFuel
      rw [hboard]
      dsimp only [nsAnyPlayerFilter]
      have hstill1 : g.stillInGame ⟨1⟩ = true := rfl
      have hrel : EvalExpr.matchesPlayerRelation g env .anyPlayer ⟨1⟩ false = true := by
        unfold EvalExpr.matchesPlayerRelation; exact hstill1
      have hpred : EvalExpr.evalPlayerPredFuel EvalExpr.fullOps g env ⟨1⟩ .any false 4095 = true := by
        rw [show (4095 : Nat) = 4094 + 1 from rfl]
        unfold EvalExpr.evalPlayerPredFuel
        dsimp only
        rw [hboard, hstill1]
        rfl
      rw [hstill1, hrel, hpred]
      rfl
    exact legalTargetsForDomainLeaf_stackAbility_mem_other g ⟨0⟩ nsAnyPlayerFilter .activated
      (some ⟨1⟩) ⟨20⟩ _ e2 nsActivatedAbObj2 nsSourcePerm (by simp [g, mkNsGame]) hfind21 rfl
      (by decide) hsrc1 rfl (hctrl21 _ (by unfold EvalExpr.boardState targetingTriggerEnv; rfl))

/-- Concrete Witness 3 (CR 115.5 triggered ability & modal trigger):
1. A triggered ability `⟨30⟩` targeting a triggered ability on the stack cannot
   target itself via `Game.applyAction`.
2. When `⟨30⟩` is the only object on the stack, `triggerModeChoosable` returns
   `false` for `nsStifleTriggeredEffect`. -/
theorem concrete_triggered_ability_no_self_target_witness :
    let eTrg : StackEntry := { objectId := ⟨30⟩, controller := ⟨0⟩, targets := #[] }
    let g := mkNsGame #[nsSourcePerm, nsTriggeredAbObj] #[eTrg] (.chooseTargets ⟨0⟩)
    g.applyAction ⟨0⟩ (.target (.card ⟨30⟩)) = .error "Illegal target (CR 601.2c)" ∧
    g.triggerModeChoosable ⟨0⟩ nsTriggeredAbObj nsStifleTriggeredEffect = false := by
  let eTrg : StackEntry := { objectId := ⟨30⟩, controller := ⟨0⟩, targets := #[] }
  let g := mkNsGame #[nsSourcePerm, nsTriggeredAbObj] #[eTrg] (.chooseTargets ⟨0⟩)
  have hfind30 : g.findObject? ⟨30⟩ = some nsTriggeredAbObj := by
    simp [findObject?, findObjectIdx?, g, mkNsGame, Array.findIdx?, Array.findIdx?.loop,
      nsSourcePerm, nsTriggeredAbObj, objectId_beq_iff_ns]
  have hfind1 : g.findObject? ⟨1⟩ = some nsSourcePerm := by
    simp [findObject?, findObjectIdx?, g, mkNsGame, Array.findIdx?, Array.findIdx?.loop,
      nsSourcePerm, nsTriggeredAbObj, objectId_beq_iff_ns]
  have hse30 : g.stackEntry? ⟨30⟩ = some eTrg := by
    simp [stackEntry?, g, mkNsGame, eTrg, objectId_beq_iff_ns]
  have hspec30 : g.targetSpecOf nsTriggeredAbObj = nsTriggeredAbilitySpec := by
    have hnoX30 : g.chosenXOf? ⟨30⟩ = none :=
      chosenXOf?_none_ns g ⟨30⟩ (by rw [hfind30]; rfl) rfl
    have hnoX1 : g.chosenXOf? ⟨1⟩ = none :=
      chosenXOf?_none_ns g ⟨1⟩ (by rw [hfind1]; rfl) rfl
    have hnoM1 : g.monstrosityXOf? ⟨1⟩ = none :=
      monstrosityXOf?_none_bf_ns g ⟨1⟩ nsSourcePerm hfind1 rfl rfl
    unfold targetSpecOf
    have hpropNone : g.proposedSpell = none := rfl
    rw [hpropNone]
    dsimp only [nsTriggeredAbObj, nsStifleTriggeredEffect]
    exact resolveObjTargetSpec_static_ns g nsTriggeredAbObj nsTriggeredAbilitySlot rfl rfl rfl rfl
      hnoX30 rfl (by simp [nsTriggeredAbObj, hnoM1, hnoX1])
  have hawait30 : g.objectAwaitingTargets = some nsTriggeredAbObj := by
    have htrig : g.triggerNeedingTargets = some eTrg := by
      unfold triggerNeedingTargets
      have hstk : g.stack = #[eTrg] := rfl
      rw [hstk, ← Array.find?_toList]
      change ([eTrg] : List StackEntry).find? (fun e => _) = some eTrg
      simp only [List.find?_cons, show eTrg.objectId = ⟨30⟩ from rfl, hfind30]
      simp [nsTriggeredAbObj, nsStifleTriggeredEffect, nsTriggeredAbilitySpec,
        nsTriggeredAbilitySlot, eTrg, Effect.dividedDamage?, TargetSpec.dividedDamage?,
        TargetSpec.divisionInfo?, TargetSpec.maxTargetCount, TargetSpec.allowsZero,
        TargetSpec.isEmpty, TargetSlot.allowsZero, TargetSlot.maxCount, TargetSlot.width,
        CountRange.allowsZero, CountRange.minCount, CountRange.maxCount, CountRange.maxCount?,
        TargetSpec.totalPositions, Effect.requiresTarget]
    unfold objectAwaitingTargets
    have hpropNone : g.proposedSpell = none := rfl
    rw [hpropNone, Option.bind_none, htrig]
    exact hfind30
  have hiso30 : g.StackSelfZoneIsolated ⟨30⟩ := by
    refine ⟨fun o ho hid => ?_, fun pl hpl => ?_⟩
    · simp only [g, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · cases hid
      · rfl
    · simp only [g, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at hpl
      rcases hpl with rfl | rfl <;> simp [nsAlice, nsBob]
  have hnoZero30 : nsStifleTriggeredEffect.allowsZeroTargets = false := by
    simp [Effect.allowsZeroTargets, TargetSpec.allowsZero, TargetSlot.allowsZero,
      CountRange.allowsZero, CountRange.minCount, nsStifleTriggeredEffect,
      nsTriggeredAbilitySpec, nsTriggeredAbilitySlot]
  refine ⟨?_, ?_⟩
  · exact (applyAction_target_self_error g ⟨0⟩ nsTriggeredAbObj eTrg (.card ⟨30⟩)
      rfl (mkNsGame_stillInGame_zero ..) (mkNsGame_decidesFor_self ..) rfl hawait30 rfl hiso30
      (by rw [hspec30]; rfl) hse30 (by rw [hspec30]; rfl) rfl
      (by unfold announcedTargetBounds; rw [hspec30]; decide)
      (by unfold announcedTargetBounds; rw [hspec30]; decide)
      (Or.inl rfl)).1
  · exact triggerModeChoosable_single_stackOnly_false_of_only_self g ⟨0⟩ nsTriggeredAbObj
      nsStifleTriggeredEffect nsTriggeredAbilitySlot rfl rfl rfl rfl
      (by unfold TargetDomain.IsStackOnly; trivial) rfl rfl rfl rfl rfl
      (by decide) (by decide) hnoZero30
      (fun se hse => by
        simp only [g, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at hse
        rw [hse]; rfl)

/-- Concrete Witness 4 (CR 115.5 + 115.7 retargeting — *Redirect* /
*Deflecting Swat* scenario):
With Counterspell (`⟨10⟩`) targeting Lightning Bolt (`⟨11⟩`) as the only two
spells on the stack:
1. `hasAlternateLegalTargetForSlot` returns `false` (Counterspell itself is not
   an alternate legal target).
2. Strict retargeting via `Game.applyAction ⟨0⟩ (.choosePermanents #[⟨10⟩])` is
   rejected with `"Illegal target (CR 601.2c)"`.
3. Lenient retargeting via `retargetStackObjectAtSlot ... false (.objects #[⟨10⟩])`
   preserves `#[.card ⟨11⟩]` unchanged. -/
theorem concrete_retarget_no_self_target_witness :
    let eBolt : StackEntry := { objectId := ⟨11⟩, controller := ⟨1⟩, targets := #[.player ⟨0⟩] }
    let eCounter : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.card ⟨11⟩] }
    let gStrict := mkNsGame #[nsCounterspellObj, nsBoltObj] #[eBolt, eCounter]
      (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 0 #[] true true))
    hasAlternateLegalTargetForSlot gStrict ⟨10⟩ 0 #[] = false ∧
    gStrict.applyAction ⟨0⟩ (.choosePermanents #[⟨10⟩]) = .error "Illegal target (CR 601.2c)" ∧
    retargetStackObjectAtSlot gStrict ⟨0⟩ #[⟨10⟩] 0 #[] false (.objects #[⟨10⟩]) false =
      .ok (advanceRetarget (gStrict.logMsg "That target stays unchanged") ⟨0⟩ #[⟨10⟩] 0 1 #[.card ⟨11⟩] false false) := by
  let eBolt : StackEntry := { objectId := ⟨11⟩, controller := ⟨1⟩, targets := #[.player ⟨0⟩] }
  let eCounter : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.card ⟨11⟩] }
  let gStrict := mkNsGame #[nsCounterspellObj, nsBoltObj] #[eBolt, eCounter]
    (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨10⟩] 0 #[] true true))
  have hfind10 : gStrict.findObject? ⟨10⟩ = some nsCounterspellObj := by
    simp [findObject?, findObjectIdx?, gStrict, mkNsGame, Array.findIdx?, Array.findIdx?.loop,
      nsCounterspellObj, nsBoltObj, objectId_beq_iff_ns]
  have hse10 : gStrict.stackEntry? ⟨10⟩ = some eCounter := by
    simp [stackEntry?, gStrict, mkNsGame, eBolt, eCounter, objectId_beq_iff_ns]
  have hspec10 : gStrict.targetSpecOf nsCounterspellObj = nsStackSpellSpec :=
    nsCounterspell_targetSpecOf gStrict eCounter rfl
      (by unfold wasKicked; simp [gStrict, mkNsGame, GameEvent.wasKicked, GameEvent.timesKicked])
      rfl rfl hse10 rfl rfl hfind10
  have hiso10 : gStrict.StackSelfZoneIsolated ⟨10⟩ := by
    refine ⟨fun o ho hid => ?_, fun pl hpl => ?_⟩
    · simp only [gStrict, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> rfl
    · simp only [gStrict, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at hpl
      rcases hpl with rfl | rfl <;> simp [nsAlice, nsBob]
  refine ⟨?_, ?_, ?_⟩
  · exact hasAlternateLegalTargetForSlot_ignores_self gStrict ⟨10⟩ ⟨11⟩ 0 #[]
      nsCounterspellObj eCounter nsStackSpellSlot hfind10 hse10 rfl hiso10 (by decide) rfl
      (by rw [hspec10]; exact single_slot_slotAtPos_zero_ns nsStackSpellSlot (by decide)) rfl
      (by unfold TargetDomain.IsStackOnly; intro zk hzk; simpa [nsStackSpellSlot] using hzk)
      (fun se hse => by
        simp only [gStrict, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at hse
        rcases hse with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)
  · exact (applyAction_retarget_self_strict_error gStrict ⟨0⟩ #[⟨10⟩] ⟨10⟩ 0 #[] true
      nsCounterspellObj eCounter rfl (mkNsGame_stillInGame_zero ..) (mkNsGame_decidesFor_self ..)
      rfl rfl hfind10 hse10 rfl hiso10 (by decide)).2
  · exact retargetStackObjectAtSlot_self_lenient_unchanged gStrict ⟨0⟩ #[⟨10⟩] ⟨10⟩ 0 #[] false
      nsCounterspellObj eCounter rfl hfind10 hse10 rfl hiso10 (by decide)

/-- Concrete Witness 5 (CR 115.5 + 707.10 copy-vs-original contrast):
With Counterspell (`⟨10⟩`) and its copy (`⟨100⟩`) on the stack, trying to
retarget the copy onto *itself* via `Game.applyAction ⟨0⟩ (.choosePermanents #[⟨100⟩])`
is rejected with `"Illegal target (CR 601.2c)"`, whereas the original
Counterspell (`Target.card ⟨10⟩`) *is* a legal target for the copy. -/
theorem concrete_copy_vs_original_witness :
    let eOrig : StackEntry := { objectId := ⟨10⟩, controller := ⟨1⟩, targets := #[.card ⟨11⟩] }
    let eCopy : StackEntry := { objectId := ⟨100⟩, controller := ⟨0⟩, targets := #[.card ⟨11⟩] }
    let g := mkNsGame #[nsCounterspellObj, nsCopyCounterObj] #[eOrig, eCopy]
      (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨100⟩] 0 #[] true false))
    g.applyAction ⟨0⟩ (.choosePermanents #[⟨100⟩]) = .error "Illegal target (CR 601.2c)" ∧
    Target.card ⟨10⟩ ∈ g.legalTargetsForDomain ⟨0⟩ nsStackSpellSlot.domain (some ⟨100⟩) (some ⟨100⟩) := by
  let eOrig : StackEntry := { objectId := ⟨10⟩, controller := ⟨1⟩, targets := #[.card ⟨11⟩] }
  let eCopy : StackEntry := { objectId := ⟨100⟩, controller := ⟨0⟩, targets := #[.card ⟨11⟩] }
  let g := mkNsGame #[nsCounterspellObj, nsCopyCounterObj] #[eOrig, eCopy]
    (.resolutionChoice ⟨0⟩ (.retargetStackObjects #[⟨100⟩] 0 #[] true false))
  have hfind10 : g.findObject? ⟨10⟩ = some nsCounterspellObj := by
    simp [findObject?, findObjectIdx?, g, mkNsGame, Array.findIdx?, Array.findIdx?.loop,
      nsCounterspellObj, nsCopyCounterObj, objectId_beq_iff_ns]
  have hfind100 : g.findObject? ⟨100⟩ = some nsCopyCounterObj := by
    simp [findObject?, findObjectIdx?, g, mkNsGame, Array.findIdx?, Array.findIdx?.loop,
      nsCounterspellObj, nsCopyCounterObj, objectId_beq_iff_ns]
  have hse100 : g.stackEntry? ⟨100⟩ = some eCopy := by
    simp [stackEntry?, g, mkNsGame, eOrig, eCopy, objectId_beq_iff_ns]
  have hiso100 : g.StackSelfZoneIsolated ⟨100⟩ := by
    refine ⟨fun o ho hid => ?_, fun pl hpl => ?_⟩
    · simp only [g, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> rfl
    · simp only [g, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at hpl
      rcases hpl with rfl | rfl <;> simp [nsAlice, nsBob]
  refine ⟨?_, ?_⟩
  · exact (applyAction_retarget_self_strict_error g ⟨0⟩ #[⟨100⟩] ⟨100⟩ 0 #[] false
      nsCopyCounterObj eCopy rfl (mkNsGame_stillInGame_zero ..) (mkNsGame_decidesFor_self ..)
      rfl rfl hfind100 hse100 rfl hiso100 (by decide)).2
  · exact (copy_cannot_target_self_can_target_original g ⟨0⟩ .anyObject ⟨100⟩ eOrig
      nsCounterspellObj (by simp [g, mkNsGame]) hfind10 rfl (by decide)
      (fun env => evalObjectPred_anyObject_ns g env (.live nsCounterspellObj))).2

/-- Concrete Witness 6 (CR 115.5 + 608.2b resolution recheck):
If a resolving stack spell (`⟨10⟩`) or activated ability (`⟨20⟩`) has itself as
its sole target, `targetsAllIllegalForSpec`, `abilityTargetsAllIllegal`, and
`sequenceAllTargetsIllegal` all return `true`, and `buildLegalTargetSlots`
classifies `Target.card ⟨10⟩` into `illegals`. -/
theorem concrete_resolution_recheck_self_illegal_witness :
    let eCounter : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.card ⟨10⟩] }
    let eAct : StackEntry := { objectId := ⟨20⟩, controller := ⟨0⟩, targets := #[.card ⟨20⟩] }
    let gSpell := mkNsGame #[nsCounterspellObj] #[eCounter] .none none (some ⟨10⟩) none
    let gAb := mkNsGame #[nsSourcePerm, nsActivatedAbObj1] #[eAct] .none none none (some ⟨20⟩)
    gSpell.targetsAllIllegalForSpec ⟨0⟩ nsStackSpellSpec #[.card ⟨10⟩] #[] (some ⟨10⟩) (some ⟨10⟩) = true ∧
    gSpell.sequenceAllTargetsIllegal ⟨0⟩ nsCounterspellEffect #[.card ⟨10⟩] (some ⟨10⟩) = true ∧
    gSpell.buildLegalTargetSlots ⟨0⟩ nsStackSpellSpec #[.card ⟨10⟩] (some ⟨10⟩) #[] = (#[#[]], #[.card ⟨10⟩]) ∧
    gAb.abilityTargetsAllIllegal ⟨0⟩ nsActivatedAbObj1 (some nsStifleActivatedEffect) none #[.card ⟨20⟩] #[] = true := by
  let eCounter : StackEntry := { objectId := ⟨10⟩, controller := ⟨0⟩, targets := #[.card ⟨10⟩] }
  let eAct : StackEntry := { objectId := ⟨20⟩, controller := ⟨0⟩, targets := #[.card ⟨20⟩] }
  let gSpell := mkNsGame #[nsCounterspellObj] #[eCounter] .none none (some ⟨10⟩) none
  let gAb := mkNsGame #[nsSourcePerm, nsActivatedAbObj1] #[eAct] .none none none (some ⟨20⟩)
  have hiso10 : gSpell.StackSelfZoneIsolated ⟨10⟩ := by
    refine ⟨fun o ho hid => ?_, fun pl hpl => ?_⟩
    · simp only [gSpell, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at ho
      rw [ho]; rfl
    · simp only [gSpell, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at hpl
      rcases hpl with rfl | rfl <;> simp [nsAlice, nsBob]
  have hiso20 : gAb.StackSelfZoneIsolated ⟨20⟩ := by
    refine ⟨fun o ho hid => ?_, fun pl hpl => ?_⟩
    · simp only [gAb, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · cases hid
      · rfl
    · simp only [gAb, mkNsGame, Array.mem_toList_iff.symm, List.mem_cons, List.not_mem_nil, or_false] at hpl
      rcases hpl with rfl | rfl <;> simp [nsAlice, nsBob]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact targetsAllIllegalForSpec_self_true gSpell ⟨0⟩ nsStackSpellSpec #[.card ⟨10⟩] #[]
      (some ⟨10⟩) (some ⟨10⟩) ⟨10⟩ rfl rfl
      (SelfStackIdResolvesTo.of_explicit gSpell (some ⟨10⟩) ⟨10⟩) hiso10
      (fun t ht => Or.inl (by simpa using ht))
  · exact sequenceAllTargetsIllegal_self_true gSpell ⟨0⟩ nsCounterspellEffect #[.card ⟨10⟩]
      (some ⟨10⟩) ⟨10⟩ rfl rfl rfl rfl hiso10 (fun t ht => Or.inl (by simpa using ht))
  · exact buildLegalTargetSlots_singleton_self_illegal gSpell ⟨0⟩ nsStackSpellSlot (.card ⟨10⟩)
      (some ⟨10⟩) ⟨10⟩ rfl rfl rfl hiso10 (Or.inl rfl)
  · exact abilityTargetsAllIllegal_self_true gAb ⟨0⟩ nsActivatedAbObj1 (some nsStifleActivatedEffect)
      none #[.card ⟨20⟩] #[] rfl hiso20 rfl rfl (fun t ht => Or.inl (by simpa [nsActivatedAbObj1] using ht))

end ConcreteWitnesses

end Game
end Mtg.Engine
