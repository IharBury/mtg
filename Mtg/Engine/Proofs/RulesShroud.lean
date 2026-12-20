import Mtg.Engine.Game.SpellTargets
import Mtg.Engine.Game.Attachments
import Mtg.Engine.Proofs.RulesShroudLayer6

/-!
# CR 702.18 Shroud Targeting, Fizzling & Attachment Proofs (`Mtg.Engine.Proofs.RulesShroud`)

Re-exports `Mtg.Engine.Proofs.RulesShroudLayer6` (AST, redundancy, keyword counters,
zone scope, LKI, face-down masking, and CR 613.1f Layer 6 proofs) and proves permanent shroud
targeting prohibitions, target-collection & CR 608.2b fizzle contracts, and off-battlefield /
non-targeted attachment independence (`Game/SpellTargets.lean`, `Game/Attachments.lean`).

Scope note: `Mtg.Engine` models permanent-level shroud (`SimpleKeyword.shroud`, `Game.hasShroud`,
`Game.canBeTargetedBy`), whereas player-level shroud (CR 702.18a–b's `"or player"` clause) is
not modeled in `Game.playerCanBeTargetedBy`.
-/

namespace Mtg.Engine
namespace Game

private theorem objectId_beq_iff_shroud (a b : ObjectId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ ObjectId.mk r1 = ObjectId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem playerId_beq_iff_shroud (a b : PlayerId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ PlayerId.mk r1 = PlayerId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg PlayerId.mk h, fun h => PlayerId.mk.inj h⟩

private theorem target_beq_iff_shroud (a b : Target) :
    (a == b) = true ↔ a = b := by
  cases a with
  | player p1 =>
    cases b with
    | player p2 =>
      change (p1 == p2) = true ↔ Target.player p1 = Target.player p2
      rw [playerId_beq_iff_shroud]
      exact ⟨fun h => congrArg Target.player h, fun h => Target.player.inj h⟩
    | permanent _ | card _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | permanent o1 =>
    cases b with
    | permanent o2 =>
      change (o1 == o2) = true ↔ Target.permanent o1 = Target.permanent o2
      rw [objectId_beq_iff_shroud]
      exact ⟨fun h => congrArg Target.permanent h, fun h => Target.permanent.inj h⟩
    | player _ | card _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | card o1 =>
    cases b with
    | card o2 =>
      change (o1 == o2) = true ↔ Target.card o1 = Target.card o2
      rw [objectId_beq_iff_shroud]
      exact ⟨fun h => congrArg Target.card h, fun h => Target.card.inj h⟩
    | player _ | permanent _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem array_contains_target_iff_mem (ts : Array Target) (t : Target) :
    ts.contains t = true ↔ t ∈ ts := by
  rw [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨x, hx, hbeq⟩
    have hxt : t = x := (target_beq_iff_shroud t x).mp hbeq
    subst hxt
    exact hx
  · intro hmem
    exact ⟨t, hmem, (target_beq_iff_shroud t t).mpr rfl⟩

/-! ### 5. CR 702.18a / 115.1 / 702.11b / 102.3 — Direct Permanent Targeting Prohibition -/

/-- CR 702.18a / 115.1: A permanent with shroud cannot be targeted by any player (`caster`)
from any source (`sourceId`, whether `none` or `some sid`). -/
theorem canBeTargetedBy_false_of_hasShroud (g : Game) (caster : PlayerId) (o : GameObject)
    (sourceId : Option ObjectId := none)
    (hsh : g.hasShroud o = true) :
    g.canBeTargetedBy caster o sourceId = false := by
  unfold canBeTargetedBy
  simp [hsh]

/-- CR 702.18a / 115.1: Any permanent that can legally be targeted via `Game.canBeTargetedBy`
does not have shroud. -/
theorem canBeTargetedBy_true_implies_not_hasShroud (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (htgt : g.canBeTargetedBy caster o sourceId = true) :
    g.hasShroud o = false := by
  cases hsh : g.hasShroud o with
  | false => rfl
  | true =>
    rw [canBeTargetedBy_false_of_hasShroud g caster o sourceId hsh] at htgt
    exact Bool.noConfusion htgt

/-- CR 702.18a / 702.11b: Even a permanent's own controller cannot target it while it has
shroud (contrasting with Hexproof CR 702.11b, which permits targeting by the controller). -/
theorem canBeTargetedBy_false_of_hasShroud_controller (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (_hctrl : g.controlledBy o caster = true)
    (hsh : g.hasShroud o = true) :
    g.canBeTargetedBy caster o sourceId = false :=
  canBeTargetedBy_false_of_hasShroud g caster o sourceId hsh

/-- CR 702.18a / 702.11b / 102.3: Even a teammate of a permanent's controller
cannot target it while it has shroud (contrasting with Hexproof CR 702.11b / 102.3,
where teammates are not opponents). -/
theorem canBeTargetedBy_false_of_hasShroud_teammate (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (_hteam : (g.controllerOf o).any (g.areTeammates · caster) = true)
    (hsh : g.hasShroud o = true) :
    g.canBeTargetedBy caster o sourceId = false :=
  canBeTargetedBy_false_of_hasShroud g caster o sourceId hsh

/-- CR 702.18a / 115.1: Exact conjunct decomposition of `Game.canBeTargetedBy`, separating
`!g.hasShroud o` from the hexproof and protection/source-restriction conjuncts. -/
theorem canBeTargetedBy_shroud_clause_iff (g : Game) (caster : PlayerId) (o : GameObject)
    (sourceId : Option ObjectId := none) :
    g.canBeTargetedBy caster o sourceId = true ↔
      g.hasShroud o = false ∧
      let src? := g.targetingSourceObject? sourceId
      let srcBlocked :=
        match src? with
        | some src =>
          let isAb :=
            src.abilityEffect.isSome || src.triggeredAbility.isSome || src.isReflexive ||
              src.zone != .stack
          g.protectedFrom o src || g.cantBeTargetedBySource o src caster isAb
        | none => (g.effectiveKeywords o).contains (.protection .everything)
      (!g.hasHexproofFrom o src? || g.ignoresHexproofAndWard o || g.controlledBy o caster ||
        (g.controllerOf o).any (g.areTeammates · caster)) = true ∧
      srcBlocked = false := by
  unfold canBeTargetedBy
  dsimp only
  simp [Bool.and_eq_true, and_assoc]
  intro _ _
  rfl

/-- CR 702.18a / 115.1: When a permanent lacks shroud (`g.hasShroud o = false`),
`Game.canBeTargetedBy` reduces purely to the hexproof and protection/source-restriction
conjuncts. -/
theorem canBeTargetedBy_eq_of_no_shroud (g : Game) (caster : PlayerId) (o : GameObject)
    (sourceId : Option ObjectId := none)
    (hno : g.hasShroud o = false) :
    g.canBeTargetedBy caster o sourceId =
      let src? := g.targetingSourceObject? sourceId
      let srcBlocked :=
        match src? with
        | some src =>
          let isAb :=
            src.abilityEffect.isSome || src.triggeredAbility.isSome || src.isReflexive ||
              src.zone != .stack
          g.protectedFrom o src || g.cantBeTargetedBySource o src caster isAb
        | none => (g.effectiveKeywords o).contains (.protection .everything)
      (!g.hasHexproofFrom o src? || g.ignoresHexproofAndWard o || g.controlledBy o caster ||
        (g.controllerOf o).any (g.areTeammates · caster)) && !srcBlocked := by
  unfold canBeTargetedBy
  simp only [hno, Bool.not_false, Bool.true_and]
  rfl

/-! ### 6. CR 702.18a / 115.1 / 115.4 / 303.4a / 601.2c / 603.3d / 608.2b — Target Collection & Fizzling -/

private theorem findObject?_mem_objects (g : Game) (id : ObjectId) (o : GameObject)
    (h : g.findObject? id = some o) : o ∈ g.objects := by
  unfold findObject? at h
  cases hidx : g.findObjectIdx? id with
  | none =>
    simp [hidx] at h
  | some i =>
    simp only [hidx] at h
    exact Array.mem_of_getElem? h

/-- Every phased-in permanent in `g.battlefield` belongs to `g.objects`. -/
theorem battlefield_mem_objects (g : Game) {o : GameObject} (hbf : o ∈ g.battlefield) :
    o ∈ g.objects := by
  unfold battlefield at hbf
  have hz : o ∈ g.zoneObjects .battlefield := (Array.mem_filter.mp hbf).1
  unfold zoneObjects at hz
  dsimp only at hz
  split at hz
  · split at hz
    · obtain ⟨id, _, hres⟩ := Array.mem_filterMap.mp hz
      cases hfind : g.findObject? id with
      | none => simp [hfind] at hres
      | some obj =>
        simp only [hfind] at hres
        split at hres
        · simp only [Option.some.injEq] at hres
          subst hres
          exact findObject?_mem_objects g id obj hfind
        · simp at hres
    · exact (Array.mem_filter.mp hz).1
  · exact (Array.mem_filter.mp hz).1

/-- Under `DistinctObjectIds g.objects`, any battlefield permanent with the same `ObjectId` as
a given battlefield permanent `o` is equal to `o`. -/
private theorem battlefield_eq_of_distinctIds {g : Game}
    (hdist : DistinctObjectIds g.objects) {o x : GameObject}
    (ho : o ∈ g.battlefield) (hx : x ∈ g.battlefield) (hid : x.id = o.id) :
    x = o := by
  rcases Array.mem_iff_getElem.mp (battlefield_mem_objects g hx) with ⟨i, hi, rfl⟩
  rcases Array.mem_iff_getElem.mp (battlefield_mem_objects g ho) with ⟨j, hj, rfl⟩
  have hij : i = j := hdist i j hi hj hid
  subst hij
  rfl

/-- Exact membership characterization of `Game.legalPermanentTargets`. -/
theorem mem_legalPermanentTargets_iff (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId := none) (t : Target) :
    t ∈ g.legalPermanentTargets caster pred sourceId ↔
      ∃ o ∈ g.battlefield, pred o = true ∧ g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  unfold legalPermanentTargets
  rw [Array.mem_map]
  constructor
  · rintro ⟨o, hfilt, rfl⟩
    rcases Array.mem_filter.mp hfilt with ⟨hbf, hand⟩
    rcases Bool.and_eq_true_iff.mp hand with ⟨hpred, htgt⟩
    exact ⟨o, hbf, hpred, htgt, rfl⟩
  · rintro ⟨o, hbf, hpred, htgt, rfl⟩
    refine ⟨o, Array.mem_filter.mpr ⟨hbf, Bool.and_eq_true_iff.mpr ⟨hpred, htgt⟩⟩, rfl⟩

/-- CR 702.18a / 115.1: Every `Target.permanent tid` returned by `Game.legalPermanentTargets`
witnesses a battlefield permanent with `o.id = tid`, `pred o = true`, `g.hasShroud o = false`,
and `g.canBeTargetedBy caster o sourceId = true`. -/
theorem mem_legalPermanentTargets_implies_not_hasShroud (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId := none) (tid : ObjectId)
    (hmem : Target.permanent tid ∈ g.legalPermanentTargets caster pred sourceId) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ pred o = true ∧
      g.hasShroud o = false ∧ g.canBeTargetedBy caster o sourceId = true := by
  rcases (mem_legalPermanentTargets_iff g caster pred sourceId (Target.permanent tid)).mp hmem with
    ⟨o, hbf, hpred, htgt, heq⟩
  have hid : o.id = tid := (Target.permanent.inj heq).symm
  exact ⟨o, hbf, hid, hpred, canBeTargetedBy_true_implies_not_hasShroud g caster o sourceId htgt,
    htgt⟩

/-- CR 702.18a / 115.1: If every battlefield permanent with id `tid` has shroud, then
`Target.permanent tid` is not in `Game.legalPermanentTargets`. -/
theorem not_mem_legalPermanentTargets_of_hasShroud (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId := none) (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉ g.legalPermanentTargets caster pred sourceId := by
  intro hmem
  rcases mem_legalPermanentTargets_implies_not_hasShroud g caster pred sourceId tid hmem with
    ⟨o, hbf, hid, _, hno, _⟩
  rw [hsh o hbf hid] at hno
  exact Bool.noConfusion hno

/-- CR 702.18a / 115.1: Under `DistinctObjectIds g.objects`, a shrouded battlefield permanent
`o` never appears as `Target.permanent o.id` in `Game.legalPermanentTargets`. -/
theorem not_mem_legalPermanentTargets_of_distinctIds_hasShroud (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId := none)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield) (hsh : g.hasShroud o = true) :
    Target.permanent o.id ∉ g.legalPermanentTargets caster pred sourceId := by
  apply not_mem_legalPermanentTargets_of_hasShroud
  intro x hxbf hxid
  rw [battlefield_eq_of_distinctIds hdist hbf hxbf hxid]
  exact hsh

/-- Predicate satisfied by every target `t` whose permanent targets all come from
shroud-free targetable battlefield permanents. -/
private def PermanentTargetNotShroud (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (t : Target) : Prop :=
  ∀ tid, t = Target.permanent tid →
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.hasShroud o = false ∧
      g.canBeTargetedBy caster o sourceId = true

private theorem pushUniqueTarget_preserves {P : Target → Prop}
    {acc : Array Target} {t : Target}
    (hacc : ∀ x ∈ acc, P x) (ht : P t) :
    ∀ x ∈ (if acc.contains t then acc else acc.push t), P x := by
  split
  · exact hacc
  · intro x hx
    rcases Array.mem_push.mp hx with h1 | rfl
    · exact hacc x h1
    · exact ht

private theorem foldl_pushUniqueTarget_preserves {P : Target → Prop}
    (xs : List Target) (acc : Array Target)
    (hacc : ∀ x ∈ acc, P x) (hxs : ∀ x ∈ xs, P x) :
    ∀ x ∈ xs.foldl (fun a t => if a.contains t then a else a.push t) acc, P x := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons t rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (pushUniqueTarget_preserves hacc (hxs t List.mem_cons_self))
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

private theorem legalPlayerTargets_permanent_not_shroud (g : Game) (caster : PlayerId)
    (ps : Array Player) (sourceId : Option ObjectId) :
    ∀ t ∈ g.legalPlayerTargets caster ps sourceId,
      PermanentTargetNotShroud g caster sourceId t := by
  intro t ht tid hEq
  unfold legalPlayerTargets playerTargets at ht
  rcases Array.mem_map.mp ht with ⟨pl, _, hmap⟩
  rw [← hmap] at hEq
  exact nomatch hEq

private theorem legalPermanentTargets_permanent_not_shroud (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId) :
    ∀ t ∈ g.legalPermanentTargets caster pred sourceId,
      PermanentTargetNotShroud g caster sourceId t := by
  intro t ht tid hEq
  subst hEq
  rcases mem_legalPermanentTargets_implies_not_hasShroud g caster pred sourceId tid ht with
    ⟨o, hbf, hid, _, hno, htgt⟩
  exact ⟨o, hbf, hid, hno, htgt⟩

private theorem legalGraveyardCardTargets_no_permanent (g : Game) (p : PlayerId)
    (pred : GameObject → Bool) {t : Target}
    (ht : t ∈ g.legalGraveyardCardTargets p pred) (tid : ObjectId) :
    t ≠ Target.permanent tid := by
  unfold legalGraveyardCardTargets at ht
  rcases Array.mem_filterMap.mp ht with ⟨id, _, hres⟩
  cases hfind : g.findObject? id with
  | none => simp [hfind] at hres
  | some o =>
    simp only [hfind] at hres
    split at hres
    · simp only [Option.some.injEq] at hres
      subst hres
      exact Target.noConfusion
    · simp at hres

private theorem foldl_append_preserves {α : Type} {P : α → Prop}
    (xs : List α) (f : α → Array α) (acc : Array α)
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

private theorem foldl_append_preserves_gen {α β : Type} {P : β → Prop}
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

private theorem card_of_ite_some {c : Bool} {oid : ObjectId} {t : Target}
    (h : (if c then some (Target.card oid) else none) = some t) (tid : ObjectId) :
    t ≠ Target.permanent tid := by
  cases c <;> simp at h
  subst h
  exact Target.noConfusion

private theorem card_of_stackAbility_filter {c1 c2 : Bool} {opt : Option GameObject}
    {p : GameObject → Bool} {oid : ObjectId} {t : Target}
    (h : (if c1 then
            if c2 then some (Target.card oid)
            else match opt with
              | some src => if p src then some (Target.card oid) else none
              | none => none
          else none) = some t) (tid : ObjectId) :
    t ≠ Target.permanent tid := by
  cases c1 with
  | false => simp at h
  | true =>
    cases c2 with
    | true => simp at h; subst h; exact Target.noConfusion
    | false =>
      cases opt with
      | none => simp at h
      | some src =>
        cases hp : p src <;> simp [hp] at h
        subst h
        exact Target.noConfusion

private theorem array_foldl_pushUniqueTarget_zones {α : Type} {P : Target → Prop}
    (xs : Array α) (f : α → Array Target)
    (hf : ∀ x ∈ xs, ∀ t ∈ f x, P t) :
    ∀ t ∈ xs.foldl
      (fun acc x => (f x).foldl (fun a t => if a.contains t then a else a.push t) acc) #[],
      P t := by
  rw [← Array.foldl_toList]
  suffices ∀ (ls : List α) (acc : Array Target),
      (∀ y ∈ acc, P y) → (∀ x ∈ ls, ∀ t ∈ f x, P t) →
      ∀ t ∈ ls.foldl (fun acc x => (f x).foldl (fun a t => if a.contains t then a else a.push t) acc) acc,
        P t by
    exact this xs.toList #[] (fun y hy => by simp at hy)
      (fun x hx => hf x (Array.mem_toList_iff.mp hx))
  intro ls
  induction ls with
  | nil => intro acc hacc _; exact hacc
  | cons x rest ih =>
    intro acc hacc hls
    simp only [List.foldl_cons]
    apply ih
    · rw [← Array.foldl_toList]
      exact foldl_pushUniqueTarget_preserves (f x).toList acc hacc
        (fun t ht => hls x List.mem_cons_self t (Array.mem_toList_iff.mp ht))
    · exact fun y hy => hls y (List.mem_cons_of_mem _ hy)

private theorem legalTargetsForDomain_aux (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId)
    (priorTargetSlots : Array (Array Target))
    (chosenXOverride : Option Nat) :
    ∀ (n : Nat) (domain : TargetDomain), sizeOf domain ≤ n →
      ∀ t ∈ g.legalTargetsForDomain caster domain sourceId stackSelfId
          priorTargetSlots chosenXOverride,
        PermanentTargetNotShroud g caster sourceId t := by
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
          (∀ x ∈ acc, PermanentTargetNotShroud g caster sourceId x) →
          ∀ x ∈ ls.foldl (fun acc ⟨d, _⟩ =>
            (g.legalTargetsForDomain caster d sourceId stackSelfId
              priorTargetSlots chosenXOverride).foldl
              (fun a t => if a.contains t then a else a.push t) acc) acc,
            PermanentTargetNotShroud g caster sourceId x := by
        intro ls
        induction ls with
        | nil => intro acc hacc; exact hacc
        | cons hd rest ihr =>
          intro acc hacc
          rcases hd with ⟨d, hdMem⟩
          simp only [List.foldl_cons]
          apply ihr
          rw [← Array.foldl_toList]
          apply foldl_pushUniqueTarget_preserves _ acc hacc
          have hsz : sizeOf d < sizeOf (TargetDomain.anyOf ds) := by
            have h1 : sizeOf d < sizeOf ds := Array.sizeOf_lt_of_mem hdMem
            simp only [TargetDomain.anyOf.sizeOf_spec]
            omega
          intro x hx
          exact ih d (by omega) x (Array.mem_toList_iff.mp hx)
      exact hfold ds.attach.toList #[] (fun x hx => by simp at hx)
    | player pf =>
      unfold legalTargetsForDomain
      exact legalPlayerTargets_permanent_not_shroud g caster _ sourceId
    | gameZone =>
      unfold legalTargetsForDomain
      exact legalPlayerTargets_permanent_not_shroud g caster _ sourceId
    | emblemOrTracker =>
      unfold legalTargetsForDomain
      intro t ht tid hEq
      rcases Array.mem_filterMap.mp ht with ⟨o, _, hres⟩
      exact absurd hEq (card_of_ite_some hres tid)
    | anyTarget rp =>
      unfold legalTargetsForDomain
      cases rp with
      | any =>
        intro t ht
        rcases Array.mem_append.mp ht with h1 | h2
        · exact legalPlayerTargets_permanent_not_shroud g caster _ sourceId t h1
        · exact legalPermanentTargets_permanent_not_shroud g caster _ sourceId t h2
      | otherThan ref =>
        intro t ht
        rcases Array.mem_append.mp ht with h1 | h2
        · exact legalPlayerTargets_permanent_not_shroud g caster _ sourceId t h1
        · exact legalPermanentTargets_permanent_not_shroud g caster _ sourceId t h2
      | filtered objPred pf =>
        intro t ht
        rcases Array.mem_append.mp ht with h1 | h2
        · exact legalPlayerTargets_permanent_not_shroud g caster _ sourceId t h1
        · exact legalPermanentTargets_permanent_not_shroud g caster _ sourceId t h2
    | stackAbility ctrl srcPred kind singleOnly =>
      unfold legalTargetsForDomain
      intro t ht tid hEq
      rcases Array.mem_filterMap.mp ht with ⟨e, _, hres⟩
      cases hfind : g.findObject? e.objectId with
      | none => simp [hfind] at hres
      | some o =>
        simp only [hfind] at hres
        exact absurd hEq (card_of_stackAbility_filter hres tid)
    | object zs pred =>
      unfold legalTargetsForDomain
      intro t ht
      dsimp only at ht
      refine array_foldl_pushUniqueTarget_zones zs.zones _ ?_ t ht
      intro zk _ t htArr
      cases zk with
      | battlefield =>
        exact legalPermanentTargets_permanent_not_shroud g caster _ sourceId t htArr
      | stack =>
        intro tid hEq
        rcases Array.mem_filterMap.mp htArr with ⟨e, _, hres⟩
        cases hfind : g.findObject? e.objectId with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          exact absurd hEq (card_of_ite_some hres tid)
      | graveyard =>
        rw [← Array.foldl_toList] at htArr
        exact foldl_append_preserves_gen _ _ #[] (fun x hx => by simp at hx)
          (fun pid _ y hy tid hEq => absurd hEq (legalGraveyardCardTargets_no_permanent g pid _ hy tid))
          t htArr
      | hand =>
        dsimp only at htArr
        rw [← Array.foldl_toList] at htArr
        refine foldl_append_preserves_gen _ _ #[] (fun x hx => by simp at hx) ?_ t htArr
        intro pid _ y hy tid hEq
        rcases Array.mem_filterMap.mp hy with ⟨id, _, hres⟩
        cases hfind : g.findObject? id with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          exact absurd hEq (card_of_ite_some hres tid)
      | library =>
        dsimp only at htArr
        rw [← Array.foldl_toList] at htArr
        refine foldl_append_preserves_gen _ _ #[] (fun x hx => by simp at hx) ?_ t htArr
        intro pid _ y hy tid hEq
        rcases Array.mem_filterMap.mp hy with ⟨id, _, hres⟩
        cases hfind : g.findObject? id with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          exact absurd hEq (card_of_ite_some hres tid)
      | exile =>
        intro tid hEq
        rcases Array.mem_filterMap.mp htArr with ⟨o, _, hres⟩
        exact absurd hEq (card_of_ite_some hres tid)
      | command =>
        intro tid hEq
        rcases Array.mem_filterMap.mp htArr with ⟨o, _, hres⟩
        exact absurd hEq (card_of_ite_some hres tid)
      | ante | outside =>
        simp at htArr

/-- CR 702.18a / 115.1 / 115.4: For ANY `TargetDomain` (`.player`, `.anyTarget`,
`.stackAbility`, `.object`, or `.anyOf`), every `Target.permanent tid` returned by
`Game.legalTargetsForDomain` corresponds to a battlefield permanent with `o.id = tid`,
`g.hasShroud o = false`, and `g.canBeTargetedBy caster o sourceId = true`. -/
theorem mem_legalTargetsForDomain_permanent_implies_not_hasShroud (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hmem : Target.permanent tid ∈
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.hasShroud o = false ∧
      g.canBeTargetedBy caster o sourceId = true :=
  legalTargetsForDomain_aux g caster sourceId stackSelfId priorTargetSlots chosenXOverride
    (sizeOf domain) domain (Nat.le_refl _) (Target.permanent tid) hmem tid rfl

/-- CR 702.18a / 115.1 / 115.4: If every battlefield permanent with id `tid` has shroud, then
`Target.permanent tid` never belongs to `Game.legalTargetsForDomain` for any `TargetDomain`. -/
theorem not_mem_legalTargetsForDomain_permanent_of_hasShroud (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride := by
  intro hmem
  rcases mem_legalTargetsForDomain_permanent_implies_not_hasShroud g caster domain sourceId
      stackSelfId priorTargetSlots chosenXOverride tid hmem with ⟨o, hbf, hid, hno, _⟩
  rw [hsh o hbf hid] at hno
  exact Bool.noConfusion hno

/-- CR 702.18a / 115.1 / 115.4: Under `DistinctObjectIds g.objects`, a shrouded battlefield
permanent `o` is never returned as `Target.permanent o.id` by `Game.legalTargetsForDomain`. -/
theorem not_mem_legalTargetsForDomain_permanent_of_distinctIds_hasShroud (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield) (hsh : g.hasShroud o = true) :
    Target.permanent o.id ∉
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride := by
  apply not_mem_legalTargetsForDomain_permanent_of_hasShroud
  intro x hxbf hxid
  rw [battlefield_eq_of_distinctIds hdist hbf hxbf hxid]
  exact hsh

/-- CR 702.18a / 115.1: Every `Target.permanent tid` returned by `Game.legalTargetsForSlot`
corresponds to a battlefield permanent without shroud. -/
theorem mem_legalTargetsForSlot_permanent_implies_not_hasShroud (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hmem : Target.permanent tid ∈
      g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.hasShroud o = false ∧
      g.canBeTargetedBy caster o sourceId = true := by
  unfold legalTargetsForSlot at hmem
  dsimp only at hmem
  cases honly : slot.onlyIf? with
  | none =>
    simp only [honly] at hmem
    exact mem_legalTargetsForDomain_permanent_implies_not_hasShroud g caster _ sourceId
      stackSelfId priorTargetSlots chosenXOverride tid hmem
  | some cond =>
    simp only [honly] at hmem
    split at hmem
    · simp at hmem
    · exact mem_legalTargetsForDomain_permanent_implies_not_hasShroud g caster _ sourceId
        stackSelfId priorTargetSlots chosenXOverride tid hmem

/-- CR 702.18a / 115.1: If every battlefield permanent with id `tid` has shroud, then
`Target.permanent tid` never belongs to `Game.legalTargetsForSlot`. -/
theorem not_mem_legalTargetsForSlot_permanent_of_hasShroud (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉
      g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride := by
  intro hmem
  rcases mem_legalTargetsForSlot_permanent_implies_not_hasShroud g caster slot sourceId
      stackSelfId priorTargetSlots chosenXOverride tid hmem with ⟨o, hbf, hid, hno, _⟩
  rw [hsh o hbf hid] at hno
  exact Bool.noConfusion hno

/-- CR 702.18a / 115.1: `contains (Target.permanent tid)` on `Game.legalTargetsForSlot` is
`false` whenever every battlefield permanent with id `tid` has shroud. -/
theorem legalTargetsForSlot_contains_permanent_false_of_hasShroud (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    (g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride).contains
      (Target.permanent tid) = false := by
  apply Bool.eq_false_iff.mpr
  intro hcont
  exact not_mem_legalTargetsForSlot_permanent_of_hasShroud g caster slot sourceId stackSelfId
    priorTargetSlots chosenXOverride tid hsh ((array_contains_target_iff_mem _ _).mp hcont)

private theorem cands_of_slot_permanent_not_shroud (g : Game) (caster : PlayerId)
    (slot : TargetSlot) (sourceId stackSelfId : Option ObjectId)
    (priorSlots : Array (Array Target)) (chosenXOverride : Option Nat) :
    ∀ t ∈ (let raw := g.legalTargetsForSlot caster slot sourceId stackSelfId priorSlots chosenXOverride
           match slot.groupConstraint? with
           | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
           | none => raw),
      PermanentTargetNotShroud g caster sourceId t := by
  intro t ht tid hEq
  subst hEq
  cases hgc : slot.groupConstraint? with
  | none =>
    simp only [hgc] at ht
    exact mem_legalTargetsForSlot_permanent_implies_not_hasShroud g caster slot sourceId
      stackSelfId priorSlots chosenXOverride tid ht
  | some gc =>
    simp only [hgc] at ht
    exact mem_legalTargetsForSlot_permanent_implies_not_hasShroud g caster slot sourceId
      stackSelfId priorSlots chosenXOverride tid (Array.mem_filter.mp ht).1

private theorem list_forIn_opt_unit_preserves {α β : Type} {P : β → Prop}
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
      | none =>
        simp only [Id.run_pure] at hres
        cases hres
      | some r =>
        cases r with
        | none =>
          simp only [Id.run_pure] at hres
          cases hres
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
      | none =>
        exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hres

private theorem list_forIn_pushUniqueTarget_preserves {α : Type} {P : Target → Prop}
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

private theorem list_forIn_nested_pushUniqueTarget_preserves {α : Type} {P : Target → Prop}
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
      exact list_forIn_pushUniqueTarget_preserves pushFn hpush (f x).toList id init hinit
        (fun t ht => hf x List.mem_cons_self t (Array.mem_toList_iff.mp ht))
    exact ih _ hinner (fun z hz => hf z (List.mem_cons_of_mem _ hz))

private theorem forIn_two_stage_pushUniqueTarget_preserves {P : Target → Prop}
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
    exact list_forIn_nested_pushUniqueTarget_preserves pushFn hpush _ f #[]
      (fun z hz => by simp at hz)
      (fun si _ t ht => hf si t ht)
  rw [← Array.forIn_toList] at hmem
  exact list_forIn_pushUniqueTarget_preserves pushFn hpush ans.toList Prod.snd _ h1
    (fun p hp => hans p (Array.mem_toList_iff.mp hp)) y hmem

private theorem foldl_append_arrays_preserves {α : Type} {P : α → Prop}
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

private theorem staticSlotCands_preserves (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat)
    (spec' : TargetSpec) (mentions : TargetSlot → Bool) :
    ∀ (si : Nat), ∀ t ∈ (spec'.slots.map fun s =>
      if mentions s then #[]
      else
        let raw := g.legalTargetsForSlot caster s sourceId stackSelfId (chosenXOverride := chosenXOverride)
        match s.groupConstraint? with
        | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
        | none => raw)[si]?.getD #[],
      PermanentTargetNotShroud g caster sourceId t := by
  intro si t ht
  cases hget : spec'.slots[si]? with
  | none =>
    simp [Array.getElem?_map, hget] at ht
  | some s =>
    simp only [Array.getElem?_map, hget, Option.map_some, Option.getD_some] at ht
    split at ht
    · simp at ht
    · exact cands_of_slot_permanent_not_shroud g caster s sourceId stackSelfId #[]
        chosenXOverride t ht

private theorem candsForSlot_preserves (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat)
    (spec' : TargetSpec) (mentions : TargetSlot → Bool)
    (staticSlotCands : Array (Array Target))
    (hstat : ∀ (si : Nat), ∀ t ∈ staticSlotCands[si]?.getD #[], PermanentTargetNotShroud g caster sourceId t) :
    ∀ (si : Nat) (prior : Array (Array Target)), ∀ t ∈ (match spec'.slots[si]? with
      | none => #[]
      | some s =>
        if !mentions s then staticSlotCands[si]?.getD #[]
        else
          let raw := g.legalTargetsForSlot caster s sourceId stackSelfId prior chosenXOverride
          match s.groupConstraint? with
          | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
          | none => raw),
      PermanentTargetNotShroud g caster sourceId t := by
  intro si prior t ht
  cases hget : spec'.slots[si]? with
  | none => simp [hget] at ht
  | some s =>
    simp only [hget] at ht
    split at ht
    · exact hstat si t ht
    · exact cands_of_slot_permanent_not_shroud g caster s sourceId stackSelfId prior
        chosenXOverride t ht

private theorem legalTargetsForSpec_go_preserves {P : Target → Prop}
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
            refine list_forIn_opt_unit_preserves (P := fun a => ∀ p ∈ a, P p.2) _ _ ?_ b hloop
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

/-- CR 702.18a / 115.1 / 601.2c / 603.3d: For ANY `TargetSpec` (single-slot or multi-slot,
with or without `forEach?`, `onlyIf?`, `altDomainIf?`, `GroupTargetConstraint`s, or
cross-slot target dependencies), every `Target.permanent tid` returned by
`Game.legalTargetsForSpec` corresponds to a battlefield permanent without shroud. -/
theorem mem_legalTargetsForSpec_permanent_implies_not_hasShroud (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hmem : Target.permanent tid ∈
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.hasShroud o = false ∧
      g.canBeTargetedBy caster o sourceId = true := by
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
      have hraw : ∀ t ∈ g.legalTargetsForSlot caster s0 sourceId stackSelfId #[] chosenXOverride,
          PermanentTargetNotShroud g caster sourceId t := by
        intro t ht tid' hEq
        subst hEq
        exact mem_legalTargetsForSlot_permanent_implies_not_hasShroud g caster s0 sourceId
          stackSelfId #[] chosenXOverride tid' ht
      cases hgc : s0.groupConstraint? with
      | none =>
        simp only [hgc] at hmem
        split at hmem
        · split at hmem
          · exact hraw (Target.permanent tid) hmem tid rfl
          · simp at hmem
        · split at hmem
          · split at hmem
            · exact hraw (Target.permanent tid) hmem tid rfl
            · simp at hmem
          · split at hmem
            · exact hraw (Target.permanent tid) hmem tid rfl
            · simp at hmem
      | some gc =>
        simp only [hgc] at hmem
        split at hmem
        · split at hmem
          · exact hraw (Target.permanent tid) (Array.mem_filter.mp hmem).1 tid rfl
          · simp at hmem
        · split at hmem
          · split at hmem
            · exact hraw (Target.permanent tid) (Array.mem_filter.mp hmem).1 tid rfl
            · simp at hmem
          · split at hmem
            · exact hraw (Target.permanent tid) (Array.mem_filter.mp hmem).1 tid rfl
            · simp at hmem
    | cons s1 tail =>
      rw [hlist] at hmem
      dsimp only at hmem
      split at hmem
      · split at hmem
        · rw [← Array.foldl_toList] at hmem
          have hsub := foldl_append_arrays_preserves
            (P := PermanentTargetNotShroud g caster sourceId)
            (spec'.slots.map fun s =>
              let raw := g.legalTargetsForSlot caster s sourceId stackSelfId (chosenXOverride := chosenXOverride)
              match s.groupConstraint? with
              | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
              | none => raw).toList #[]
            (fun y hy => by simp at hy)
            (fun cs hcs => by
              have hcsArr := Array.mem_toList_iff.mp hcs
              rcases Array.mem_map.mp hcsArr with ⟨s, _, rfl⟩
              exact cands_of_slot_permanent_not_shroud g caster s sourceId stackSelfId #[]
                chosenXOverride)
            (Target.permanent tid) hmem
          exact hsub tid rfl
        · simp at hmem
      · split at hmem
        · simp at hmem
        · next ans hgoRes =>
          have hans : ∀ p ∈ ans, PermanentTargetNotShroud g caster sourceId p.2 :=
            legalTargetsForSpec_go_preserves g caster sourceId spec' _ _ _ _ _ _
              (staticSlotCands_preserves g caster sourceId stackSelfId chosenXOverride spec' _)
              (candsForSlot_preserves g caster sourceId stackSelfId chosenXOverride spec' _ _
                (staticSlotCands_preserves g caster sourceId stackSelfId chosenXOverride spec' _))
              _ 0 #[] none ans (fun p hp => by simp at hp) hgoRes
          have hsub : PermanentTargetNotShroud g caster sourceId (Target.permanent tid) :=
            forIn_two_stage_pushUniqueTarget_preserves hmem
              (fun acc t hacc ht => pushUniqueTarget_preserves hacc ht)
              (fun si t ht =>
                candsForSlot_preserves g caster sourceId stackSelfId chosenXOverride spec' _ _
                  (staticSlotCands_preserves g caster sourceId stackSelfId chosenXOverride spec' _)
                  si _ t ht)
              hans
          exact hsub tid rfl

/-- CR 702.18a / 115.1 / 601.2c / 603.3d: If every battlefield permanent with id `tid` has
shroud, then `Target.permanent tid` never belongs to `Game.legalTargetsForSpec` for any
`TargetSpec`. -/
theorem not_mem_legalTargetsForSpec_permanent_of_hasShroud (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride := by
  intro hmem
  rcases mem_legalTargetsForSpec_permanent_implies_not_hasShroud g caster spec sourceId
      stackSelfId chosenXOverride tid hmem with ⟨o, hbf, hid, hno, _⟩
  rw [hsh o hbf hid] at hno
  exact Bool.noConfusion hno

/-- CR 702.18a / 115.1 / 601.2c / 603.3d: Under `DistinctObjectIds g.objects`, a shrouded
battlefield permanent `o` is never returned as `Target.permanent o.id` by
`Game.legalTargetsForSpec`. -/
theorem not_mem_legalTargetsForSpec_permanent_of_distinctIds_hasShroud (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield) (hsh : g.hasShroud o = true) :
    Target.permanent o.id ∉
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride := by
  apply not_mem_legalTargetsForSpec_permanent_of_hasShroud
  intro x hxbf hxid
  rw [battlefield_eq_of_distinctIds hdist hbf hxbf hxid]
  exact hsh

/-- CR 702.18a / 601.2c: A shrouded permanent cannot be chosen as a legal spell/ability target
in `Game.legalTargets`. -/
theorem not_mem_legalTargets_permanent_of_hasShroud (g : Game) (caster : PlayerId)
    (effect : Effect) (sourceId : Option ObjectId := none) (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉ g.legalTargets caster effect sourceId :=
  not_mem_legalTargetsForSpec_permanent_of_hasShroud g caster effect.effectiveTargetSpec
    sourceId none none tid hsh

/-- CR 702.18a / 303.4a: An Aura spell being cast cannot legally target a shrouded permanent
(`Game.legalAuraTargets`). -/
theorem not_mem_legalAuraTargets_permanent_of_hasShroud (g : Game) (caster : PlayerId)
    (aura : CardDef) (sourceId : Option ObjectId := none) (tcs : Array TextChange := #[])
    (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉ g.legalAuraTargets caster aura sourceId tcs :=
  not_mem_legalTargetsForSpec_permanent_of_hasShroud g caster (auraTargetSpec aura tcs)
    sourceId none none tid hsh

/-- CR 702.18a / 303.4a: An Aura object being cast cannot legally target a shrouded permanent
(`Game.legalAuraTargetsOf`). -/
theorem not_mem_legalAuraTargetsOf_permanent_of_hasShroud (g : Game) (caster : PlayerId)
    (obj : GameObject) (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉ g.legalAuraTargetsOf caster obj :=
  not_mem_legalTargetsForSpec_permanent_of_hasShroud g caster (g.auraTargetSpecOf obj)
    (some obj.id) none none tid hsh

/-- CR 702.18a / 603.3d: A triggered ability cannot legally target a shrouded permanent
(`Game.legalTriggerTargets`). -/
theorem not_mem_legalTriggerTargets_permanent_of_hasShroud (g : Game) (p : PlayerId)
    (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none) (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉ g.legalTriggerTargets p ab sourceId stackSelfId :=
  not_mem_legalTargetsForSpec_permanent_of_hasShroud g p ab.targetSpec
    sourceId stackSelfId none tid hsh

private theorem filterMap_mapIdx_eq_empty_of_all_none {α β : Type} (xs : Array α)
    (f : Nat × α → Option β)
    (hall : ∀ i (hi : i < xs.size), f (i, xs[i]) = none) :
    ((xs.mapIdx fun i x => (i, x)).filterMap f).isEmpty = true := by
  apply Array.isEmpty_iff_size_eq_zero.mpr
  cases hsz : ((xs.mapIdx fun i x => (i, x)).filterMap f).size with
  | zero => rfl
  | succ n =>
    exfalso
    have hpos : 0 < ((xs.mapIdx fun i x => (i, x)).filterMap f).size := by omega
    have hmem := Array.getElem_mem hpos
    obtain ⟨⟨i, t⟩, hmi, hcp⟩ := Array.mem_filterMap.mp hmem
    obtain ⟨j, hj, hjEq⟩ := Array.mem_iff_getElem.mp hmi
    have hjLt : j < xs.size := by simpa using hj
    simp only [Array.getElem_mapIdx, Prod.mk.injEq] at hjEq
    obtain ⟨rfl, rfl⟩ := hjEq
    rw [hall j hjLt] at hcp
    cases hcp

/-- CR 702.18a / 608.2b: If a spell or ability has a non-empty `TargetSpec` and a non-empty
list of announced `targets`, and every announced target is `Target.permanent tid` where every
battlefield permanent with id `tid` currently has shroud, then every announced target is
illegal (`Game.targetsAllIllegalForSpec ... = true`, regardless of group constraints or
skipped optional slots). -/
theorem targetsAllIllegalForSpec_of_all_shroud_permanents (g : Game) (controller : PlayerId)
    (spec : TargetSpec) (targets : Array Target)
    (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (hspec : spec.isEmpty = false)
    (htgts : targets.isEmpty = false)
    (hall : ∀ t ∈ targets, ∃ tid, t = Target.permanent tid ∧
      ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    g.targetsAllIllegalForSpec controller spec targets skippedOptionalSlots sourceId stackSelfId =
      true := by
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
    apply filterMap_mapIdx_eq_empty_of_all_none
    intro i hi
    rcases hall targets[i] (Array.getElem_mem hi) with ⟨tid, htEq, hsh⟩
    dsimp only
    rw [htEq]
    let pos := (activeTargetPosIndices spec targets skippedOptionalSlots)[i]?.getD i
    let announcedSlots :=
      targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skippedOptionalSlots) targets
    have hnot1 := legalTargetsForSlot_contains_permanent_false_of_hasShroud g controller
      (spec.slotAtPos pos) sourceId stackSelfId announcedSlots none tid hsh
    change (if (g.legalTargetsForSlot controller (spec.slotAtPos pos) sourceId stackSelfId
        announcedSlots).contains (Target.permanent tid) then some (pos, Target.permanent tid)
      else if skippedOptionalSlots.isEmpty && spec.isMultiSlot && (spec.slotAtPos pos).allowsZero &&
          (announcedSlots[spec.slotIndexOfPos pos + 1]?.getD #[]).isEmpty then
        let nextSi := spec.slotIndexOfPos pos + 1
        match spec.slots[nextSi]? with
        | some nextSlot =>
          let nextLegal := g.legalTargetsForSlot controller nextSlot sourceId stackSelfId announcedSlots
          if nextLegal.contains (Target.permanent tid) then some ((spec.posRangeOfSlot nextSi).1, Target.permanent tid)
          else none
        | none => none
      else none) = none
    simp only [hnot1, Bool.false_eq_true, ↓reduceIte]
    split
    · cases hns : spec.slots[spec.slotIndexOfPos pos + 1]? with
      | none => rfl
      | some nextSlot =>
        dsimp only
        have hnot2 := legalTargetsForSlot_contains_permanent_false_of_hasShroud g controller nextSlot
          sourceId stackSelfId announcedSlots none tid hsh
        simp only [hnot2, Bool.false_eq_true, ↓reduceIte]
    · rfl
  exact ite_eq_left_iff.mpr (fun h => absurd hemp h)

/-- CR 702.18a / 608.2b: Under `DistinctObjectIds g.objects`, if a spell or ability has a
single announced target `Target.permanent o.id` for a battlefield permanent `o` that has
gained shroud before resolution, `Game.targetsAllIllegalForSpec` returns `true` (causing the
spell or ability to fail to resolve / fizzle under CR 608.2b). -/
theorem targetsAllIllegalForSpec_singleton_of_distinctIds_hasShroud (g : Game)
    (controller : PlayerId) (spec : TargetSpec)
    (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (hspec : spec.isEmpty = false)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield) (hsh : g.hasShroud o = true) :
    g.targetsAllIllegalForSpec controller spec #[Target.permanent o.id]
      skippedOptionalSlots sourceId stackSelfId = true := by
  apply targetsAllIllegalForSpec_of_all_shroud_permanents g controller spec #[Target.permanent o.id]
    skippedOptionalSlots sourceId stackSelfId hspec rfl
  intro t ht
  rw [← Array.mem_toList_iff] at ht
  simp only [List.mem_singleton] at ht
  refine ⟨o.id, ht, fun x hxbf hxid => ?_⟩
  rw [battlefield_eq_of_distinctIds hdist hbf hxbf hxid]
  exact hsh

/-- CR 702.18a / 608.2b: A targeted resolving effect (`effect.requiresTarget = true`,
non-empty `effectiveTargetSpec`) with non-empty `targets` all pointing to shrouded
permanents has all targets illegal (`Game.sequenceAllTargetsIllegal ... = true`). -/
theorem sequenceAllTargetsIllegal_of_all_shroud_permanents (g : Game) (controller : PlayerId)
    (effect : Effect) (targets : Array Target) (sourceId : Option ObjectId := none)
    (hreq : effect.requiresTarget = true)
    (hspec : effect.effectiveTargetSpec.isEmpty = false)
    (htgts : targets.isEmpty = false)
    (hall : ∀ t ∈ targets, ∃ tid, t = Target.permanent tid ∧
      ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    g.sequenceAllTargetsIllegal controller effect targets sourceId = true := by
  unfold sequenceAllTargetsIllegal
  have hallIll := targetsAllIllegalForSpec_of_all_shroud_permanents g controller
    effect.effectiveTargetSpec targets g.resolvingSkippedSlots sourceId
    (g.resolvingAbility.orElse (fun _ => g.resolvingSpell)) hspec htgts hall
  simp only [hreq, htgts, hallIll, Bool.and_false, Bool.not_false, Bool.true_and, Bool.or_true]

/-! ### 7. CR 113.6 / 115.10a / 301.5c / 303.4f / 702.18a — Off-Battlefield & Non-Targeted Scope -/

/-- CR 113.6 / 702.18a: Shroud functions only on the battlefield; a discardable card in a
player's graveyard matching `pred` remains a legal `Target.card` target in
`Game.legalGraveyardCardTargets` even if it has printed shroud (or `g.hasShroud o = true`). -/
theorem mem_legalGraveyardCardTargets_of_shroud (g : Game) (p : PlayerId) (pl : Player)
    (pred : GameObject → Bool) (id : ObjectId) (o : GameObject)
    (hpl : g.findPlayer? p = some pl)
    (hgy : id ∈ pl.graveyard)
    (hfind : g.findObject? id = some o)
    (hdisc : isDiscardableCard o = true)
    (hpred : pred o = true)
    (_hsh : KeywordAbility.hasShroud o.printed.keywords = true ∨ g.hasShroud o = true) :
    Target.card o.id ∈ g.legalGraveyardCardTargets p pred := by
  unfold legalGraveyardCardTargets
  simp only [hpl, Option.map_some, Option.getD_some]
  apply Array.mem_filterMap.mpr
  refine ⟨id, hgy, ?_⟩
  simp [hfind, hdisc, hpred]

/-- CR 113.6 / 702.18a: Shroud functions only on the battlefield; a spell on the stack
matching `pred` (and distinct from `selfId`) remains a legal `Target.card` target in
`Game.legalStackSpellTargets` even if it has printed shroud (or `g.hasShroud o = true`). -/
theorem mem_legalStackSpellTargets_of_shroud (g : Game) (pred : GameObject → Bool)
    (excludeId : Option ObjectId := none) (e : StackEntry) (o : GameObject)
    (hstk : e ∈ g.stack)
    (hfind : g.findObject? e.objectId = some o)
    (hnoAb : o.abilityEffect.isNone = true)
    (hnoTr : o.triggeredAbility.isNone = true)
    (hself : (some o.id != excludeId.orElse (fun _ => g.proposedSpell.map (·.spellId))) = true)
    (hpred : pred o = true)
    (_hsh : KeywordAbility.hasShroud o.printed.keywords = true ∨ g.hasShroud o = true) :
    Target.card o.id ∈ g.legalStackSpellTargets pred excludeId := by
  unfold legalStackSpellTargets stackSpells
  apply Array.mem_map.mpr
  refine ⟨o, ?_, rfl⟩
  apply Array.mem_filterMap.mpr
  refine ⟨e, hstk, ?_⟩
  simp only [hfind, hnoAb, hnoTr, hself, hpred, Bool.and_self, ↓reduceIte]

/-- CR 115.10a / 303.4f / 702.18a: Non-targeted Aura attachment legality (`Game.auraObjCanEnchant`
for a default `"Enchant creature"` Aura with `effectiveEnchantRestriction? = none`) does not
check `Game.hasShroud`; an Aura put onto the battlefield without being cast may attach to a
shrouded creature that is on the battlefield and lacks protection from the Aura. -/
theorem auraObjCanEnchant_default_of_shroud (g : Game) (host auraObj : GameObject)
    (hnoRes : g.effectiveEnchantRestriction? auraObj = none)
    (hbf : host.isOnBattlefield = true)
    (hnoProt : g.protectedFromAura host auraObj = false)
    (hcr : g.isCreature host = true)
    (_hsh : g.hasShroud host = true) :
    g.auraObjCanEnchant host auraObj = true := by
  unfold auraObjCanEnchant
  simp [hnoRes, hbf, hnoProt, hcr]

/-- CR 115.10a / 303.4f / 702.18a: Non-targeted Aura attachment legality (`Game.auraObjCanEnchant`
for an Aura with an explicit `.object zs pred` enchant restriction targeting the battlefield)
does not check `Game.hasShroud`; a shrouded battlefield permanent matching `pred` and lacking
protection from the Aura can be enchanted without targeting (e.g., when an Aura enters the
battlefield without being cast). -/
theorem auraObjCanEnchant_object_of_shroud (g : Game) (host auraObj : GameObject)
    (slot : TargetSlot) (zs : ZoneSetSpec) (pred : ObjectPred)
    (hres : g.effectiveEnchantRestriction? auraObj = some slot)
    (hdom : slot.domain = .object zs pred)
    (hzone : zs.zones.isEmpty = true ∨ zs.zones.contains .battlefield = true)
    (hbf : host.isOnBattlefield = true)
    (hnoProt : g.protectedFromAura host auraObj = false)
    (hpred : g.evalStaticPredFull auraObj (g.you auraObj) host pred = true)
    (_hsh : g.hasShroud host = true) :
    g.auraObjCanEnchant host auraObj = true := by
  unfold auraObjCanEnchant
  simp only [hres, hdom, hbf, hnoProt, hpred, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.and_true]
  rcases hzone with hemp | hcont
  · simp [hemp]
  · simp [hcont]

/-- CR 115.10a / 303.4f / 702.18a: Non-targeted attachment via `Game.canAttachSourceTo`
permits attaching a non-creature, non-battle Aura to a shrouded battlefield permanent whenever
`Game.auraObjCanEnchant host auraObj = true`. -/
theorem canAttachSourceTo_aura_of_shroud (g : Game) (auraObj host : GameObject)
    (hauraBf : auraObj.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : (auraObj.id != host.id) = true)
    (hnotCr : g.isCreature auraObj = false)
    (hnotBat : g.isBattle auraObj = false)
    (haura : g.isAura auraObj = true)
    (hnotEq : g.isEquipment auraObj = false)
    (hnotFort : g.isFortification auraObj = false)
    (hcan : g.auraObjCanEnchant host auraObj = true)
    (_hsh : g.hasShroud host = true) :
    g.canAttachSourceTo auraObj host = true := by
  unfold canAttachSourceTo
  simp [hauraBf, hhostBf, hne, hnotCr, hnotBat, haura, hnotEq, hnotFort, hcan]

/-- CR 115.10a / 301.5c / 702.18a: Non-targeted Equipment attachment legality
(`Game.canAttachEquipmentTo`, e.g., an effect attaching an Equipment without targeting) does
not check `Game.hasShroud`, unlike Protection (CR 702.16d). -/
theorem canAttachEquipmentTo_of_shroud (g : Game) (eq host : GameObject)
    (heqBf : eq.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : (eq.id != host.id) = true)
    (heq : g.isEquipment eq = true)
    (hcr : g.isCreature host = true)
    (hnotCr : g.isCreature eq = false)
    (hnotBat : g.isBattle eq = false)
    (hnoProt : g.protectedFrom host eq = false)
    (_hsh : g.hasShroud host = true) :
    g.canAttachEquipmentTo eq host = true := by
  unfold canAttachEquipmentTo
  simp [heqBf, hhostBf, hne, heq, hcr, hnotCr, hnotBat, hnoProt]

/-- CR 115.10a / 301.5c / 702.18a: Non-targeted attachment via `Game.canAttachSourceTo`
permits attaching a non-creature, non-battle, non-Aura Equipment to a shrouded creature
without protection from it. -/
theorem canAttachSourceTo_equipment_of_shroud (g : Game) (eq host : GameObject)
    (heqBf : eq.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : (eq.id != host.id) = true)
    (hnotCr : g.isCreature eq = false)
    (hnotBat : g.isBattle eq = false)
    (hnotAura : g.isAura eq = false)
    (heq : g.isEquipment eq = true)
    (hnotFort : g.isFortification eq = false)
    (hcr : g.isCreature host = true)
    (hnoProt : g.protectedFrom host eq = false)
    (_hsh : g.hasShroud host = true) :
    g.canAttachSourceTo eq host = true := by
  unfold canAttachSourceTo
  simp [heqBf, hhostBf, hne, hnotCr, hnotBat, hnotAura, heq, hnotFort, hcr, hnoProt]

end Game
end Mtg.Engine
