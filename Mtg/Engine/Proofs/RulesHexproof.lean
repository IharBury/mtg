import Mtg.Engine.Game.SpellTargets
import Mtg.Engine.Game.Attachments
import Mtg.Engine.Proofs.RulesHexproofLayer6

/-!
# CR 702.11 Hexproof Targeting, Fizzling & Attachment Proofs (`Mtg.Engine.Proofs.RulesHexproof`)

Re-exports `Mtg.Engine.Proofs.RulesHexproofLayer6` (AST, redundancy, keyword counters,
zone scope, LKI, face-down masking, and CR 613.1f Layer 6 proofs) and proves permanent/player
hexproof targeting prohibitions, target-collection & CR 608.2b fizzle contracts, and
off-battlefield / non-targeted attachment independence (`Game/SpellTargets.lean`,
`Game/Attachments.lean`).

Scope notes: CR 702.11e's second-sentence `"as though it didn't have hexproof"` targeting
bypass, CR 702.11f's `"and from"` shorthand expansion, and CR 702.11g's `"hexproof from each
[characteristic]"` shorthand are unmodeled / not proved here; `Game.playerHasHexproof`
generalizes CR 702.11c with optional `QualityFilter` support.
-/

namespace Mtg.Engine
namespace Game

private theorem objectId_beq_iff_hexproof (a b : ObjectId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ ObjectId.mk r1 = ObjectId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem playerId_beq_iff_hexproof (a b : PlayerId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ PlayerId.mk r1 = PlayerId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg PlayerId.mk h, fun h => PlayerId.mk.inj h⟩

private theorem target_beq_iff_hexproof (a b : Target) :
    (a == b) = true ↔ a = b := by
  cases a with
  | player p1 =>
    cases b with
    | player p2 =>
      change (p1 == p2) = true ↔ Target.player p1 = Target.player p2
      rw [playerId_beq_iff_hexproof]
      exact ⟨fun h => congrArg Target.player h, fun h => Target.player.inj h⟩
    | permanent _ | card _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | permanent o1 =>
    cases b with
    | permanent o2 =>
      change (o1 == o2) = true ↔ Target.permanent o1 = Target.permanent o2
      rw [objectId_beq_iff_hexproof]
      exact ⟨fun h => congrArg Target.permanent h, fun h => Target.permanent.inj h⟩
    | player _ | card _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | card o1 =>
    cases b with
    | card o2 =>
      change (o1 == o2) = true ↔ Target.card o1 = Target.card o2
      rw [objectId_beq_iff_hexproof]
      exact ⟨fun h => congrArg Target.card h, fun h => Target.card.inj h⟩
    | player _ | permanent _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem array_contains_target_iff_mem_hexproof (ts : Array Target) (t : Target) :
    ts.contains t = true ↔ t ∈ ts := by
  rw [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨x, hx, hbeq⟩
    have hxt : t = x := (target_beq_iff_hexproof t x).mp hbeq
    subst hxt
    exact hx
  · intro hmem
    exact ⟨t, hmem, (target_beq_iff_hexproof t t).mpr rfl⟩

/-! ### 5. CR 702.11b,d / 102.2 / 102.3 / 115.1 / 702.18a — Permanent Hexproof & Direct Targeting -/

/-- CR 702.11d: `"hexproof from [color]"` matches source `src` iff `src` has that literal
color. -/
theorem matchesQualityFilter_color_literal (g : Game) (holder src : GameObject) (c : Color)
    (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src (.color (.literal c)) youOverride? =
      (g.colors src).contains c := rfl

/-- CR 702.11d: `"hexproof from [cardType]"` matches source `src` iff `src` has card type
`ct`. -/
theorem matchesQualityFilter_cardType (g : Game) (holder src : GameObject) (ct : CardType)
    (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src (.cardType ct) youOverride? =
      g.hasType src ct := rfl

/-- CR 702.11d: `"hexproof from [subtype]"` matches source `src` iff `src` has literal subtype
`s`. -/
theorem matchesQualityFilter_subtype_literal (g : Game) (holder src : GameObject)
    (s : CardSubtype) (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src (.subtype (.literal s)) youOverride? =
      g.hasSubtype src s := rfl

/-- CR 702.11d: `"hexproof from [pred]"` matches source `src` iff `src` satisfies `pred`
evaluated relative to `holder`. -/
theorem matchesQualityFilter_objectPred (g : Game) (holder src : GameObject)
    (pred : ObjectPred) (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src (.objectPred pred) youOverride? =
      g.evalStaticPredFull holder (youOverride?.getD (g.you holder)) src pred := rfl

/-- CR 702.11d: `"hexproof from multicolored"` matches source `src` iff `src` is
multicolored. -/
theorem matchesQualityFilter_multicolored (g : Game) (holder src : GameObject)
    (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src .multicolored youOverride? =
      (g.colors src).isMulticolored := rfl

/-- CR 702.11d: `"hexproof from each of its colors"` matches source `src` if and only if there
is some color `c ∈ Color.all` that `holder` has (`(g.colors holder).contains c = true`) and that
matches `"hexproof from [c]"` on `src`. -/
theorem matchesQualityFilter_eachOfItsColors_iff (g : Game) (holder src : GameObject)
    (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src .eachOfItsColors youOverride? = true ↔
      ∃ c ∈ Color.all, (g.colors holder).contains c = true ∧
        g.matchesQualityFilter holder src (.color (.literal c)) youOverride? = true := by
  unfold matchesQualityFilter
  simp only [List.any_eq_true, Bool.and_eq_true]
  rfl

/-- CR 702.11b: Unconditional hexproof (`g.hasHexproof o = true`) implies
`g.hasHexproofFrom o src? = true` for every `src?` (whether `none` or `some src`). -/
theorem hasHexproofFrom_of_hasHexproof (g : Game) (o : GameObject)
    (src? : Option GameObject := none)
    (hhx : g.hasHexproof o = true) :
    g.hasHexproofFrom o src? = true := by
  unfold hasHexproofFrom
  simp [hhx]

/-- CR 702.11b,d: With no source object (`src? = none`), `g.hasHexproofFrom o none` equals
unconditional `g.hasHexproof o`. -/
theorem hasHexproofFrom_none_eq_hasHexproof (g : Game) (o : GameObject) :
    g.hasHexproofFrom o none = g.hasHexproof o := by
  unfold hasHexproofFrom
  exact Bool.or_false _

/-- CR 702.11b,d: Exact characterization of `Game.hasHexproofFrom o (some src)`: holds iff
`o` has unconditional hexproof or some `"hexproof from [quality]"` ability in
`g.effectiveKeywords o` whose quality filter matches `src`. -/
theorem hasHexproofFrom_some_iff (g : Game) (o src : GameObject) :
    g.hasHexproofFrom o (some src) = true ↔
      g.hasHexproof o = true ∨
        ∃ q, KeywordAbility.hexproof (some q) ∈ g.effectiveKeywords o ∧
          g.matchesQualityFilter o src q = true := by
  unfold hasHexproofFrom
  simp only [Bool.or_eq_true, ← Array.any_toList, List.any_eq_true]
  constructor
  · rintro (hh | ⟨k, hk, hmatch⟩)
    · exact Or.inl hh
    · cases k with
      | hexproof q? =>
        cases q? with
        | none => exact Bool.noConfusion hmatch
        | some q => exact Or.inr ⟨q, Array.mem_toList_iff.mp hk, hmatch⟩
      | _ => exact Bool.noConfusion hmatch
  · rintro (hh | ⟨q, hmem, hmatch⟩)
    · exact Or.inl hh
    · exact Or.inr ⟨.hexproof (some q), Array.mem_toList_iff.mpr hmem, hmatch⟩

/-- CR 702.11d: If `o` has `"hexproof from [q]"` in `g.effectiveKeywords o` and source `src`
matches `q`, then `g.hasHexproofFrom o (some src) = true`. -/
theorem hasHexproofFrom_of_mem_variant (g : Game) (o src : GameObject) (q : QualityFilter)
    (hmem : KeywordAbility.hexproof (some q) ∈ g.effectiveKeywords o)
    (hmatch : g.matchesQualityFilter o src q = true) :
    g.hasHexproofFrom o (some src) = true :=
  (hasHexproofFrom_some_iff g o src).mpr (Or.inr ⟨q, hmem, hmatch⟩)

/-- CR 702.11d: If `o` lacks unconditional hexproof and none of its `"hexproof from [quality]"`
abilities match `src`, then `g.hasHexproofFrom o (some src) = false`. -/
theorem hasHexproofFrom_false_of_no_matching_variant (g : Game) (o src : GameObject)
    (hno : g.hasHexproof o = false)
    (hnone : ∀ q, KeywordAbility.hexproof (some q) ∈ g.effectiveKeywords o →
      g.matchesQualityFilter o src q = false) :
    g.hasHexproofFrom o (some src) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (hasHexproofFrom_some_iff g o src).mp h with hh | ⟨q, hmem, hmatch⟩
  · rw [hno] at hh; exact Bool.noConfusion hh
  · rw [hnone q hmem] at hmatch; exact Bool.noConfusion hmatch

/-- CR 702.11b,d / 102.2 / 102.3 / 115.1: A permanent with hexproof (unconditional or matching
`g.targetingSourceObject? sourceId`) cannot be targeted by an opponent `caster` (neither the
permanent's controller nor a teammate of its controller). -/
theorem canBeTargetedBy_false_of_hasHexproofFrom_opponent (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (hhx : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true)
    (hnotIgn : g.ignoresHexproofAndWard o = false)
    (hnotCtrl : g.controlledBy o caster = false)
    (hnotTeam : (g.controllerOf o).any (g.areTeammates · caster) = false) :
    g.canBeTargetedBy caster o sourceId = false := by
  unfold canBeTargetedBy
  simp [hhx, hnotIgn, hnotCtrl, hnotTeam]

/-- CR 702.11b / 102.2 / 102.3 / 115.1: A permanent with unconditional hexproof
(`g.hasHexproof o = true`) cannot be targeted by an opponent `caster` from any `sourceId`
(whether `none` or `some sid`), unless a rule-modifying effect ignores hexproof on `o`. -/
theorem canBeTargetedBy_false_of_hasHexproof_opponent (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (hhx : g.hasHexproof o = true)
    (hnotIgn : g.ignoresHexproofAndWard o = false)
    (hnotCtrl : g.controlledBy o caster = false)
    (hnotTeam : (g.controllerOf o).any (g.areTeammates · caster) = false) :
    g.canBeTargetedBy caster o sourceId = false :=
  canBeTargetedBy_false_of_hasHexproofFrom_opponent g caster o sourceId
    (hasHexproofFrom_of_hasHexproof g o _ hhx) hnotIgn hnotCtrl hnotTeam

/-- CR 702.11d / 102.2 / 102.3 / 115.1: A permanent with `"hexproof from [q]"` cannot be
targeted by an opponent's spell or ability whose resolved source `src` matches `q`,
unless a rule-modifying effect ignores hexproof on `o`. -/
theorem canBeTargetedBy_false_of_hexproofFrom_opponent (g : Game) (caster : PlayerId)
    (o src : GameObject) (sourceId : Option ObjectId := none) (q : QualityFilter)
    (hsrc : g.targetingSourceObject? sourceId = some src)
    (hmem : KeywordAbility.hexproof (some q) ∈ g.effectiveKeywords o)
    (hmatch : g.matchesQualityFilter o src q = true)
    (hnotIgn : g.ignoresHexproofAndWard o = false)
    (hnotCtrl : g.controlledBy o caster = false)
    (hnotTeam : (g.controllerOf o).any (g.areTeammates · caster) = false) :
    g.canBeTargetedBy caster o sourceId = false := by
  apply canBeTargetedBy_false_of_hasHexproofFrom_opponent g caster o sourceId _ hnotIgn hnotCtrl hnotTeam
  rw [hsrc]
  exact hasHexproofFrom_of_mem_variant g o src q hmem hmatch

/-- CR 702.11b,d / 702.18a / 115.1: A permanent's controller can still target it even while it
has hexproof (unconditional or quality-filtered), provided it lacks shroud and is not blocked
by protection or source-targeting restrictions (contrasting with Shroud CR 702.18a). -/
theorem canBeTargetedBy_true_of_controller_with_hexproof (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (hctrl : g.controlledBy o caster = true)
    (hnoShroud : g.hasShroud o = false)
    (hnoSrcBlock :
      (match g.targetingSourceObject? sourceId with
       | some src =>
         let isAb :=
           src.abilityEffect.isSome || src.triggeredAbility.isSome || src.isReflexive ||
             src.zone != .stack
         g.protectedFrom o src || g.cantBeTargetedBySource o src caster isAb
       | none => (g.effectiveKeywords o).contains (.protection .everything)) = false)
    (_hhx : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true) :
    g.canBeTargetedBy caster o sourceId = true := by
  unfold canBeTargetedBy
  cases hsrc : g.targetingSourceObject? sourceId with
  | none =>
    simp only [hsrc] at hnoSrcBlock
    simp [hnoShroud, hctrl, hnoSrcBlock]
  | some src =>
    simp only [hsrc] at hnoSrcBlock
    simp [hnoShroud, hctrl, hnoSrcBlock]

/-- CR 702.11b,d / 102.3 / 702.18a / 115.1: In a team game, a teammate of a permanent's
controller is not an opponent (CR 102.3) and can still target the permanent even while it has
hexproof (unconditional or quality-filtered; contrasting with Shroud CR 702.18a). -/
theorem canBeTargetedBy_true_of_teammate_with_hexproof (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (hteam : (g.controllerOf o).any (g.areTeammates · caster) = true)
    (hnoShroud : g.hasShroud o = false)
    (hnoSrcBlock :
      (match g.targetingSourceObject? sourceId with
       | some src =>
         let isAb :=
           src.abilityEffect.isSome || src.triggeredAbility.isSome || src.isReflexive ||
             src.zone != .stack
         g.protectedFrom o src || g.cantBeTargetedBySource o src caster isAb
       | none => (g.effectiveKeywords o).contains (.protection .everything)) = false)
    (_hhx : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true) :
    g.canBeTargetedBy caster o sourceId = true := by
  unfold canBeTargetedBy
  cases hsrc : g.targetingSourceObject? sourceId with
  | none =>
    simp only [hsrc] at hnoSrcBlock
    simp [hnoShroud, hteam, hnoSrcBlock]
  | some src =>
    simp only [hsrc] at hnoSrcBlock
    simp [hnoShroud, hteam, hnoSrcBlock]

/-- CR 702.11b,d / 102.3 / 115.1: Any permanent that `caster` can legally target via
`Game.canBeTargetedBy` either does not have matching hexproof from the source, is controlled by
`caster`, or is controlled by a teammate of `caster`. -/
theorem canBeTargetedBy_true_implies_not_opponent_hexproofFrom (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (htgt : g.canBeTargetedBy caster o sourceId = true) :
    g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = false ∨
      g.ignoresHexproofAndWard o = true ∨
      g.controlledBy o caster = true ∨
      (g.controllerOf o).any (g.areTeammates · caster) = true := by
  unfold canBeTargetedBy at htgt
  dsimp only at htgt
  have hmid :
      (!g.hasHexproofFrom o (g.targetingSourceObject? sourceId) || g.ignoresHexproofAndWard o ||
        g.controlledBy o caster || (g.controllerOf o).any (g.areTeammates · caster)) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp htgt).1).2
  cases hh : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) with
  | false => exact Or.inl rfl
  | true =>
    simp only [hh, Bool.not_true, Bool.false_or, Bool.or_eq_true, or_assoc] at hmid
    exact Or.inr hmid

/-- CR 702.11b,d / 102.3 / 115.1: Exact conjunct decomposition of `Game.canBeTargetedBy`,
isolating the hexproof clause `(!hasHexproofFrom || ignoresHexproofAndWard || controlledBy || teammate)`
from shroud and protection/source-restriction checks. -/
theorem canBeTargetedBy_hexproof_clause_iff (g : Game) (caster : PlayerId) (o : GameObject)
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
      (g.hasHexproofFrom o src? = false ∨
        g.ignoresHexproofAndWard o = true ∨
        g.controlledBy o caster = true ∨
        (g.controllerOf o).any (g.areTeammates · caster) = true) ∧
      srcBlocked = false := by
  unfold canBeTargetedBy
  dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', and_assoc, or_assoc]
  exact Iff.rfl

/-- CR 702.11b,d / 115.1: When a permanent has no matching hexproof from the source
(`g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = false`, covering both hexproof-free
permanents and non-matching `"hexproof from [quality]"` sources), `Game.canBeTargetedBy`
reduces purely to shroud and protection/source-restriction checks. -/
theorem canBeTargetedBy_eq_of_no_hexproofFrom (g : Game) (caster : PlayerId) (o : GameObject)
    (sourceId : Option ObjectId := none)
    (hno : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = false) :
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
      !g.hasShroud o && !srcBlocked := by
  unfold canBeTargetedBy
  dsimp only
  rw [hno]
  simp only [Bool.not_false, Bool.true_or, Bool.and_true]
  rfl

/-! ### 6. CR 702.11c / 102.2 / 102.3 / 114.4 / 115.1 / 611.2c — Player Hexproof -/

/-- CR 702.11c / 114.4: A battlefield permanent or command-zone emblem whose static ability
satisfies the player-hexproof rule predicate for `p` and `src?` causes
`Game.playerHasHexproof g p src? = true`. -/
theorem playerHasHexproof_of_static (g : Game) (p : PlayerId)
    (src? : Option GameObject := none)
    (src : GameObject) (ab : StaticAbility)
    (hsrc : src ∈ g.battlefieldAndEmblems)
    (hab : ab ∈ g.staticAbilities src)
    (hrule : ab.anyRule (fun c? r =>
      c?.all (fun c => g.evalStaticCondFull src (g.you src) c) &&
        match r with
        | .player (.hexproof w none) => g.matchStaticPlayerFilterFull src (g.you src) w p
        | .player (.hexproof w (some q)) =>
          g.matchStaticPlayerFilterFull src (g.you src) w p &&
            match src? with
            | some s => g.matchesQualityFilter src s q
            | none => false
        | _ => false) = true) :
    g.playerHasHexproof p src? = true := by
  unfold playerHasHexproof
  apply Bool.or_eq_true_iff.mpr
  left
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨src, Array.mem_toList_iff.mpr hsrc, ?_⟩
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨ab, Array.mem_toList_iff.mpr hab, hrule⟩

/-- CR 702.11c / 114.4: Direct form for a `.ruleModifying cond? (.player (.hexproof who none))`
static ability on a battlefield permanent or command-zone emblem granting unconditional
hexproof to player `p`. -/
theorem playerHasHexproof_of_ruleModifying_unconditional (g : Game) (p : PlayerId)
    (src? : Option GameObject := none)
    (src : GameObject) (cond? : Option Condition) (who : PlayerFilter)
    (hsrc : src ∈ g.battlefieldAndEmblems)
    (hab : StaticAbility.ruleModifying cond? (.player (.hexproof who none)) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src (g.you src) c) = true)
    (hwho : g.matchStaticPlayerFilterFull src (g.you src) who p = true) :
    g.playerHasHexproof p src? = true := by
  apply playerHasHexproof_of_static g p src? src _ hsrc hab
  simp [StaticAbility.anyRule, StaticAbility.anyRuleWithScope, RuleModification.flatten,
    hcond, hwho]

/-- CR 702.11c / 114.4 (engine quality-filtered player-hexproof generalization of CR 702.11c–d):
Direct form for a `.ruleModifying cond? (.player (.hexproof who (some q)))` static ability on
a battlefield permanent or command-zone emblem granting quality-filtered hexproof to player `p`
against matching source `s`. -/
theorem playerHasHexproof_of_ruleModifying_quality (g : Game) (p : PlayerId)
    (src s : GameObject) (cond? : Option Condition) (who : PlayerFilter) (q : QualityFilter)
    (hsrc : src ∈ g.battlefieldAndEmblems)
    (hab : StaticAbility.ruleModifying cond? (.player (.hexproof who (some q))) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src (g.you src) c) = true)
    (hwho : g.matchStaticPlayerFilterFull src (g.you src) who p = true)
    (hmatch : g.matchesQualityFilter src s q = true) :
    g.playerHasHexproof p (some s) = true := by
  apply playerHasHexproof_of_static g p (some s) src _ hsrc hab
  simp [StaticAbility.anyRule, StaticAbility.anyRuleWithScope, RuleModification.flatten,
    hcond, hwho, hmatch]

/-- CR 702.11c / 611.2c: An active continuous effect `.playerRule p (.hexproof none srcId? _) d`
in `g.activeEffects` gives `Game.playerHasHexproof g p src? = true` for every `src?`. -/
theorem playerHasHexproof_of_activeEffect_unconditional (g : Game) (p : PlayerId)
    (src? : Option GameObject := none)
    (eid : EffectId) (srcId? : Option ObjectId) (grantedBy : Option PlayerId)
    (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.playerRule p (.hexproof none srcId? grantedBy) d) ∈
      g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.playerHasHexproof p src? = true := by
  unfold playerHasHexproof
  apply Bool.or_eq_true_iff.mpr
  right
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨(eid, .playerRule p (.hexproof none srcId? grantedBy) d),
    Array.mem_toList_iff.mpr hmem, ?_⟩
  simp [playerId_beq_iff_hexproof, hdur]

/-- CR 702.11c / 611.2c (engine quality-filtered player-hexproof generalization of CR 702.11c–d):
An active continuous effect `.playerRule p (.hexproof (some qf) srcId? _) d` in
`g.activeEffects` gives `Game.playerHasHexproof g p (some s) = true` whenever source `s`
matches `qf`. -/
theorem playerHasHexproof_of_activeEffect_quality (g : Game) (p : PlayerId) (s : GameObject)
    (eid : EffectId) (qf : QualityFilter) (srcId? : Option ObjectId)
    (grantedBy : Option PlayerId) (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.playerRule p (.hexproof (some qf) srcId? grantedBy) d) ∈
      g.activeEffects)
    (hdur : g.durationActive d = true)
    (hmatch : g.matchesQualityFilter
      ((srcId?.bind g.damageSourceById?).getD
        { (default : GameObject) with id := noSourceSentinelId, owner := p, controller := some p })
      s qf (youOverride? := some p) = true) :
    g.playerHasHexproof p (some s) = true := by
  unfold playerHasHexproof
  apply Bool.or_eq_true_iff.mpr
  right
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨(eid, .playerRule p (.hexproof (some qf) srcId? grantedBy) d),
    Array.mem_toList_iff.mpr hmem, ?_⟩
  simp [playerId_beq_iff_hexproof, hdur, hmatch]

/-- CR 702.11c / 102.2 / 102.3 / 115.1: A player with hexproof
(`g.playerHasHexproof target (g.targetingSourceObject? sourceId) = true`) cannot be targeted by
an opponent `caster` (neither `target` themselves nor a teammate of `target`). -/
theorem playerCanBeTargetedBy_false_of_playerHasHexproof_opponent (g : Game)
    (caster target : PlayerId) (sourceId : Option ObjectId := none)
    (hhx : g.playerHasHexproof target (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ target)
    (hnotTeam : g.areTeammates caster target = false) :
    g.playerCanBeTargetedBy caster target sourceId = false := by
  unfold playerCanBeTargetedBy
  have hbeq : (caster == target) = false :=
    Bool.eq_false_iff.mpr fun h => hne ((playerId_beq_iff_hexproof caster target).mp h)
  simp [hbeq, hnotTeam, hhx]

/-- CR 702.11c / 115.1: A player with hexproof can still target themselves (assuming they are
still in the game and lack player protection from the source). -/
theorem playerCanBeTargetedBy_true_of_self_with_hexproof (g : Game) (p : PlayerId)
    (sourceId : Option ObjectId := none)
    (hin : g.stillInGame p = true)
    (hnoProt : g.playerProtectedFrom p (g.targetingSourceObject? sourceId) = false)
    (_hhx : g.playerHasHexproof p (g.targetingSourceObject? sourceId) = true) :
    g.playerCanBeTargetedBy p p sourceId = true := by
  unfold playerCanBeTargetedBy
  have hbeq : (p == p) = true := (playerId_beq_iff_hexproof p p).mpr rfl
  simp [hin, hbeq, hnoProt]

/-- CR 702.11c / 102.3 / 115.1: In a team game, a teammate of a player with hexproof is not an
opponent (CR 102.3) and can still target that player (assuming the player is still in the game
and lacks player protection from the source). -/
theorem playerCanBeTargetedBy_true_of_teammate_with_hexproof (g : Game)
    (caster target : PlayerId) (sourceId : Option ObjectId := none)
    (hin : g.stillInGame target = true)
    (hteam : g.areTeammates caster target = true)
    (hnoProt : g.playerProtectedFrom target (g.targetingSourceObject? sourceId) = false)
    (_hhx : g.playerHasHexproof target (g.targetingSourceObject? sourceId) = true) :
    g.playerCanBeTargetedBy caster target sourceId = true := by
  unfold playerCanBeTargetedBy
  simp [hin, hteam, hnoProt]

/-- CR 702.11c / 102.3 / 115.1: Any player `target` that `caster` can legally target via
`Game.playerCanBeTargetedBy` is either `caster` themselves, a teammate of `caster`, or lacks
matching player hexproof from the source. -/
theorem playerCanBeTargetedBy_true_implies_not_opponent_hexproof (g : Game)
    (caster target : PlayerId) (sourceId : Option ObjectId := none)
    (htgt : g.playerCanBeTargetedBy caster target sourceId = true) :
    caster = target ∨ g.areTeammates caster target = true ∨
      g.playerHasHexproof target (g.targetingSourceObject? sourceId) = false := by
  unfold playerCanBeTargetedBy at htgt
  dsimp only at htgt
  have hmid :
      (caster == target || g.areTeammates caster target ||
        !g.playerHasHexproof target (g.targetingSourceObject? sourceId)) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp htgt).1).2
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hmid
  rcases hmid with (heq | hteam) | hno
  · exact Or.inl ((playerId_beq_iff_hexproof caster target).mp heq)
  · exact Or.inr (Or.inl hteam)
  · exact Or.inr (Or.inr hno)

/-- CR 702.11c / 102.3 / 115.1: Exact conjunct decomposition of `Game.playerCanBeTargetedBy`. -/
theorem playerCanBeTargetedBy_hexproof_clause_iff (g : Game) (caster target : PlayerId)
    (sourceId : Option ObjectId := none) :
    g.playerCanBeTargetedBy caster target sourceId = true ↔
      g.stillInGame target = true ∧
      (caster = target ∨ g.areTeammates caster target = true ∨
        g.playerHasHexproof target (g.targetingSourceObject? sourceId) = false) ∧
      g.playerProtectedFrom target (g.targetingSourceObject? sourceId) = false := by
  unfold playerCanBeTargetedBy
  dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    playerId_beq_iff_hexproof, and_assoc, or_assoc]

/-- CR 702.11c / 115.1: When `target` does not have matching hexproof from the source,
`Game.playerCanBeTargetedBy` reduces purely to `stillInGame` and player protection. -/
theorem playerCanBeTargetedBy_eq_of_no_playerHasHexproof (g : Game)
    (caster target : PlayerId) (sourceId : Option ObjectId := none)
    (hno : g.playerHasHexproof target (g.targetingSourceObject? sourceId) = false) :
    g.playerCanBeTargetedBy caster target sourceId =
      (g.stillInGame target && !g.playerProtectedFrom target (g.targetingSourceObject? sourceId)) := by
  unfold playerCanBeTargetedBy
  simp [hno]

/-- Exact membership characterization of `Game.legalPlayerTargets`. -/
theorem mem_legalPlayerTargets_iff (g : Game) (caster : PlayerId) (ps : Array Player)
    (sourceId : Option ObjectId := none) (t : Target) :
    t ∈ g.legalPlayerTargets caster ps sourceId ↔
      ∃ pl ∈ ps, g.playerCanBeTargetedBy caster pl.id sourceId = true ∧
        g.protectionFromEverything pl.id = false ∧ t = Target.player pl.id := by
  unfold legalPlayerTargets playerTargets
  rw [Array.mem_map]
  constructor
  · rintro ⟨pl, hfilt, rfl⟩
    rcases Array.mem_filter.mp hfilt with ⟨hfilt1, hnotProt⟩
    rcases Array.mem_filter.mp hfilt1 with ⟨hmem, hcan⟩
    exact ⟨pl, hmem, hcan, by simpa using hnotProt, rfl⟩
  · rintro ⟨pl, hmem, hcan, hnotProt, rfl⟩
    refine ⟨pl, Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hmem, hcan⟩, by simp [hnotProt]⟩, rfl⟩

/-- CR 702.11c / 102.2 / 102.3 / 115.1: Every `Target.player pid` in `Game.legalPlayerTargets`
satisfies `Game.playerCanBeTargetedBy caster pid sourceId = true`. -/
theorem mem_legalPlayerTargets_implies_playerCanBeTargetedBy (g : Game) (caster : PlayerId)
    (ps : Array Player) (sourceId : Option ObjectId := none) (pid : PlayerId)
    (hmem : Target.player pid ∈ g.legalPlayerTargets caster ps sourceId) :
    g.playerCanBeTargetedBy caster pid sourceId = true := by
  rcases (mem_legalPlayerTargets_iff g caster ps sourceId (Target.player pid)).mp hmem with
    ⟨pl, _, hcan, _, heq⟩
  have hid : pl.id = pid := (Target.player.inj heq).symm
  rw [← hid]
  exact hcan

/-- CR 702.11c / 102.2 / 102.3 / 115.1: An opponent `caster` cannot target a player `target`
with hexproof in `Game.legalPlayerTargets`. -/
theorem not_mem_legalPlayerTargets_of_playerHasHexproof_opponent (g : Game)
    (caster target : PlayerId) (ps : Array Player) (sourceId : Option ObjectId := none)
    (hhx : g.playerHasHexproof target (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ target)
    (hnotTeam : g.areTeammates caster target = false) :
    Target.player target ∉ g.legalPlayerTargets caster ps sourceId := by
  intro hmem
  have hcan := mem_legalPlayerTargets_implies_playerCanBeTargetedBy g caster ps sourceId target hmem
  rw [playerCanBeTargetedBy_false_of_playerHasHexproof_opponent g caster target sourceId
    hhx hne hnotTeam] at hcan
  exact Bool.noConfusion hcan

/-! ### 7. CR 702.11b–d / 115.1 / 115.4 / 303.4a / 601.2c / 603.3d / 608.2b — Target Collection & Fizzling -/

private theorem findObject?_mem_objects_hexproof (g : Game) (id : ObjectId) (o : GameObject)
    (h : g.findObject? id = some o) : o ∈ g.objects := by
  unfold findObject? at h
  cases hidx : g.findObjectIdx? id with
  | none => simp [hidx] at h
  | some i =>
    simp only [hidx] at h
    exact Array.mem_of_getElem? h

private theorem battlefield_mem_objects_hexproof (g : Game) {o : GameObject}
    (hbf : o ∈ g.battlefield) : o ∈ g.objects := by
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
          exact findObject?_mem_objects_hexproof g id obj hfind
        · simp at hres
    · exact (Array.mem_filter.mp hz).1
  · exact (Array.mem_filter.mp hz).1

private theorem battlefield_eq_of_distinctIds_hexproof {g : Game}
    (hdist : DistinctObjectIds g.objects) {o x : GameObject}
    (ho : o ∈ g.battlefield) (hx : x ∈ g.battlefield) (hid : x.id = o.id) :
    x = o := by
  rcases Array.mem_iff_getElem.mp (battlefield_mem_objects_hexproof g hx) with ⟨i, hi, rfl⟩
  rcases Array.mem_iff_getElem.mp (battlefield_mem_objects_hexproof g ho) with ⟨j, hj, rfl⟩
  have hij : i = j := hdist i j hi hj hid
  subst hij
  rfl

/-- Exact membership characterization of `Game.legalPermanentTargets`. -/
theorem mem_legalPermanentTargets_iff_hexproof (g : Game) (caster : PlayerId)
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

/-- CR 702.11b,d / 102.3 / 115.1: Every `Target.permanent tid` returned by
`Game.legalPermanentTargets` witnesses a battlefield permanent satisfying `canBeTargetedBy`
(and hence not blocked by opponent hexproof or `"hexproof from [quality]"`). -/
theorem mem_legalPermanentTargets_implies_not_opponent_hexproof (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId := none) (tid : ObjectId)
    (hmem : Target.permanent tid ∈ g.legalPermanentTargets caster pred sourceId) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ pred o = true ∧
      g.canBeTargetedBy caster o sourceId = true ∧
      (g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = false ∨
        g.ignoresHexproofAndWard o = true ∨
        g.controlledBy o caster = true ∨
        (g.controllerOf o).any (g.areTeammates · caster) = true) := by
  rcases (mem_legalPermanentTargets_iff_hexproof g caster pred sourceId (Target.permanent tid)).mp
      hmem with ⟨o, hbf, hpred, htgt, heq⟩
  have hid : o.id = tid := (Target.permanent.inj heq).symm
  exact ⟨o, hbf, hid, hpred, htgt,
    canBeTargetedBy_true_implies_not_opponent_hexproofFrom g caster o sourceId htgt⟩

/-- CR 702.11b,d / 102.3 / 115.1: If every battlefield permanent with id `tid` has matching
hexproof from the source (not ignored by a rule-modifying effect) and is controlled by neither
`caster` nor a teammate of `caster`, then `Target.permanent tid` is not in
`Game.legalPermanentTargets`. -/
theorem not_mem_legalPermanentTargets_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (pred : GameObject → Bool) (sourceId : Option ObjectId := none)
    (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.ignoresHexproofAndWard o = false ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent tid ∉ g.legalPermanentTargets caster pred sourceId := by
  intro hmem
  rcases mem_legalPermanentTargets_implies_not_opponent_hexproof g caster pred sourceId tid
      hmem with ⟨o, hbf, hid, _, htgt, _⟩
  rcases hblk o hbf hid with ⟨hhx, hni, hnc, hnt⟩
  rw [canBeTargetedBy_false_of_hasHexproofFrom_opponent g caster o sourceId hhx hni hnc hnt] at htgt
  exact Bool.noConfusion htgt

/-- CR 702.11b,d / 102.3 / 115.1: Under `DistinctObjectIds g.objects`, a battlefield permanent
`o` with matching hexproof (unconditional or quality-filtered) never appears as
`Target.permanent o.id` in an opponent's `Game.legalPermanentTargets`. -/
theorem not_mem_legalPermanentTargets_of_distinctIds_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (pred : GameObject → Bool) (sourceId : Option ObjectId := none)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield)
    (hhx : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true)
    (hnotIgn : g.ignoresHexproofAndWard o = false)
    (hnotCtrl : g.controlledBy o caster = false)
    (hnotTeam : (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent o.id ∉ g.legalPermanentTargets caster pred sourceId := by
  apply not_mem_legalPermanentTargets_of_hasHexproofFrom_opponent
  intro x hxbf hxid
  rw [battlefield_eq_of_distinctIds_hexproof hdist hbf hxbf hxid]
  exact ⟨hhx, hnotIgn, hnotCtrl, hnotTeam⟩

/-- Unified invariant for every target `t` returned by target-collection routines:
permanent targets witness `canBeTargetedBy = true` (CR 702.11b,d) and player targets
witness `playerCanBeTargetedBy = true` (CR 702.11c). -/
private def TargetLegalUnderHexproof (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (t : Target) : Prop :=
  (∀ tid, t = Target.permanent tid →
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.canBeTargetedBy caster o sourceId = true) ∧
  (∀ pid, t = Target.player pid →
    g.playerCanBeTargetedBy caster pid sourceId = true)

private theorem pushUniqueTarget_preserves_hx {P : Target → Prop}
    {acc : Array Target} {t : Target}
    (hacc : ∀ x ∈ acc, P x) (ht : P t) :
    ∀ x ∈ (if acc.contains t then acc else acc.push t), P x := by
  split
  · exact hacc
  · intro x hx
    rcases Array.mem_push.mp hx with h1 | rfl
    · exact hacc x h1
    · exact ht

private theorem foldl_pushUniqueTarget_preserves_hx {P : Target → Prop}
    (xs : List Target) (acc : Array Target)
    (hacc : ∀ x ∈ acc, P x) (hxs : ∀ x ∈ xs, P x) :
    ∀ x ∈ xs.foldl (fun a t => if a.contains t then a else a.push t) acc, P x := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons t rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (pushUniqueTarget_preserves_hx hacc (hxs t List.mem_cons_self))
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

private theorem legalPlayerTargets_legal_hx (g : Game) (caster : PlayerId)
    (ps : Array Player) (sourceId : Option ObjectId) :
    ∀ t ∈ g.legalPlayerTargets caster ps sourceId,
      TargetLegalUnderHexproof g caster sourceId t := by
  intro t ht
  constructor
  · intro tid hEq
    unfold legalPlayerTargets playerTargets at ht
    rcases Array.mem_map.mp ht with ⟨pl, _, hmap⟩
    rw [← hmap] at hEq
    exact nomatch hEq
  · intro pid hEq
    subst hEq
    exact mem_legalPlayerTargets_implies_playerCanBeTargetedBy g caster ps sourceId pid ht

private theorem legalPermanentTargets_legal_hx (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId) :
    ∀ t ∈ g.legalPermanentTargets caster pred sourceId,
      TargetLegalUnderHexproof g caster sourceId t := by
  intro t ht
  constructor
  · intro tid hEq
    subst hEq
    rcases mem_legalPermanentTargets_implies_not_opponent_hexproof g caster pred sourceId tid
        ht with ⟨o, hbf, hid, _, htgt, _⟩
    exact ⟨o, hbf, hid, htgt⟩
  · intro pid hEq
    unfold legalPermanentTargets at ht
    rcases Array.mem_map.mp ht with ⟨o, _, hmap⟩
    rw [← hmap] at hEq
    exact nomatch hEq

private theorem card_target_legal_hx (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (oid : ObjectId) :
    TargetLegalUnderHexproof g caster sourceId (Target.card oid) :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem legalGraveyardCardTargets_legal_hx (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (p : PlayerId) (pred : GameObject → Bool) :
    ∀ t ∈ g.legalGraveyardCardTargets p pred,
      TargetLegalUnderHexproof g caster sourceId t := by
  intro t ht
  unfold legalGraveyardCardTargets at ht
  rcases Array.mem_filterMap.mp ht with ⟨id, _, hres⟩
  cases hfind : g.findObject? id with
  | none => simp [hfind] at hres
  | some o =>
    simp only [hfind] at hres
    split at hres
    · simp only [Option.some.injEq] at hres
      subst hres
      exact card_target_legal_hx g caster sourceId o.id
    · simp at hres

private theorem foldl_append_preserves_gen_hx {α β : Type} {P : β → Prop}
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

private theorem card_of_ite_some_hx (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) {c : Bool} {oid : ObjectId} {t : Target}
    (h : (if c then some (Target.card oid) else none) = some t) :
    TargetLegalUnderHexproof g caster sourceId t := by
  cases c <;> simp at h
  subst h
  exact card_target_legal_hx g caster sourceId oid

private theorem card_of_stackAbility_filter_hx (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) {c1 c2 : Bool} {opt : Option GameObject}
    {p : GameObject → Bool} {oid : ObjectId} {t : Target}
    (h : (if c1 then
            if c2 then some (Target.card oid)
            else match opt with
              | some src => if p src then some (Target.card oid) else none
              | none => none
          else none) = some t) :
    TargetLegalUnderHexproof g caster sourceId t := by
  cases c1 with
  | false => simp at h
  | true =>
    cases c2 with
    | true => simp at h; subst h; exact card_target_legal_hx g caster sourceId oid
    | false =>
      cases opt with
      | none => simp at h
      | some src =>
        cases hp : p src <;> simp [hp] at h
        subst h
        exact card_target_legal_hx g caster sourceId oid

private theorem array_foldl_pushUniqueTarget_zones_hx {α : Type} {P : Target → Prop}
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
      exact foldl_pushUniqueTarget_preserves_hx (f x).toList acc hacc
        (fun t ht => hls x List.mem_cons_self t (Array.mem_toList_iff.mp ht))
    · exact fun y hy => hls y (List.mem_cons_of_mem _ hy)

private theorem legalTargetsForDomain_aux_hx (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId)
    (priorTargetSlots : Array (Array Target))
    (chosenXOverride : Option Nat) :
    ∀ (n : Nat) (domain : TargetDomain), sizeOf domain ≤ n →
      ∀ t ∈ g.legalTargetsForDomain caster domain sourceId stackSelfId
          priorTargetSlots chosenXOverride,
        TargetLegalUnderHexproof g caster sourceId t := by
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
          (∀ x ∈ acc, TargetLegalUnderHexproof g caster sourceId x) →
          ∀ x ∈ ls.foldl (fun acc ⟨d, _⟩ =>
            (g.legalTargetsForDomain caster d sourceId stackSelfId
              priorTargetSlots chosenXOverride).foldl
              (fun a t => if a.contains t then a else a.push t) acc) acc,
            TargetLegalUnderHexproof g caster sourceId x := by
        intro ls
        induction ls with
        | nil => intro acc hacc; exact hacc
        | cons hd rest ihr =>
          intro acc hacc
          rcases hd with ⟨d, hdMem⟩
          simp only [List.foldl_cons]
          apply ihr
          rw [← Array.foldl_toList]
          apply foldl_pushUniqueTarget_preserves_hx _ acc hacc
          have hsz : sizeOf d < sizeOf (TargetDomain.anyOf ds) := by
            have h1 : sizeOf d < sizeOf ds := Array.sizeOf_lt_of_mem hdMem
            simp only [TargetDomain.anyOf.sizeOf_spec]
            omega
          intro x hx
          exact ih d (by omega) x (Array.mem_toList_iff.mp hx)
      exact hfold ds.attach.toList #[] (fun x hx => by simp at hx)
    | player pf =>
      unfold legalTargetsForDomain
      exact legalPlayerTargets_legal_hx g caster _ sourceId
    | gameZone =>
      unfold legalTargetsForDomain
      exact legalPlayerTargets_legal_hx g caster _ sourceId
    | emblemOrTracker =>
      unfold legalTargetsForDomain
      intro t ht
      rcases Array.mem_filterMap.mp ht with ⟨o, _, hres⟩
      exact card_of_ite_some_hx g caster sourceId hres
    | anyTarget rp =>
      unfold legalTargetsForDomain
      cases rp with
      | any =>
        intro t ht
        rcases Array.mem_append.mp ht with h1 | h2
        · exact legalPlayerTargets_legal_hx g caster _ sourceId t h1
        · exact legalPermanentTargets_legal_hx g caster _ sourceId t h2
      | otherThan ref =>
        intro t ht
        rcases Array.mem_append.mp ht with h1 | h2
        · exact legalPlayerTargets_legal_hx g caster _ sourceId t h1
        · exact legalPermanentTargets_legal_hx g caster _ sourceId t h2
      | filtered objPred pf =>
        intro t ht
        rcases Array.mem_append.mp ht with h1 | h2
        · exact legalPlayerTargets_legal_hx g caster _ sourceId t h1
        · exact legalPermanentTargets_legal_hx g caster _ sourceId t h2
    | stackAbility ctrl srcPred kind singleOnly =>
      unfold legalTargetsForDomain
      intro t ht
      rcases Array.mem_filterMap.mp ht with ⟨e, _, hres⟩
      cases hfind : g.findObject? e.objectId with
      | none => simp [hfind] at hres
      | some o =>
        simp only [hfind] at hres
        exact card_of_stackAbility_filter_hx g caster sourceId hres
    | object zs pred =>
      unfold legalTargetsForDomain
      intro t ht
      dsimp only at ht
      refine array_foldl_pushUniqueTarget_zones_hx zs.zones _ ?_ t ht
      intro zk _ t htArr
      cases zk with
      | battlefield =>
        exact legalPermanentTargets_legal_hx g caster _ sourceId t htArr
      | stack =>
        rcases Array.mem_filterMap.mp htArr with ⟨e, _, hres⟩
        cases hfind : g.findObject? e.objectId with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          exact card_of_ite_some_hx g caster sourceId hres
      | graveyard =>
        rw [← Array.foldl_toList] at htArr
        exact foldl_append_preserves_gen_hx _ _ #[] (fun x hx => by simp at hx)
          (fun pid _ y hy => legalGraveyardCardTargets_legal_hx g caster sourceId pid _ y hy)
          t htArr
      | hand =>
        dsimp only at htArr
        rw [← Array.foldl_toList] at htArr
        refine foldl_append_preserves_gen_hx _ _ #[] (fun x hx => by simp at hx) ?_ t htArr
        intro pid _ y hy
        rcases Array.mem_filterMap.mp hy with ⟨id, _, hres⟩
        cases hfind : g.findObject? id with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          exact card_of_ite_some_hx g caster sourceId hres
      | library =>
        dsimp only at htArr
        rw [← Array.foldl_toList] at htArr
        refine foldl_append_preserves_gen_hx _ _ #[] (fun x hx => by simp at hx) ?_ t htArr
        intro pid _ y hy
        rcases Array.mem_filterMap.mp hy with ⟨id, _, hres⟩
        cases hfind : g.findObject? id with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          exact card_of_ite_some_hx g caster sourceId hres
      | exile =>
        rcases Array.mem_filterMap.mp htArr with ⟨o, _, hres⟩
        exact card_of_ite_some_hx g caster sourceId hres
      | command =>
        rcases Array.mem_filterMap.mp htArr with ⟨o, _, hres⟩
        exact card_of_ite_some_hx g caster sourceId hres
      | ante | outside =>
        simp at htArr

/-- CR 702.11b,d / 115.1 / 115.4: For ANY `TargetDomain`, every `Target.permanent tid`
returned by `Game.legalTargetsForDomain` corresponds to a battlefield permanent satisfying
`Game.canBeTargetedBy caster o sourceId = true`. -/
theorem mem_legalTargetsForDomain_permanent_implies_canBeTargetedBy (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hmem : Target.permanent tid ∈
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.canBeTargetedBy caster o sourceId = true :=
  (legalTargetsForDomain_aux_hx g caster sourceId stackSelfId priorTargetSlots chosenXOverride
    (sizeOf domain) domain (Nat.le_refl _) (Target.permanent tid) hmem).1 tid rfl

/-- CR 702.11c / 115.1 / 115.4: For ANY `TargetDomain` (including `.player`, `.anyTarget`, and
`.anyOf`), every `Target.player pid` returned by `Game.legalTargetsForDomain` satisfies
`Game.playerCanBeTargetedBy caster pid sourceId = true`. -/
theorem mem_legalTargetsForDomain_player_implies_playerCanBeTargetedBy (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (pid : PlayerId)
    (hmem : Target.player pid ∈
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride) :
    g.playerCanBeTargetedBy caster pid sourceId = true :=
  (legalTargetsForDomain_aux_hx g caster sourceId stackSelfId priorTargetSlots chosenXOverride
    (sizeOf domain) domain (Nat.le_refl _) (Target.player pid) hmem).2 pid rfl

/-- CR 702.11b,d / 102.3 / 115.1 / 115.4: An opponent-blocked hexproof / `hexproof from
[quality]` permanent never appears as `Target.permanent tid` in `Game.legalTargetsForDomain`. -/
theorem not_mem_legalTargetsForDomain_permanent_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.ignoresHexproofAndWard o = false ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent tid ∉
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride := by
  intro hmem
  rcases mem_legalTargetsForDomain_permanent_implies_canBeTargetedBy g caster domain sourceId
      stackSelfId priorTargetSlots chosenXOverride tid hmem with ⟨o, hbf, hid, htgt⟩
  rcases hblk o hbf hid with ⟨hhx, hni, hnc, hnt⟩
  rw [canBeTargetedBy_false_of_hasHexproofFrom_opponent g caster o sourceId hhx hni hnc hnt] at htgt
  exact Bool.noConfusion htgt

/-- CR 702.11c / 102.3 / 115.1 / 115.4: An opponent-blocked player with hexproof never appears
as `Target.player pid` in `Game.legalTargetsForDomain` (including `.player`, `.anyTarget`, and
`.anyOf`). -/
theorem not_mem_legalTargetsForDomain_player_of_playerHasHexproof_opponent (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ pid)
    (hnotTeam : g.areTeammates caster pid = false) :
    Target.player pid ∉
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride := by
  intro hmem
  have hcan := mem_legalTargetsForDomain_player_implies_playerCanBeTargetedBy g caster domain
    sourceId stackSelfId priorTargetSlots chosenXOverride pid hmem
  rw [playerCanBeTargetedBy_false_of_playerHasHexproof_opponent g caster pid sourceId
    hhx hne hnotTeam] at hcan
  exact Bool.noConfusion hcan

private theorem legalTargetsForSlot_legal_hx (g : Game) (caster : PlayerId) (slot : TargetSlot)
    (sourceId stackSelfId : Option ObjectId) (priorTargetSlots : Array (Array Target))
    (chosenXOverride : Option Nat) :
    ∀ t ∈ g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride,
      TargetLegalUnderHexproof g caster sourceId t := by
  intro t hmem
  unfold legalTargetsForSlot at hmem
  dsimp only at hmem
  cases honly : slot.onlyIf? with
  | none =>
    simp only [honly] at hmem
    exact legalTargetsForDomain_aux_hx g caster sourceId stackSelfId priorTargetSlots
      chosenXOverride _ _ (Nat.le_refl _) t hmem
  | some cond =>
    simp only [honly] at hmem
    split at hmem
    · simp at hmem
    · exact legalTargetsForDomain_aux_hx g caster sourceId stackSelfId priorTargetSlots
        chosenXOverride _ _ (Nat.le_refl _) t hmem

/-- CR 702.11b,d / 115.1: Every `Target.permanent tid` returned by `Game.legalTargetsForSlot`
corresponds to a battlefield permanent satisfying `Game.canBeTargetedBy`. -/
theorem mem_legalTargetsForSlot_permanent_implies_canBeTargetedBy (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hmem : Target.permanent tid ∈
      g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.canBeTargetedBy caster o sourceId = true :=
  (legalTargetsForSlot_legal_hx g caster slot sourceId stackSelfId priorTargetSlots
    chosenXOverride (Target.permanent tid) hmem).1 tid rfl

/-- CR 702.11c / 115.1: Every `Target.player pid` returned by `Game.legalTargetsForSlot`
satisfies `Game.playerCanBeTargetedBy`. -/
theorem mem_legalTargetsForSlot_player_implies_playerCanBeTargetedBy (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (pid : PlayerId)
    (hmem : Target.player pid ∈
      g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride) :
    g.playerCanBeTargetedBy caster pid sourceId = true :=
  (legalTargetsForSlot_legal_hx g caster slot sourceId stackSelfId priorTargetSlots
    chosenXOverride (Target.player pid) hmem).2 pid rfl

/-- CR 702.11b,d / 102.3 / 115.1: `contains (Target.permanent tid)` on
`Game.legalTargetsForSlot` is `false` whenever every battlefield permanent with id `tid` is
blocked by opponent hexproof / `hexproof from [quality]`. -/
theorem legalTargetsForSlot_contains_permanent_false_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.ignoresHexproofAndWard o = false ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    (g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride).contains
      (Target.permanent tid) = false := by
  apply Bool.eq_false_iff.mpr
  intro hcont
  have hmem := (array_contains_target_iff_mem_hexproof _ _).mp hcont
  rcases mem_legalTargetsForSlot_permanent_implies_canBeTargetedBy g caster slot sourceId
      stackSelfId priorTargetSlots chosenXOverride tid hmem with ⟨o, hbf, hid, htgt⟩
  rcases hblk o hbf hid with ⟨hhx, hni, hnc, hnt⟩
  rw [canBeTargetedBy_false_of_hasHexproofFrom_opponent g caster o sourceId hhx hni hnc hnt] at htgt
  exact Bool.noConfusion htgt

/-- CR 702.11c / 102.3 / 115.1: `contains (Target.player pid)` on `Game.legalTargetsForSlot`
is `false` whenever `pid` has matching player hexproof against opponent `caster`. -/
theorem legalTargetsForSlot_contains_player_false_of_playerHasHexproof_opponent (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ pid)
    (hnotTeam : g.areTeammates caster pid = false) :
    (g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride).contains
      (Target.player pid) = false := by
  apply Bool.eq_false_iff.mpr
  intro hcont
  have hmem := (array_contains_target_iff_mem_hexproof _ _).mp hcont
  have hcan := mem_legalTargetsForSlot_player_implies_playerCanBeTargetedBy g caster slot
    sourceId stackSelfId priorTargetSlots chosenXOverride pid hmem
  rw [playerCanBeTargetedBy_false_of_playerHasHexproof_opponent g caster pid sourceId
    hhx hne hnotTeam] at hcan
  exact Bool.noConfusion hcan

private theorem cands_of_slot_legal_hx (g : Game) (caster : PlayerId)
    (slot : TargetSlot) (sourceId stackSelfId : Option ObjectId)
    (priorSlots : Array (Array Target)) (chosenXOverride : Option Nat) :
    ∀ t ∈ (let raw := g.legalTargetsForSlot caster slot sourceId stackSelfId priorSlots chosenXOverride
           match slot.groupConstraint? with
           | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
           | none => raw),
      TargetLegalUnderHexproof g caster sourceId t := by
  intro t ht
  cases hgc : slot.groupConstraint? with
  | none =>
    simp only [hgc] at ht
    exact legalTargetsForSlot_legal_hx g caster slot sourceId stackSelfId priorSlots
      chosenXOverride t ht
  | some gc =>
    simp only [hgc] at ht
    exact legalTargetsForSlot_legal_hx g caster slot sourceId stackSelfId priorSlots
      chosenXOverride t (Array.mem_filter.mp ht).1

private theorem list_forIn_opt_unit_preserves_hx {α β : Type} {P : β → Prop}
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

private theorem list_forIn_pushUniqueTarget_preserves_hx {α : Type} {P : Target → Prop}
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

private theorem list_forIn_nested_pushUniqueTarget_preserves_hx {α : Type} {P : Target → Prop}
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
      exact list_forIn_pushUniqueTarget_preserves_hx pushFn hpush (f x).toList id init hinit
        (fun t ht => hf x List.mem_cons_self t (Array.mem_toList_iff.mp ht))
    exact ih _ hinner (fun z hz => hf z (List.mem_cons_of_mem _ hz))

private theorem forIn_two_stage_pushUniqueTarget_preserves_hx {P : Target → Prop}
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
    exact list_forIn_nested_pushUniqueTarget_preserves_hx pushFn hpush _ f #[]
      (fun z hz => by simp at hz)
      (fun si _ t ht => hf si t ht)
  rw [← Array.forIn_toList] at hmem
  exact list_forIn_pushUniqueTarget_preserves_hx pushFn hpush ans.toList Prod.snd _ h1
    (fun p hp => hans p (Array.mem_toList_iff.mp hp)) y hmem

private theorem foldl_append_arrays_preserves_hx {α : Type} {P : α → Prop}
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

private theorem staticSlotCands_preserves_hx (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat)
    (spec' : TargetSpec) (mentions : TargetSlot → Bool) :
    ∀ (si : Nat), ∀ t ∈ (spec'.slots.map fun s =>
      if mentions s then #[]
      else
        let raw := g.legalTargetsForSlot caster s sourceId stackSelfId (chosenXOverride := chosenXOverride)
        match s.groupConstraint? with
        | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
        | none => raw)[si]?.getD #[],
      TargetLegalUnderHexproof g caster sourceId t := by
  intro si t ht
  cases hget : spec'.slots[si]? with
  | none => simp [Array.getElem?_map, hget] at ht
  | some s =>
    simp only [Array.getElem?_map, hget, Option.map_some, Option.getD_some] at ht
    split at ht
    · simp at ht
    · exact cands_of_slot_legal_hx g caster s sourceId stackSelfId #[] chosenXOverride t ht

private theorem candsForSlot_preserves_hx (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat)
    (spec' : TargetSpec) (mentions : TargetSlot → Bool)
    (staticSlotCands : Array (Array Target))
    (hstat : ∀ (si : Nat), ∀ t ∈ staticSlotCands[si]?.getD #[],
      TargetLegalUnderHexproof g caster sourceId t) :
    ∀ (si : Nat) (prior : Array (Array Target)), ∀ t ∈ (match spec'.slots[si]? with
      | none => #[]
      | some s =>
        if !mentions s then staticSlotCands[si]?.getD #[]
        else
          let raw := g.legalTargetsForSlot caster s sourceId stackSelfId prior chosenXOverride
          match s.groupConstraint? with
          | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
          | none => raw),
      TargetLegalUnderHexproof g caster sourceId t := by
  intro si prior t ht
  cases hget : spec'.slots[si]? with
  | none => simp [hget] at ht
  | some s =>
    simp only [hget] at ht
    split at ht
    · exact hstat si t ht
    · exact cands_of_slot_legal_hx g caster s sourceId stackSelfId prior chosenXOverride t ht

private theorem legalTargetsForSpec_go_preserves_hx {P : Target → Prop}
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
            refine list_forIn_opt_unit_preserves_hx (P := fun a => ∀ p ∈ a, P p.2) _ _ ?_ b hloop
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

private theorem legalTargetsForSpec_legal_hx (g : Game) (caster : PlayerId) (spec : TargetSpec)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat) :
    ∀ t ∈ g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride,
      TargetLegalUnderHexproof g caster sourceId t := by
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
      have hraw := legalTargetsForSlot_legal_hx g caster s0 sourceId stackSelfId #[] chosenXOverride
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
          exact foldl_append_arrays_preserves_hx
            (P := TargetLegalUnderHexproof g caster sourceId)
            (spec'.slots.map fun s =>
              let raw := g.legalTargetsForSlot caster s sourceId stackSelfId (chosenXOverride := chosenXOverride)
              match s.groupConstraint? with
              | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
              | none => raw).toList #[]
            (fun y hy => by simp at hy)
            (fun cs hcs => by
              have hcsArr := Array.mem_toList_iff.mp hcs
              rcases Array.mem_map.mp hcsArr with ⟨s, _, rfl⟩
              exact cands_of_slot_legal_hx g caster s sourceId stackSelfId #[] chosenXOverride)
            t hmem
        · simp at hmem
      · split at hmem
        · simp at hmem
        · next ans hgoRes =>
          have hans : ∀ p ∈ ans, TargetLegalUnderHexproof g caster sourceId p.2 :=
            legalTargetsForSpec_go_preserves_hx g caster sourceId spec' _ _ _ _ _ _
              (staticSlotCands_preserves_hx g caster sourceId stackSelfId chosenXOverride spec' _)
              (candsForSlot_preserves_hx g caster sourceId stackSelfId chosenXOverride spec' _ _
                (staticSlotCands_preserves_hx g caster sourceId stackSelfId chosenXOverride spec' _))
              _ 0 #[] none ans (fun p hp => by simp at hp) hgoRes
          exact forIn_two_stage_pushUniqueTarget_preserves_hx hmem
            (fun acc t' hacc ht' => pushUniqueTarget_preserves_hx hacc ht')
            (fun si t' ht' =>
              candsForSlot_preserves_hx g caster sourceId stackSelfId chosenXOverride spec' _ _
                (staticSlotCands_preserves_hx g caster sourceId stackSelfId chosenXOverride spec' _)
                si _ t' ht')
            hans

/-- CR 702.11b,d / 115.1 / 601.2c / 603.3d: For ANY `TargetSpec`, every `Target.permanent tid`
returned by `Game.legalTargetsForSpec` witnesses a battlefield permanent satisfying
`Game.canBeTargetedBy caster o sourceId = true`. -/
theorem mem_legalTargetsForSpec_permanent_implies_canBeTargetedBy (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hmem : Target.permanent tid ∈
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.canBeTargetedBy caster o sourceId = true :=
  (legalTargetsForSpec_legal_hx g caster spec sourceId stackSelfId chosenXOverride
    (Target.permanent tid) hmem).1 tid rfl

/-- CR 702.11c / 115.1 / 601.2c / 603.3d: For ANY `TargetSpec`, every `Target.player pid`
returned by `Game.legalTargetsForSpec` satisfies
`Game.playerCanBeTargetedBy caster pid sourceId = true`. -/
theorem mem_legalTargetsForSpec_player_implies_playerCanBeTargetedBy (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (pid : PlayerId)
    (hmem : Target.player pid ∈
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride) :
    g.playerCanBeTargetedBy caster pid sourceId = true :=
  (legalTargetsForSpec_legal_hx g caster spec sourceId stackSelfId chosenXOverride
    (Target.player pid) hmem).2 pid rfl

/-- CR 702.11b,d / 102.3 / 115.1 / 601.2c / 603.3d: An opponent-blocked hexproof / `hexproof
from [quality]` permanent never belongs to `Game.legalTargetsForSpec`. -/
theorem not_mem_legalTargetsForSpec_permanent_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.ignoresHexproofAndWard o = false ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent tid ∉
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride := by
  intro hmem
  rcases mem_legalTargetsForSpec_permanent_implies_canBeTargetedBy g caster spec sourceId
      stackSelfId chosenXOverride tid hmem with ⟨o, hbf, hid, htgt⟩
  rcases hblk o hbf hid with ⟨hhx, hni, hnc, hnt⟩
  rw [canBeTargetedBy_false_of_hasHexproofFrom_opponent g caster o sourceId hhx hni hnc hnt] at htgt
  exact Bool.noConfusion htgt

/-- CR 702.11b,d / 102.3 / 115.1 / 601.2c / 603.3d: Under `DistinctObjectIds g.objects`, a
battlefield permanent `o` with matching hexproof (unconditional or quality-filtered) never
appears as `Target.permanent o.id` in an opponent's `Game.legalTargetsForSpec`. -/
theorem not_mem_legalTargetsForSpec_permanent_of_distinctIds_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield)
    (hhx : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true)
    (hnotIgn : g.ignoresHexproofAndWard o = false)
    (hnotCtrl : g.controlledBy o caster = false)
    (hnotTeam : (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent o.id ∉
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride := by
  apply not_mem_legalTargetsForSpec_permanent_of_hasHexproofFrom_opponent
  intro x hxbf hxid
  rw [battlefield_eq_of_distinctIds_hexproof hdist hbf hxbf hxid]
  exact ⟨hhx, hnotIgn, hnotCtrl, hnotTeam⟩

/-- CR 702.11c / 102.3 / 115.1 / 601.2c / 603.3d: An opponent-blocked player with hexproof
never belongs to `Game.legalTargetsForSpec`. -/
theorem not_mem_legalTargetsForSpec_player_of_playerHasHexproof_opponent (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ pid)
    (hnotTeam : g.areTeammates caster pid = false) :
    Target.player pid ∉
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride := by
  intro hmem
  have hcan := mem_legalTargetsForSpec_player_implies_playerCanBeTargetedBy g caster spec
    sourceId stackSelfId chosenXOverride pid hmem
  rw [playerCanBeTargetedBy_false_of_playerHasHexproof_opponent g caster pid sourceId
    hhx hne hnotTeam] at hcan
  exact Bool.noConfusion hcan

/-- CR 702.11b,d / 601.2c: An opponent's spell or effect cannot legally target a permanent
protected by hexproof / `hexproof from [quality]` in `Game.legalTargets`. -/
theorem not_mem_legalTargets_permanent_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (effect : Effect) (sourceId : Option ObjectId := none) (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.ignoresHexproofAndWard o = false ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent tid ∉ g.legalTargets caster effect sourceId :=
  not_mem_legalTargetsForSpec_permanent_of_hasHexproofFrom_opponent g caster
    effect.effectiveTargetSpec sourceId none none tid hblk

/-- CR 702.11c / 601.2c: An opponent's spell or effect cannot legally target a player with
hexproof in `Game.legalTargets`. -/
theorem not_mem_legalTargets_player_of_playerHasHexproof_opponent (g : Game)
    (caster : PlayerId) (effect : Effect) (sourceId : Option ObjectId := none) (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ pid)
    (hnotTeam : g.areTeammates caster pid = false) :
    Target.player pid ∉ g.legalTargets caster effect sourceId :=
  not_mem_legalTargetsForSpec_player_of_playerHasHexproof_opponent g caster
    effect.effectiveTargetSpec sourceId none none pid hhx hne hnotTeam

/-- CR 702.11b,d / 303.4a: An opponent's Aura spell being cast cannot legally target a
permanent protected by hexproof / `hexproof from [quality]` (`Game.legalAuraTargets`). -/
theorem not_mem_legalAuraTargets_permanent_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (aura : CardDef) (sourceId : Option ObjectId := none)
    (tcs : Array TextChange := #[]) (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.ignoresHexproofAndWard o = false ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent tid ∉ g.legalAuraTargets caster aura sourceId tcs :=
  not_mem_legalTargetsForSpec_permanent_of_hasHexproofFrom_opponent g caster
    (auraTargetSpec aura tcs) sourceId none none tid hblk

/-- CR 702.11b,d / 303.4a: An opponent's Aura object being cast cannot legally target a
permanent protected by hexproof / `hexproof from [quality]` (`Game.legalAuraTargetsOf`). -/
theorem not_mem_legalAuraTargetsOf_permanent_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (obj : GameObject) (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? (some obj.id)) = true ∧
      g.ignoresHexproofAndWard o = false ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent tid ∉ g.legalAuraTargetsOf caster obj :=
  not_mem_legalTargetsForSpec_permanent_of_hasHexproofFrom_opponent g caster
    (g.auraTargetSpecOf obj) (some obj.id) none none tid hblk

/-- CR 702.11c / 303.4a: An opponent's Aura spell being cast (e.g. a Curse with `"Enchant
player"`) cannot legally target a player with hexproof (`Game.legalAuraTargets`). -/
theorem not_mem_legalAuraTargets_player_of_playerHasHexproof_opponent (g : Game)
    (caster : PlayerId) (aura : CardDef) (sourceId : Option ObjectId := none)
    (tcs : Array TextChange := #[]) (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ pid)
    (hnotTeam : g.areTeammates caster pid = false) :
    Target.player pid ∉ g.legalAuraTargets caster aura sourceId tcs :=
  not_mem_legalTargetsForSpec_player_of_playerHasHexproof_opponent g caster
    (auraTargetSpec aura tcs) sourceId none none pid hhx hne hnotTeam

/-- CR 702.11c / 303.4a: An opponent's Aura object being cast (e.g. a Curse with `"Enchant
player"`) cannot legally target a player with hexproof (`Game.legalAuraTargetsOf`). -/
theorem not_mem_legalAuraTargetsOf_player_of_playerHasHexproof_opponent (g : Game)
    (caster : PlayerId) (obj : GameObject) (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? (some obj.id)) = true)
    (hne : caster ≠ pid)
    (hnotTeam : g.areTeammates caster pid = false) :
    Target.player pid ∉ g.legalAuraTargetsOf caster obj :=
  not_mem_legalTargetsForSpec_player_of_playerHasHexproof_opponent g caster
    (g.auraTargetSpecOf obj) (some obj.id) none none pid hhx hne hnotTeam

/-- CR 702.11b,d / 603.3d: An opponent's triggered ability cannot legally target a permanent
protected by hexproof / `hexproof from [quality]` (`Game.legalTriggerTargets`). -/
theorem not_mem_legalTriggerTargets_permanent_of_hasHexproofFrom_opponent (g : Game)
    (p : PlayerId) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none) (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.ignoresHexproofAndWard o = false ∧
      g.controlledBy o p = false ∧
      (g.controllerOf o).any (g.areTeammates · p) = false) :
    Target.permanent tid ∉ g.legalTriggerTargets p ab sourceId stackSelfId :=
  not_mem_legalTargetsForSpec_permanent_of_hasHexproofFrom_opponent g p ab.targetSpec
    sourceId stackSelfId none tid hblk

/-- CR 702.11c / 603.3d: An opponent's triggered ability cannot legally target a player with
hexproof (`Game.legalTriggerTargets`). -/
theorem not_mem_legalTriggerTargets_player_of_playerHasHexproof_opponent (g : Game)
    (p : PlayerId) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none) (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : p ≠ pid)
    (hnotTeam : g.areTeammates p pid = false) :
    Target.player pid ∉ g.legalTriggerTargets p ab sourceId stackSelfId :=
  not_mem_legalTargetsForSpec_player_of_playerHasHexproof_opponent g p ab.targetSpec
    sourceId stackSelfId none pid hhx hne hnotTeam

private theorem filterMap_mapIdx_eq_empty_of_all_none_hx {α β : Type} (xs : Array α)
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

/-- CR 702.11b–d / 608.2b: If a spell or ability has a non-empty `TargetSpec` and a non-empty
list of announced `targets`, and every announced target is either an opponent-blocked hexproof /
`hexproof from [quality]` permanent or an opponent-blocked hexproof player, then every announced
target is illegal (`Game.targetsAllIllegalForSpec ... = true`, causing CR 608.2b fizzling
regardless of group constraints or skipped optional slots). -/
theorem targetsAllIllegalForSpec_of_all_hexproof_targets (g : Game) (controller : PlayerId)
    (spec : TargetSpec) (targets : Array Target)
    (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (hspec : spec.isEmpty = false)
    (htgts : targets.isEmpty = false)
    (hall : ∀ t ∈ targets,
      (∃ tid, t = Target.permanent tid ∧
        ∀ o ∈ g.battlefield, o.id = tid →
          g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
          g.ignoresHexproofAndWard o = false ∧
          g.controlledBy o controller = false ∧
          (g.controllerOf o).any (g.areTeammates · controller) = false) ∨
      (∃ pid, t = Target.player pid ∧
        g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true ∧
        controller ≠ pid ∧
        g.areTeammates controller pid = false)) :
    g.targetsAllIllegalForSpec controller spec targets skippedOptionalSlots sourceId stackSelfId =
      true := by
  have hslotFalse : ∀ (slot : TargetSlot) (announced : Array (Array Target)) (t : Target),
      ((∃ tid, t = Target.permanent tid ∧
          ∀ o ∈ g.battlefield, o.id = tid →
            g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
            g.ignoresHexproofAndWard o = false ∧
            g.controlledBy o controller = false ∧
            (g.controllerOf o).any (g.areTeammates · controller) = false) ∨
        (∃ pid, t = Target.player pid ∧
          g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true ∧
          controller ≠ pid ∧
          g.areTeammates controller pid = false)) →
      (g.legalTargetsForSlot controller slot sourceId stackSelfId announced).contains t = false := by
    intro slot announced t ht
    rcases ht with ⟨tid, rfl, hblk⟩ | ⟨pid, rfl, hhx, hne, hnt⟩
    · exact legalTargetsForSlot_contains_permanent_false_of_hasHexproofFrom_opponent g controller
        slot sourceId stackSelfId announced none tid hblk
    · exact legalTargetsForSlot_contains_player_false_of_playerHasHexproof_opponent g controller
        slot sourceId stackSelfId announced none pid hhx hne hnt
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
    apply filterMap_mapIdx_eq_empty_of_all_none_hx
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

/-- CR 702.11b,d / 608.2b: Under `DistinctObjectIds g.objects`, if an opponent's spell or
ability has a single announced target `Target.permanent o.id` for a permanent `o` that has
gained matching hexproof before resolution, `Game.targetsAllIllegalForSpec` returns `true`
(causing CR 608.2b fizzling). -/
theorem targetsAllIllegalForSpec_singleton_permanent_of_distinctIds_hasHexproofFrom_opponent
    (g : Game) (controller : PlayerId) (spec : TargetSpec)
    (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (hspec : spec.isEmpty = false)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield)
    (hhx : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true)
    (hnotIgn : g.ignoresHexproofAndWard o = false)
    (hnotCtrl : g.controlledBy o controller = false)
    (hnotTeam : (g.controllerOf o).any (g.areTeammates · controller) = false) :
    g.targetsAllIllegalForSpec controller spec #[Target.permanent o.id]
      skippedOptionalSlots sourceId stackSelfId = true := by
  apply targetsAllIllegalForSpec_of_all_hexproof_targets g controller spec #[Target.permanent o.id]
    skippedOptionalSlots sourceId stackSelfId hspec rfl
  intro t ht
  rw [← Array.mem_toList_iff] at ht
  simp only [List.mem_singleton] at ht
  left
  refine ⟨o.id, ht, fun x hxbf hxid => ?_⟩
  rw [battlefield_eq_of_distinctIds_hexproof hdist hbf hxbf hxid]
  exact ⟨hhx, hnotIgn, hnotCtrl, hnotTeam⟩

/-- CR 702.11c / 608.2b: If an opponent's spell or ability has a single announced target
`Target.player pid` for a player `pid` who gained hexproof before resolution,
`Game.targetsAllIllegalForSpec` returns `true` (causing CR 608.2b fizzling). -/
theorem targetsAllIllegalForSpec_singleton_player_of_playerHasHexproof_opponent
    (g : Game) (controller : PlayerId) (spec : TargetSpec)
    (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (hspec : spec.isEmpty = false) (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : controller ≠ pid)
    (hnotTeam : g.areTeammates controller pid = false) :
    g.targetsAllIllegalForSpec controller spec #[Target.player pid]
      skippedOptionalSlots sourceId stackSelfId = true := by
  apply targetsAllIllegalForSpec_of_all_hexproof_targets g controller spec #[Target.player pid]
    skippedOptionalSlots sourceId stackSelfId hspec rfl
  intro t ht
  rw [← Array.mem_toList_iff] at ht
  simp only [List.mem_singleton] at ht
  right
  exact ⟨pid, ht, hhx, hne, hnotTeam⟩

/-- CR 702.11b–d / 608.2b: A targeted resolving effect (`effect.requiresTarget = true`,
non-empty `effectiveTargetSpec`) with non-empty `targets` all pointing to opponent-blocked
hexproof permanents or players has all targets illegal (`Game.sequenceAllTargetsIllegal ... =
true`). -/
theorem sequenceAllTargetsIllegal_of_all_hexproof_targets (g : Game) (controller : PlayerId)
    (effect : Effect) (targets : Array Target) (sourceId : Option ObjectId := none)
    (hreq : effect.requiresTarget = true)
    (hspec : effect.effectiveTargetSpec.isEmpty = false)
    (htgts : targets.isEmpty = false)
    (hall : ∀ t ∈ targets,
      (∃ tid, t = Target.permanent tid ∧
        ∀ o ∈ g.battlefield, o.id = tid →
          g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
          g.ignoresHexproofAndWard o = false ∧
          g.controlledBy o controller = false ∧
          (g.controllerOf o).any (g.areTeammates · controller) = false) ∨
      (∃ pid, t = Target.player pid ∧
        g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true ∧
        controller ≠ pid ∧
        g.areTeammates controller pid = false)) :
    g.sequenceAllTargetsIllegal controller effect targets sourceId = true := by
  unfold sequenceAllTargetsIllegal
  have hallIll := targetsAllIllegalForSpec_of_all_hexproof_targets g controller
    effect.effectiveTargetSpec targets g.resolvingSkippedSlots sourceId
    (g.resolvingAbility.orElse (fun _ => g.resolvingSpell)) hspec htgts hall
  simp only [hreq, htgts, hallIll, Bool.and_false, Bool.not_false, Bool.true_and, Bool.or_true]

/-! ### 8. CR 113.6 / 115.10a / 301.5c / 303.4f / 702.11b — Off-Battlefield & Non-Targeted Scope -/

/-- CR 113.6 / 702.11b: Permanent hexproof functions only on the battlefield; a discardable
card in a player's graveyard matching `pred` remains a legal `Target.card` target in
`Game.legalGraveyardCardTargets` even if it has printed or evaluated hexproof. -/
theorem mem_legalGraveyardCardTargets_of_hexproof (g : Game) (p : PlayerId) (pl : Player)
    (pred : GameObject → Bool) (id : ObjectId) (o : GameObject)
    (hpl : g.findPlayer? p = some pl)
    (hgy : id ∈ pl.graveyard)
    (hfind : g.findObject? id = some o)
    (hdisc : isDiscardableCard o = true)
    (hpred : pred o = true)
    (_hhx : KeywordAbility.hasHexproof o.printed.keywords = true ∨ g.hasHexproof o = true) :
    Target.card o.id ∈ g.legalGraveyardCardTargets p pred := by
  unfold legalGraveyardCardTargets
  simp only [hpl, Option.map_some, Option.getD_some]
  apply Array.mem_filterMap.mpr
  refine ⟨id, hgy, ?_⟩
  simp [hfind, hdisc, hpred]

/-- CR 113.6 / 702.11b: Permanent hexproof functions only on the battlefield; a spell on the
stack matching `pred` (and distinct from `selfId`) remains a legal `Target.card` target in
`Game.legalStackSpellTargets` even if it has printed or evaluated hexproof. -/
theorem mem_legalStackSpellTargets_of_hexproof (g : Game) (pred : GameObject → Bool)
    (excludeId : Option ObjectId := none) (e : StackEntry) (o : GameObject)
    (hstk : e ∈ g.stack)
    (hfind : g.findObject? e.objectId = some o)
    (hnoAb : o.abilityEffect.isNone = true)
    (hnoTr : o.triggeredAbility.isNone = true)
    (hself : (some o.id != excludeId.orElse (fun _ => g.proposedSpell.map (·.spellId))) = true)
    (hpred : pred o = true)
    (_hhx : KeywordAbility.hasHexproof o.printed.keywords = true ∨ g.hasHexproof o = true) :
    Target.card o.id ∈ g.legalStackSpellTargets pred excludeId := by
  unfold legalStackSpellTargets stackSpells
  apply Array.mem_map.mpr
  refine ⟨o, ?_, rfl⟩
  apply Array.mem_filterMap.mpr
  refine ⟨e, hstk, ?_⟩
  simp only [hfind, hnoAb, hnoTr, hself, hpred, Bool.and_self, ↓reduceIte]

/-- CR 115.10a / 303.4f / 702.11b: Non-targeted Aura attachment legality (`Game.auraObjCanEnchant`
for a default `"Enchant creature"` Aura with `effectiveEnchantRestriction? = none`) does not
check hexproof; an Aura put onto the battlefield without being cast may attach to an opponent's
hexproof creature that is on the battlefield and lacks protection from the Aura. -/
theorem auraObjCanEnchant_default_of_hexproof (g : Game) (host auraObj : GameObject)
    (hnoRes : g.effectiveEnchantRestriction? auraObj = none)
    (hbf : host.isOnBattlefield = true)
    (hnoProt : g.protectedFromAura host auraObj = false)
    (hcr : g.isCreature host = true)
    (_hhx : g.hasHexproofFrom host (some auraObj) = true) :
    g.auraObjCanEnchant host auraObj = true := by
  unfold auraObjCanEnchant
  simp [hnoRes, hbf, hnoProt, hcr]

/-- CR 115.10a / 303.4f / 702.11b: Non-targeted Aura attachment legality (`Game.auraObjCanEnchant`
for an Aura with an explicit `.object zs pred` enchant restriction targeting the battlefield)
does not check hexproof; a hexproof battlefield permanent matching `pred` and lacking
protection from the Aura can be enchanted without targeting (e.g., when an Aura enters the
battlefield without being cast). -/
theorem auraObjCanEnchant_object_of_hexproof (g : Game) (host auraObj : GameObject)
    (slot : TargetSlot) (zs : ZoneSetSpec) (pred : ObjectPred)
    (hres : g.effectiveEnchantRestriction? auraObj = some slot)
    (hdom : slot.domain = .object zs pred)
    (hzone : zs.zones.isEmpty = true ∨ zs.zones.contains .battlefield = true)
    (hbf : host.isOnBattlefield = true)
    (hnoProt : g.protectedFromAura host auraObj = false)
    (hpred : g.evalStaticPredFull auraObj (g.you auraObj) host pred = true)
    (_hhx : g.hasHexproofFrom host (some auraObj) = true) :
    g.auraObjCanEnchant host auraObj = true := by
  unfold auraObjCanEnchant
  simp only [hres, hdom, hbf, hnoProt, hpred, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.and_true]
  rcases hzone with hemp | hcont
  · simp [hemp]
  · simp [hcont]

/-- CR 115.10a / 303.4f / 702.11b: Non-targeted attachment via `Game.canAttachSourceTo`
permits attaching a non-creature, non-battle Aura to a hexproof battlefield permanent whenever
`Game.auraObjCanEnchant host auraObj = true`. -/
theorem canAttachSourceTo_aura_of_hexproof (g : Game) (auraObj host : GameObject)
    (hauraBf : auraObj.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : (auraObj.id != host.id) = true)
    (hnotCr : g.isCreature auraObj = false)
    (hnotBat : g.isBattle auraObj = false)
    (haura : g.isAura auraObj = true)
    (hnotEq : g.isEquipment auraObj = false)
    (hnotFort : g.isFortification auraObj = false)
    (hcan : g.auraObjCanEnchant host auraObj = true)
    (_hhx : g.hasHexproofFrom host (some auraObj) = true) :
    g.canAttachSourceTo auraObj host = true := by
  unfold canAttachSourceTo
  simp [hauraBf, hhostBf, hne, hnotCr, hnotBat, haura, hnotEq, hnotFort, hcan]

/-- CR 115.10a / 301.5c / 702.11b: Non-targeted Equipment attachment legality
(`Game.canAttachEquipmentTo`, e.g., an effect attaching an Equipment without targeting) does
not check hexproof, unlike Protection (CR 702.16d). -/
theorem canAttachEquipmentTo_of_hexproof (g : Game) (eq host : GameObject)
    (heqBf : eq.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : (eq.id != host.id) = true)
    (heq : g.isEquipment eq = true)
    (hcr : g.isCreature host = true)
    (hnotCr : g.isCreature eq = false)
    (hnotBat : g.isBattle eq = false)
    (hnoProt : g.protectedFrom host eq = false)
    (_hhx : g.hasHexproofFrom host (some eq) = true) :
    g.canAttachEquipmentTo eq host = true := by
  unfold canAttachEquipmentTo
  simp [heqBf, hhostBf, hne, heq, hcr, hnotCr, hnotBat, hnoProt]

/-- CR 115.10a / 301.5c / 702.11b: Non-targeted attachment via `Game.canAttachSourceTo`
permits attaching a non-creature, non-battle, non-Aura Equipment to a hexproof creature
without protection from it. -/
theorem canAttachSourceTo_equipment_of_hexproof (g : Game) (eq host : GameObject)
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
    (_hhx : g.hasHexproofFrom host (some eq) = true) :
    g.canAttachSourceTo eq host = true := by
  unfold canAttachSourceTo
  simp [heqBf, hhostBf, hne, hnotCr, hnotBat, hnotAura, heq, hnotFort, hcr, hnoProt]

end Game
end Mtg.Engine
