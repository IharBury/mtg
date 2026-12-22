import Mtg.Engine.Game.Costs
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.LayersLayer6Clean
import Mtg.Engine.Proofs.ManaCost
import Mtg.Engine.Proofs.RulesAffinityLayer6

/-!
# CR 702.41 Affinity Cost-Reduction, Permanent-Count & Stack-Scope Proofs (`Mtg.Engine.Proofs.RulesAffinity`)

Re-exports `Mtg.Engine.Proofs.RulesAffinityLayer6` (CR 702.41a AST / `ParamKeywordTag.affinity`
metadata & parsing / `KeywordTag` matching / `KeywordAbility.expand` / Layer-3 text-change
functoriality, CR 702.41b cumulative keyword multiplicity across identical and distinct filters,
CR 122.1b absence of affinity counters, and CR 613.1f Layer-6 / LKI / snapshot consistency) and
proves the full CR 702.41a–b runtime spell-cost-reduction semantics (`Game/Costs.lean`,
`Game/Layers/EvalExprCore.lean`, `Game/EvalExpr.lean`, `Game/State/Core.lean`, `Mana.lean`):

- **CR 702.41a / CR 109.2 / CR 205.4a / CR 105.2 / CR 109.5 / CR 110.1 / CR 111.1 / CR 102.3 /
  CR 702.26b (Battlefield permanent counting & control/zone/phasing exclusion)**:
  - Exact membership characterization of `Game.battlefield`: phased-in battlefield permanents
    only, excluding phased-out permanents (CR 702.26b) while including both card and token
    permanents on the battlefield (CR 110.1 / 111.1).
  - Exact `EvalExpr.evalValue` evaluations (under `EvalExpr.fullOps`) of
    `affinityFilterReduction` for canonical Affinity filter shapes:
    - CR 109.2 card-type/subtype permanent filters: `Affinity for [card type]` (artifacts,
      creatures, planeswalkers, enchantments, lands, etc.), `Affinity for [subtype]` (Islands,
      Plains, Forests, Elves, Birds, Towns, Auras, Allies, Slivers, Vulcans, etc.), and
      compound two-type Affinity (`Affinity for artifact creatures`),
    - explicit `{ zones := .battlefield }` supertype (CR 205.4a) and color (CR 105.2 via
      `EvalExpr.viewColors`) filters: `Affinity for [supertype]` and `Affinity for [color]`.
  - General upper bound for any non-phased, non-hoistable battlefield `[basePred, .controlledBy .you]`
    filter: counts at most the phased-in battlefield permanents controlled by the living caster
    `selfEnv.controller`, yielding `0` on an empty battlefield (CR 110.1), `0` when the engine's
    `Game.stillInGame` (`!lost && !leftTheGame`) conjunct is false (CR 702.41a / 109.5), and `0`
    whenever all battlefield permanents are controlled by opponents or teammates (CR 102.3 / 109.5).
- **CR 702.41a & CR 702.41b (`foldSelfSpellCostMods`, `KeywordAbility.expandAll`, and
  `Game.evalSpellCostMods`)**:
  - Exact additivity of `foldSelfSpellCostMods` across static-ability arrays and expanded
    keyword arrays.
  - Each target-free `KeywordAbility.affinityCostMod forWhat` (and each target-free
    `KeywordAbility.affinity forWhat` instance in `faceKws`) adds
    `affinityFilterReduction g selfEnv forWhat` to the spell's generic cost reduction while
    leaving cost increases and colored mana reductions untouched.
  - Cumulative multi-instance additivity (CR 702.41b): exact closed forms for both `k`
    identical instances (`k * affinityFilterReduction g selfEnv forWhat`) and arbitrary arrays
    of distinct Affinity filters `fs.map KeywordAbility.affinity` (including two distinct
    instances `f1`, `f2` summing `affinityFilterReduction g selfEnv f1 + affinityFilterReduction g selfEnv f2`).
  - General lower bound: for any spell and board state,
    `(g.evalSpellCostMods ...).reduction ≥ affinityReductionSum g selfEnv (g.currentKeywords spellObj) + affinityReductionSum g selfEnv (g.staticSpellKeywordGrants caster spellObj) + affinityReductionSum g selfEnv (g.matchingNextSpellKeywords caster spellObj)`,
    combining printed/Layer-6 instances, static spell grants (`"Spells you cast have affinity for ..."`),
    and next-spell grants (`"the next noncreature spell you cast this turn has affinity for ..."`)
    cumulatively (CR 702.41b).
  - Exact CR 702.41a explicit static-wording equivalence: replacing `.affinity forWhat` on a
    spell with its explicit static ability `KeywordAbility.affinityCostMod forWhat`
    (`"This spell costs {1} less to cast for each [text] you control."`) produces the exact
    same `foldSelfSpellCostMods`, `evalSpellCostMods`, and `playManaCost`.
  - Stack-only / peer-battlefield independence (CR 702.41a): `affinityCostMod _` (`.thisSpell`)
    on a battlefield permanent or command-zone object has zero effect on other spells' costs in
    `evalSpellCostMods`'s peer loop.
  - CR 708.2 / 708.4 face-down spell cost masking (`face.name = ""` yields empty
    `currentKeywords`/`staticAbilities` and `reduction = 0` on a clean board), CR 613.1a,c,f
    face-up exile printed-keyword retention (`affinityEvalSpellObj_exile_faceUp_affinity` for
    `card.zone = .exile`, `face.name ≠ ""`), and CR 702.41a–b face-up exile casting reduction
    (`evalSpellCostMods_exile_faceUp_reduction_ge_affinity`).
- **CR 601.2f / CR 118.7 / CR 118.7a / CR 118.9d / CR 107.3 / CR 107.4b,d / CR 118.5 / CR 202.1b,3
  (`ManaCost`, `Game.applyCastCostReductions`, `Game.playManaCost`, and mana value invariance)**:
  - Generic-only reduction via `ManaCost.reduceGeneric`, preserving every non-numeric-`.generic`
    `ManaSymbol` in order (colored, `{C}`, hybrid, twobrid, Phyrexian, and unsubstituted `.x`;
    chosen `{X}` is substituted into numeric generic mana before reduction per CR 107.3 /
    107.4b / 601.2f), additive composition across multiple Affinity instances (CR 702.41b),
    and `{0}` normalization via `ManaCost.afterReduction` (CR 107.4d / 118.5 / 118.7 / 202.1b).
  - Exact `applyCastCostReductions` and `playManaCost` closed forms for normal casts,
    additional costs / taxes / commander tax, `{X}` substitution, and explicit alternative
    costs (CR 118.9d), plus explicit static-wording equivalence at `playManaCost`.
  - `CardDef.manaValue` and `Game.actualCastManaValue` invariance under Affinity keywords
    (CR 202.3 / CR 118.7).
-/

namespace Mtg.Engine

/-! ### 5. CR 702.41a / CR 109.2 / CR 205.4a / CR 105.2 / CR 109.5 / CR 110.1 / CR 111.1 / CR 102.3 / CR 702.26b — Battlefield Permanent Counting -/

namespace Game

/-- CR 110.1 / CR 702.26b: An object belongs to `g.battlefield` if and only if it belongs to
`g.zoneObjects .battlefield` and is not phased out. -/
theorem mem_battlefield_iff_af (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 702.26b: Phased-out permanents are excluded from `g.battlefield` and therefore are never
counted by battlefield Affinity filters. -/
theorem not_mem_battlefield_of_phasedOut_af (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_af]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

/-- Exact generic cost reduction contributed by a single CR 702.41a Affinity filter `forWhat`
under `(g, selfEnv)`: `(EvalExpr.evalValue g selfEnv (.aggregate .count .one (.inZones forWhat.zones forWhat.pred))).toNat`. -/
def affinityFilterReduction (g : Game) (selfEnv : EvalEnv) (forWhat : ObjectFilter) : Nat :=
  (EvalExpr.evalValue g selfEnv
    (.aggregate .count .one (.inZones forWhat.zones forWhat.pred))).toNat

/-- Total generic cost reduction contributed by all target-free Affinity instances in `ks`
under `(g, selfEnv)` (CR 702.41a–b). -/
def affinityReductionSum (g : Game) (selfEnv : EvalEnv) (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun acc k =>
    match k with
    | .affinity f => if !f.mentionsTarget then acc + affinityFilterReduction g selfEnv f else acc
    | _ => acc) 0

private theorem fullOps_ok (o : GameObject) : EvalExpr.fullOps.ok o = true := rfl

/-- CR 702.41a / CR 109.2 / CR 109.5 / CR 110.1 / CR 702.26b: `Affinity for [card type]`
(e.g., artifacts, creatures, planeswalkers, enchantments, lands) reduces the spell's generic
cost by the exact number of phased-in battlefield permanents of type `ct` controlled by the
living caster `selfEnv.controller`. -/
theorem affinityFilterReduction_hasType_you (g : Game) (selfEnv : EvalEnv) (ct : CardType)
    (hlb : selfEnv.lookBackState? = none) (hlki : selfEnv.lkiObjects = #[]) :
    affinityFilterReduction g selfEnv
        { zones := .battlefield, pred := .all #[.hasType ct, .controlledBy .you] } =
      (g.battlefield.filter (fun o =>
        g.hasType o ct && (g.stillInGame selfEnv.controller && g.controlledBy o selfEnv.controller))).size := by
  unfold affinityFilterReduction EvalExpr.evalValue
  rw [EvalExpr.evalValueWith_aggregate_count_battlefield_hasType_you EvalExpr.fullOps g selfEnv ct
    hlb hlki fullOps_ok]
  rfl

/-- CR 702.41a / CR 109.2 / CR 109.5 / CR 110.1 / CR 702.26b: `Affinity for [subtype]`
(e.g., Islands, Plains, Forests, Elves, Birds, Towns, Auras, Allies, Slivers, Vulcans) reduces
the spell's generic cost by the exact number of phased-in battlefield permanents with subtype
`sub` controlled by the living caster `selfEnv.controller`. -/
theorem affinityFilterReduction_hasSubtype_you (g : Game) (selfEnv : EvalEnv) (sub : CardSubtype)
    (hlb : selfEnv.lookBackState? = none) (hlki : selfEnv.lkiObjects = #[]) :
    affinityFilterReduction g selfEnv
        { zones := .battlefield, pred := .all #[.hasSubtype (.literal sub), .controlledBy .you] } =
      (g.battlefield.filter (fun o =>
        g.hasSubtype o sub && (g.stillInGame selfEnv.controller && g.controlledBy o selfEnv.controller))).size := by
  unfold affinityFilterReduction EvalExpr.evalValue
  rw [EvalExpr.evalValueWith_aggregate_count_battlefield_hasSubtype_you EvalExpr.fullOps g selfEnv sub
    hlb hlki fullOps_ok]
  rfl

/-- CR 702.41a / CR 109.2 / CR 109.5 / CR 110.1 / CR 702.26b: Compound two-type Affinity
(e.g., `Affinity for artifact creatures`) reduces the spell's generic cost by the exact number
of phased-in battlefield permanents having both `ct1` and `ct2` controlled by the living caster
`selfEnv.controller`. -/
theorem affinityFilterReduction_twoTypes_you (g : Game) (selfEnv : EvalEnv) (ct1 ct2 : CardType)
    (hlb : selfEnv.lookBackState? = none) (hlki : selfEnv.lkiObjects = #[]) :
    affinityFilterReduction g selfEnv
        { zones := .battlefield, pred := .all #[.hasType ct1, .hasType ct2, .controlledBy .you] } =
      (g.battlefield.filter (fun o =>
        g.hasType o ct1 && g.hasType o ct2 &&
          (g.stillInGame selfEnv.controller && g.controlledBy o selfEnv.controller))).size := by
  unfold affinityFilterReduction EvalExpr.evalValue
  rw [EvalExpr.evalValueWith_aggregate_count_battlefield_twoTypes_you EvalExpr.fullOps g selfEnv
    ct1 ct2 hlb hlki fullOps_ok]
  rfl

/-- CR 702.41a / CR 205.4a / CR 110.1 / CR 109.5 / CR 702.26b: Under the explicit
`{ zones := .battlefield }` filter, `Affinity for [supertype]` reduces the spell's generic cost
by the exact number of phased-in battlefield permanents with supertype `sup` controlled by the
living caster `selfEnv.controller`. -/
theorem affinityFilterReduction_hasSupertype_you (g : Game) (selfEnv : EvalEnv) (sup : Supertype)
    (hlb : selfEnv.lookBackState? = none) (hlki : selfEnv.lkiObjects = #[]) :
    affinityFilterReduction g selfEnv
        { zones := .battlefield, pred := .all #[.hasSupertype sup, .controlledBy .you] } =
      (g.battlefield.filter (fun o =>
        (g.supertypes o).contains sup &&
          (g.stillInGame selfEnv.controller && g.controlledBy o selfEnv.controller))).size := by
  unfold affinityFilterReduction EvalExpr.evalValue
  rw [EvalExpr.evalValueWith_aggregate_count_battlefield_hasSupertype_you EvalExpr.fullOps g selfEnv
    sup hlb hlki fullOps_ok]
  rfl

/-- CR 702.41a / CR 105.2 / CR 110.1 / CR 109.5 / CR 702.26b: Under the explicit
`{ zones := .battlefield }` filter and `EvalExpr.viewColors`, `Affinity for [color]` reduces the
spell's generic cost by the exact number of phased-in battlefield permanents of color `c`
controlled by the living caster `selfEnv.controller`. -/
theorem affinityFilterReduction_hasColor_you (g : Game) (selfEnv : EvalEnv) (c : Color)
    (hlb : selfEnv.lookBackState? = none) (hlki : selfEnv.lkiObjects = #[]) :
    affinityFilterReduction g selfEnv
        { zones := .battlefield, pred := .all #[.hasColor (.literal c), .controlledBy .you] } =
      (g.battlefield.filter (fun o =>
        (EvalExpr.viewColors g (.live o)).contains c &&
          (g.stillInGame selfEnv.controller && g.controlledBy o selfEnv.controller))).size := by
  unfold affinityFilterReduction EvalExpr.evalValue
  rw [EvalExpr.evalValueWith_aggregate_count_battlefield_hasColor_you EvalExpr.fullOps g selfEnv
    c hlb hlki fullOps_ok]
  rfl

/-- CR 702.41a / CR 109.5 / CR 110.1 / CR 702.26b: For any non-phased, non-hoistable battlefield
predicate `basePred`, `affinityFilterReduction` counts at most the phased-in battlefield
permanents controlled by the living caster `selfEnv.controller`. -/
theorem affinityFilterReduction_controlledBy_you_le (g : Game) (selfEnv : EvalEnv)
    (basePred : ObjectPred)
    (hlb : selfEnv.lookBackState? = none) (hlki : selfEnv.lkiObjects = #[])
    (hph : EvalExpr.predMentionsPhasedOut basePred = false)
    (hatt : EvalExpr.attachedToHostExprs basePred = #[])
    (hhoist : EvalExpr.predHasHoistableRefs basePred = false) :
    affinityFilterReduction g selfEnv
        { zones := .battlefield, pred := .all #[basePred, .controlledBy .you] } ≤
      (g.battlefield.filter (fun o =>
        g.stillInGame selfEnv.controller && g.controlledBy o selfEnv.controller)).size :=
  EvalExpr.evalValueWith_aggregate_count_battlefield_controlledBy_you_le EvalExpr.fullOps g selfEnv
    basePred hlb hlki fullOps_ok hph hatt hhoist

/-- CR 702.41a / CR 109.5: When the engine's `g.stillInGame selfEnv.controller` conjunct
(`!lost && !leftTheGame`) is `false`, any non-phased, non-hoistable battlefield `"you control"`
Affinity filter evaluates to `0` (even when permanents remain in `g.battlefield`). -/
theorem affinityFilterReduction_zero_of_not_stillInGame (g : Game) (selfEnv : EvalEnv)
    (basePred : ObjectPred)
    (hlb : selfEnv.lookBackState? = none) (hlki : selfEnv.lkiObjects = #[])
    (hph : EvalExpr.predMentionsPhasedOut basePred = false)
    (hatt : EvalExpr.attachedToHostExprs basePred = #[])
    (hhoist : EvalExpr.predHasHoistableRefs basePred = false)
    (hdead : g.stillInGame selfEnv.controller = false) :
    affinityFilterReduction g selfEnv
        { zones := .battlefield, pred := .all #[basePred, .controlledBy .you] } = 0 := by
  have hle := affinityFilterReduction_controlledBy_you_le g selfEnv basePred hlb hlki hph hatt hhoist
  simp only [hdead, Bool.false_and] at hle
  have hzero : (g.battlefield.filter (fun _ => false)).size = 0 := by simp
  omega

/-- CR 702.41a / CR 110.1: On an empty battlefield (`g.battlefield = #[]`), any non-phased,
non-attached `{ zones := .battlefield }` Affinity filter contributes `0` (cards in hands,
libraries, graveyards, exile, stack, or command zone are not permanents on the battlefield). -/
theorem affinityFilterReduction_zero_of_battlefield_empty (g : Game) (selfEnv : EvalEnv)
    (pred : ObjectPred)
    (hlb : selfEnv.lookBackState? = none) (hlki : selfEnv.lkiObjects = #[])
    (hph : EvalExpr.predMentionsPhasedOut pred = false)
    (hatt : EvalExpr.attachedToHostExprs pred = #[])
    (hbf : g.battlefield = #[]) :
    affinityFilterReduction g selfEnv { zones := .battlefield, pred := pred } = 0 := by
  unfold affinityFilterReduction EvalExpr.evalValue
  rw [EvalExpr.evalValueWith_aggregate_count_battlefield_empty EvalExpr.fullOps g selfEnv pred
    hlb hlki fullOps_ok hph hatt hbf]
  rfl

/-- CR 702.41a / CR 102.3 / CR 109.5: Permanents controlled by opponents or teammates (never
controlled by `selfEnv.controller`) contribute `0` to any non-phased, non-hoistable battlefield
`"you control"` Affinity filter. -/
theorem affinityFilterReduction_zero_of_none_controlled (g : Game) (selfEnv : EvalEnv)
    (basePred : ObjectPred)
    (hlb : selfEnv.lookBackState? = none) (hlki : selfEnv.lkiObjects = #[])
    (hph : EvalExpr.predMentionsPhasedOut basePred = false)
    (hatt : EvalExpr.attachedToHostExprs basePred = #[])
    (hhoist : EvalExpr.predHasHoistableRefs basePred = false)
    (hnone : ∀ o ∈ g.battlefield, g.controlledBy o selfEnv.controller = false) :
    affinityFilterReduction g selfEnv
        { zones := .battlefield, pred := .all #[basePred, .controlledBy .you] } = 0 := by
  have hle := affinityFilterReduction_controlledBy_you_le g selfEnv basePred hlb hlki hph hatt hhoist
  have hflt : (g.battlefield.filter (fun o =>
      g.stillInGame selfEnv.controller && g.controlledBy o selfEnv.controller)).size = 0 := by
    rw [← Array.length_toList, Array.toList_filter]
    have hzero : ∀ xs : List GameObject,
        (∀ o ∈ xs, g.controlledBy o selfEnv.controller = false) →
        (xs.filter (fun o =>
          g.stillInGame selfEnv.controller && g.controlledBy o selfEnv.controller)).length = 0 := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x rest ih =>
        intro h
        simp only [List.filter_cons, h x List.mem_cons_self, Bool.and_false]
        exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact hzero g.battlefield.toList (fun o ho => hnone o (Array.mem_toList_iff.mp ho))
  omega

/-- CR 702.41a / CR 110.1 / CR 111.1: Every phased-in permanent (whether a card or a token,
such as an artifact Treasure token) in `g.battlefield` of type `ct` controlled by the living
caster `selfEnv.controller` contributes at least `1` to `Affinity for [ct]`. -/
theorem affinityFilterReduction_hasType_you_pos_of_mem (g : Game) (selfEnv : EvalEnv)
    (ct : CardType) (o : GameObject)
    (hlb : selfEnv.lookBackState? = none) (hlki : selfEnv.lkiObjects = #[])
    (hlive : g.stillInGame selfEnv.controller = true)
    (hmem : o ∈ g.battlefield) (htype : g.hasType o ct = true)
    (hctrl : g.controlledBy o selfEnv.controller = true) :
    0 < affinityFilterReduction g selfEnv
      { zones := .battlefield, pred := .all #[.hasType ct, .controlledBy .you] } := by
  rw [affinityFilterReduction_hasType_you g selfEnv ct hlb hlki, ← Array.length_toList,
    Array.toList_filter]
  apply List.length_pos_of_mem (a := o)
  rw [List.mem_filter]
  exact ⟨Array.mem_toList_iff.mpr hmem, by simp [htype, hlive, hctrl]⟩

/-! ### 6. CR 702.41a–b — `foldSelfSpellCostMods`, `KeywordAbility.expandAll`, Cumulativity & Explicit Static-Wording Equivalence -/

private def selfCostModStepAf (g : Game) (selfEnv : EvalEnv)
    (acc : Nat × Nat × Array ManaCost × Array ManaCost) (ab : StaticAbility) :
    Nat × Nat × Array ManaCost × Array ManaCost :=
  match ab with
  | .costModifier cond? .thisSpell mod =>
    if !cond?.any Condition.mentionsTarget && cond?.all (EvalExpr.evalCondition g selfEnv) then
      match mod with
      | .increaseGeneric amt =>
        if !amt.mentionsTarget then (acc.1 + (EvalExpr.evalValue g selfEnv amt).toNat, acc.2.1, acc.2.2.1, acc.2.2.2)
        else acc
      | .reduceGeneric amt | .reduceGenericMin amt _ =>
        if !amt.mentionsTarget then (acc.1, acc.2.1 + (EvalExpr.evalValue g selfEnv amt).toNat, acc.2.2.1, acc.2.2.2)
        else acc
      | .reduceMana mc false => (acc.1, acc.2.1, acc.2.2.1.push mc, acc.2.2.2)
      | .reduceMana mc true => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.push mc)
      | .reduceColorOrGeneric col amt =>
        if !amt.mentionsTarget then
          let n := (EvalExpr.evalValue g selfEnv amt).toNat
          if n > 0 then (acc.1, acc.2.1, acc.2.2.1.push { symbols := Array.replicate n (.colored col) }, acc.2.2.2)
          else acc
        else acc
      | .alternativeFree | .alternativeCost _ _ | .increaseManaPerExtraTarget _ | .increaseLife _ => acc
    else acc
  | _ => acc

private theorem selfCostModStepAf_shift (g : Game) (selfEnv : EvalEnv)
    (i0 r0 : Nat) (m0 cm0 : Array ManaCost)
    (acc : Nat × Nat × Array ManaCost × Array ManaCost) (ab : StaticAbility) :
    selfCostModStepAf g selfEnv (i0 + acc.1, r0 + acc.2.1, m0 ++ acc.2.2.1, cm0 ++ acc.2.2.2) ab =
      let res := selfCostModStepAf g selfEnv acc ab
      (i0 + res.1, r0 + res.2.1, m0 ++ res.2.2.1, cm0 ++ res.2.2.2) := by
  cases ab with
  | costModifier cond? tgt mod =>
    cases tgt with
    | thisSpell =>
      unfold selfCostModStepAf
      dsimp only
      by_cases hcond : (!cond?.any Condition.mentionsTarget &&
          cond?.all (EvalExpr.evalCondition g selfEnv)) = true
      · simp only [hcond, ↓reduceIte]
        cases mod with
        | increaseGeneric amt =>
          by_cases hm : (!amt.mentionsTarget) = true <;> simp [hm, Nat.add_assoc]
        | reduceGeneric amt =>
          by_cases hm : (!amt.mentionsTarget) = true <;> simp [hm, Nat.add_assoc]
        | reduceGenericMin amt _ =>
          by_cases hm : (!amt.mentionsTarget) = true <;> simp [hm, Nat.add_assoc]
        | reduceMana mc colOnly =>
          cases colOnly <;> simp only [Array.append_push]
        | reduceColorOrGeneric col amt =>
          by_cases hm : (!amt.mentionsTarget) = true
          · simp only [hm, ↓reduceIte]
            split <;> simp only [Array.append_push]
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        | alternativeFree | alternativeCost _ _ | increaseManaPerExtraTarget _ | increaseLife _ => rfl
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    | _ => rfl
  | _ => rfl

private theorem list_foldl_selfCostModStepAf_shift (g : Game) (selfEnv : EvalEnv)
    (xs : List StaticAbility) (i0 r0 : Nat) (m0 cm0 : Array ManaCost)
    (acc : Nat × Nat × Array ManaCost × Array ManaCost) :
    xs.foldl (selfCostModStepAf g selfEnv) (i0 + acc.1, r0 + acc.2.1, m0 ++ acc.2.2.1, cm0 ++ acc.2.2.2) =
      let res := xs.foldl (selfCostModStepAf g selfEnv) acc
      (i0 + res.1, r0 + res.2.1, m0 ++ res.2.2.1, cm0 ++ res.2.2.2) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons ab rest ih =>
    simp only [List.foldl_cons]
    rw [selfCostModStepAf_shift, ih]

private theorem foldSelfSpellCostMods_eq_list_af (g : Game) (selfEnv : EvalEnv)
    (statics : Array StaticAbility) :
    foldSelfSpellCostMods g selfEnv statics =
      statics.toList.foldl (selfCostModStepAf g selfEnv) (0, 0, #[], #[]) := by
  unfold foldSelfSpellCostMods
  rw [← Array.foldl_toList]
  rfl

private theorem foldSelfSpellCostMods_append_af (g : Game) (selfEnv : EvalEnv)
    (a b : Array StaticAbility) :
    foldSelfSpellCostMods g selfEnv (a ++ b) =
      let ra := foldSelfSpellCostMods g selfEnv a
      let rb := foldSelfSpellCostMods g selfEnv b
      (ra.1 + rb.1, ra.2.1 + rb.2.1, ra.2.2.1 ++ rb.2.2.1, ra.2.2.2 ++ rb.2.2.2) := by
  rw [foldSelfSpellCostMods_eq_list_af, foldSelfSpellCostMods_eq_list_af,
    foldSelfSpellCostMods_eq_list_af, Array.toList_append, List.foldl_append]
  have hshift := list_foldl_selfCostModStepAf_shift g selfEnv b.toList
    (a.toList.foldl (selfCostModStepAf g selfEnv) (0, 0, #[], #[])).1
    (a.toList.foldl (selfCostModStepAf g selfEnv) (0, 0, #[], #[])).2.1
    (a.toList.foldl (selfCostModStepAf g selfEnv) (0, 0, #[], #[])).2.2.1
    (a.toList.foldl (selfCostModStepAf g selfEnv) (0, 0, #[], #[])).2.2.2
    (0, 0, #[], #[])
  simpa using hshift

/-- CR 702.41a: A single target-free `KeywordAbility.affinityCostMod forWhat` contributes `0`
increase, `affinityFilterReduction g selfEnv forWhat` generic reduction, and `#[]` colored mana
reductions in `foldSelfSpellCostMods`. -/
theorem foldSelfSpellCostMods_affinityCostMod (g : Game) (selfEnv : EvalEnv)
    (forWhat : ObjectFilter) (hnt : forWhat.mentionsTarget = false) :
    foldSelfSpellCostMods g selfEnv #[KeywordAbility.affinityCostMod forWhat] =
      (0, affinityFilterReduction g selfEnv forWhat, #[], #[]) := by
  rw [foldSelfSpellCostMods_eq_list_af]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold selfCostModStepAf KeywordAbility.affinityCostMod
  dsimp only [Option.any_none, Option.all_none]
  rw [ValueExpr.mentionsTarget_aggregate_inZones, hnt]
  simp [affinityFilterReduction]

/-- CR 702.41a–b: Appending a target-free `KeywordAbility.affinityCostMod forWhat` to `statics`
increases generic reduction by `affinityFilterReduction g selfEnv forWhat` while leaving cost
increases and colored mana reductions unchanged. -/
theorem foldSelfSpellCostMods_push_affinityCostMod (g : Game) (selfEnv : EvalEnv)
    (forWhat : ObjectFilter) (hnt : forWhat.mentionsTarget = false)
    (statics : Array StaticAbility) :
    foldSelfSpellCostMods g selfEnv (statics.push (KeywordAbility.affinityCostMod forWhat)) =
      let r := foldSelfSpellCostMods g selfEnv statics
      (r.1, r.2.1 + affinityFilterReduction g selfEnv forWhat, r.2.2.1, r.2.2.2) := by
  have hpush : statics.push (KeywordAbility.affinityCostMod forWhat) =
      statics ++ #[KeywordAbility.affinityCostMod forWhat] := by simp
  rw [hpush, foldSelfSpellCostMods_append_af,
    foldSelfSpellCostMods_affinityCostMod g selfEnv forWhat hnt]
  simp

/-- CR 702.41a–b: `k` copies of a target-free `KeywordAbility.affinityCostMod forWhat` contribute
exactly `k * affinityFilterReduction g selfEnv forWhat` generic cost reduction, `0` increase,
and `#[]` colored mana reductions. -/
theorem foldSelfSpellCostMods_replicate_affinityCostMod (g : Game) (selfEnv : EvalEnv)
    (forWhat : ObjectFilter) (hnt : forWhat.mentionsTarget = false) (k : Nat) :
    foldSelfSpellCostMods g selfEnv (Array.replicate k (KeywordAbility.affinityCostMod forWhat)) =
      (0, k * affinityFilterReduction g selfEnv forWhat, #[], #[]) := by
  induction k with
  | zero => simp [foldSelfSpellCostMods]
  | succ m ih =>
    rw [Array.replicate_succ, foldSelfSpellCostMods_push_affinityCostMod g selfEnv forWhat hnt, ih]
    simp only [Nat.succ_mul]

/-- CR 702.41a–b: Expanding `Array.replicate k (.affinity forWhat)` (for target-free `forWhat`)
and folding self-spell cost modifiers contributes exactly
`k * affinityFilterReduction g selfEnv forWhat` generic reduction, `0` increase, and `#[]`
colored mana reductions. -/
theorem foldSelfSpellCostMods_expandAll_replicate_affinity (g : Game) (selfEnv : EvalEnv)
    (forWhat : ObjectFilter) (hnt : forWhat.mentionsTarget = false) (k : Nat) :
    foldSelfSpellCostMods g selfEnv
        (KeywordAbility.expandAll (Array.replicate k (.affinity forWhat))).staticAbilities =
      (0, k * affinityFilterReduction g selfEnv forWhat, #[], #[]) := by
  rw [KeywordAbility.expandAll_replicate_affinity_staticAbilities]
  exact foldSelfSpellCostMods_replicate_affinityCostMod g selfEnv forWhat hnt k

private theorem list_foldl_add_affinityFilter (g : Game) (selfEnv : EvalEnv)
    (xs : List ObjectFilter) (init : Nat) :
    xs.foldl (fun acc f => acc + affinityFilterReduction g selfEnv f) init =
      init + xs.foldl (fun acc f => acc + affinityFilterReduction g selfEnv f) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons f rest ih =>
    simp only [List.foldl_cons]
    rw [ih (init + affinityFilterReduction g selfEnv f), ih (0 + affinityFilterReduction g selfEnv f)]
    omega

/-- CR 702.41a–b: Folding any array of target-free Affinity cost modifiers
`fs.map KeywordAbility.affinityCostMod` (including distinct filters such as Affinity for
artifacts + Affinity for Islands) sums `affinityFilterReduction g selfEnv f` across every
filter `f ∈ fs`, with `0` increase and `#[]` colored mana reductions. -/
theorem foldSelfSpellCostMods_map_affinityCostMod (g : Game) (selfEnv : EvalEnv)
    (fs : Array ObjectFilter) (hnt : ∀ f ∈ fs, f.mentionsTarget = false) :
    foldSelfSpellCostMods g selfEnv (fs.map KeywordAbility.affinityCostMod) =
      (0, fs.foldl (fun acc f => acc + affinityFilterReduction g selfEnv f) 0, #[], #[]) := by
  suffices ∀ (xs : List ObjectFilter),
      (∀ f ∈ xs, f.mentionsTarget = false) →
      foldSelfSpellCostMods g selfEnv (xs.toArray.map KeywordAbility.affinityCostMod) =
        (0, xs.foldl (fun acc f => acc + affinityFilterReduction g selfEnv f) 0, #[], #[]) by
    have h := this fs.toList (fun f hf => hnt f (Array.mem_toList_iff.mp hf))
    simpa [← Array.foldl_toList] using h
  intro xs
  induction xs with
  | nil => intro _; simp [foldSelfSpellCostMods]
  | cons f rest ih =>
    intro h
    have hsplit : (f :: rest).toArray = #[f] ++ rest.toArray := by simp
    have hntF : f.mentionsTarget = false := h f List.mem_cons_self
    have hntRest : ∀ f' ∈ rest, f'.mentionsTarget = false :=
      fun f' hf' => h f' (List.mem_cons_of_mem _ hf')
    rw [hsplit, Array.map_append, foldSelfSpellCostMods_append_af, ih hntRest]
    have hsingle : #[f].map KeywordAbility.affinityCostMod =
        #[KeywordAbility.affinityCostMod f] := by simp
    rw [hsingle, foldSelfSpellCostMods_affinityCostMod g selfEnv f hntF]
    simp only [List.foldl_cons, Nat.zero_add, Array.empty_append]
    rw [list_foldl_add_affinityFilter g selfEnv rest (affinityFilterReduction g selfEnv f)]

/-- CR 702.41a–b: Expanding any array of target-free Affinity keywords
`fs.map KeywordAbility.affinity` (identical or distinct) and folding self-spell cost modifiers
sums `affinityFilterReduction g selfEnv f` across every filter `f ∈ fs`, with `0` increase
and `#[]` colored mana reductions. -/
theorem foldSelfSpellCostMods_expandAll_map_affinity (g : Game) (selfEnv : EvalEnv)
    (fs : Array ObjectFilter) (hnt : ∀ f ∈ fs, f.mentionsTarget = false) :
    foldSelfSpellCostMods g selfEnv
        (KeywordAbility.expandAll (fs.map KeywordAbility.affinity)).staticAbilities =
      (0, fs.foldl (fun acc f => acc + affinityFilterReduction g selfEnv f) 0, #[], #[]) := by
  rw [KeywordAbility.expandAll_map_affinity_staticAbilities]
  exact foldSelfSpellCostMods_map_affinityCostMod g selfEnv fs hnt

/-- CR 702.41b: Two distinct (or identical) target-free Affinity instances `.affinity f1` and
`.affinity f2` on the same spell each apply, contributing the sum of their individual generic
reductions. -/
theorem foldSelfSpellCostMods_expandAll_two_affinity (g : Game) (selfEnv : EvalEnv)
    (f1 f2 : ObjectFilter) (hnt1 : f1.mentionsTarget = false) (hnt2 : f2.mentionsTarget = false) :
    foldSelfSpellCostMods g selfEnv
        (KeywordAbility.expandAll #[.affinity f1, .affinity f2]).staticAbilities =
      (0, affinityFilterReduction g selfEnv f1 + affinityFilterReduction g selfEnv f2, #[], #[]) := by
  have hmap : (#[.affinity f1, .affinity f2] : Array KeywordAbility) =
      #[f1, f2].map KeywordAbility.affinity := by simp
  rw [hmap, foldSelfSpellCostMods_expandAll_map_affinity]
  · simp
  · intro f hf
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hnt1
    · exact hnt2

/-- CR 702.41a–b: Pushing a target-free `.affinity forWhat` onto `ks` increases the generic
reduction of `(KeywordAbility.expandAll ks).staticAbilities` by
`affinityFilterReduction g selfEnv forWhat` while preserving increases and colored mana
reductions. -/
theorem foldSelfSpellCostMods_expandAll_push_affinity (g : Game) (selfEnv : EvalEnv)
    (forWhat : ObjectFilter) (hnt : forWhat.mentionsTarget = false)
    (ks : Array KeywordAbility) :
    foldSelfSpellCostMods g selfEnv
        (KeywordAbility.expandAll (ks.push (.affinity forWhat))).staticAbilities =
      let r := foldSelfSpellCostMods g selfEnv (KeywordAbility.expandAll ks).staticAbilities
      (r.1, r.2.1 + affinityFilterReduction g selfEnv forWhat, r.2.2.1, r.2.2.2) := by
  rw [KeywordAbility.expandAll_push_affinity_staticAbilities]
  exact foldSelfSpellCostMods_push_affinityCostMod g selfEnv forWhat hnt _

/-- CR 702.41b: Adding a target-free `.affinity forWhat` via `KeywordAbility.add` increases
the generic reduction of `(KeywordAbility.expandAll ks).staticAbilities` by
`affinityFilterReduction g selfEnv forWhat`. -/
theorem foldSelfSpellCostMods_expandAll_add_affinity (g : Game) (selfEnv : EvalEnv)
    (forWhat : ObjectFilter) (hnt : forWhat.mentionsTarget = false)
    (ks : Array KeywordAbility) :
    foldSelfSpellCostMods g selfEnv
        (KeywordAbility.expandAll (KeywordAbility.add ks (.affinity forWhat))).staticAbilities =
      let r := foldSelfSpellCostMods g selfEnv (KeywordAbility.expandAll ks).staticAbilities
      (r.1, r.2.1 + affinityFilterReduction g selfEnv forWhat, r.2.2.1, r.2.2.2) := by
  rw [KeywordAbility.add_affinity]
  exact foldSelfSpellCostMods_expandAll_push_affinity g selfEnv forWhat hnt ks

/-- CR 702.41a (Explicit static-wording equivalence): Replacing one target-free
`KeywordAbility.affinity forWhat` on a spell's keyword array with the explicit static ability
`KeywordAbility.affinityCostMod forWhat`
(`"This spell costs {1} less to cast for each [text] you control."`) in `baseStatics` yields
the exact same `(increase, reduction, manaReds)` triple in `foldSelfSpellCostMods`. -/
theorem foldSelfSpellCostMods_affinity_eq_explicit_static (g : Game) (selfEnv : EvalEnv)
    (forWhat : ObjectFilter) (hnt : forWhat.mentionsTarget = false)
    (baseStatics : Array StaticAbility) (ks : Array KeywordAbility) :
    foldSelfSpellCostMods g selfEnv
        (baseStatics ++ (KeywordAbility.expandAll (ks.push (.affinity forWhat))).staticAbilities) =
      foldSelfSpellCostMods g selfEnv
        ((baseStatics.push (KeywordAbility.affinityCostMod forWhat)) ++
          (KeywordAbility.expandAll ks).staticAbilities) := by
  rw [foldSelfSpellCostMods_append_af, foldSelfSpellCostMods_append_af,
    foldSelfSpellCostMods_expandAll_push_affinity g selfEnv forWhat hnt ks,
    foldSelfSpellCostMods_push_affinityCostMod g selfEnv forWhat hnt baseStatics]
  dsimp only
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only
  omega

private theorem list_affinityReductionSum_foldl (g : Game) (selfEnv : EvalEnv)
    (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun acc k =>
      match k with
      | .affinity f => if !f.mentionsTarget then acc + affinityFilterReduction g selfEnv f else acc
      | _ => acc) init =
      init + xs.foldl (fun acc k =>
        match k with
        | .affinity f => if !f.mentionsTarget then acc + affinityFilterReduction g selfEnv f else acc
        | _ => acc) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    cases k with
    | affinity f =>
      by_cases hnt : (!f.mentionsTarget) = true
      · simp only [hnt, ↓reduceIte]
        rw [ih (init + affinityFilterReduction g selfEnv f),
          ih (0 + affinityFilterReduction g selfEnv f)]
        omega
      · simp only [hnt, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | _ => exact ih init

/-- `affinityReductionSum` is additive across `Array.append`. -/
theorem affinityReductionSum_append (g : Game) (selfEnv : EvalEnv) (a b : Array KeywordAbility) :
    affinityReductionSum g selfEnv (a ++ b) =
      affinityReductionSum g selfEnv a + affinityReductionSum g selfEnv b := by
  unfold affinityReductionSum
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  exact list_affinityReductionSum_foldl g selfEnv b.toList _

private theorem affinityReductionSum_singleton_nonAffinity (g : Game) (selfEnv : EvalEnv)
    (k : KeywordAbility) (h : ∀ f, k ≠ .affinity f) :
    affinityReductionSum g selfEnv #[k] = 0 := by
  unfold affinityReductionSum
  rw [← Array.foldl_toList]
  cases k with
  | affinity f => exact absurd rfl (h f)
  | _ => rfl

private theorem affinityReductionSum_push (g : Game) (selfEnv : EvalEnv)
    (ks : Array KeywordAbility) (k : KeywordAbility) :
    affinityReductionSum g selfEnv (ks.push k) =
      affinityReductionSum g selfEnv ks +
        match k with
        | .affinity f => if !f.mentionsTarget then affinityFilterReduction g selfEnv f else 0
        | _ => 0 := by
  have hpush : ks.push k = ks ++ #[k] := by simp
  rw [hpush, affinityReductionSum_append]
  congr 1
  unfold affinityReductionSum
  rw [← Array.foldl_toList]
  cases k with
  | affinity f =>
    simp only [List.foldl_cons, List.foldl_nil]
    split <;> simp
  | _ => rfl

private theorem affinityFilters_singleton_nonAffinity (k : KeywordAbility)
    (h : ∀ f, k ≠ .affinity f) :
    KeywordAbility.affinityFilters #[k] = #[] := by
  cases k with
  | affinity f => exact absurd rfl (h f)
  | _ => simp [KeywordAbility.affinityFilters]

private theorem affinityReductionSum_add_nonAffinity (g : Game) (selfEnv : EvalEnv)
    (acc : Array KeywordAbility) (k : KeywordAbility) (h : ∀ f, k ≠ .affinity f) :
    affinityReductionSum g selfEnv (KeywordAbility.add acc k) =
      affinityReductionSum g selfEnv acc := by
  unfold KeywordAbility.add
  split
  · rw [affinityReductionSum_push]
    cases k with
    | affinity f => exact absurd rfl (h f)
    | _ => simp
  · rfl

/-- CR 702.41b: `affinityReductionSum` is additive across `KeywordAbility.merge` (every
printed and granted Affinity instance contributes its reduction). -/
theorem affinityReductionSum_merge (g : Game) (selfEnv : EvalEnv) (a b : Array KeywordAbility) :
    affinityReductionSum g selfEnv (KeywordAbility.merge a b) =
      affinityReductionSum g selfEnv a + affinityReductionSum g selfEnv b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      affinityReductionSum g selfEnv (xs.foldl KeywordAbility.add acc) =
        affinityReductionSum g selfEnv acc +
          affinityReductionSum g selfEnv xs.toArray by
    simpa using this b.toList a
  intro xs
  induction xs with
  | nil => intro acc; simp [affinityReductionSum]
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, affinityReductionSum_append]
    by_cases haff : ∃ f, k = .affinity f
    · rcases haff with ⟨f, rfl⟩
      rw [KeywordAbility.add_affinity, affinityReductionSum_push]
      dsimp only
      have hsingle : affinityReductionSum g selfEnv #[.affinity f] =
          if !f.mentionsTarget then affinityFilterReduction g selfEnv f else 0 := by
        unfold affinityReductionSum
        rw [← Array.foldl_toList]
        simp only [List.foldl_cons, List.foldl_nil]
        split <;> simp
      rw [hsingle]
      omega
    · have hnon : ∀ f, k ≠ .affinity f := fun f heq => haff ⟨f, heq⟩
      rw [affinityReductionSum_add_nonAffinity g selfEnv acc k hnon,
        affinityReductionSum_singleton_nonAffinity g selfEnv k hnon]
      omega

/-- CR 702.41a–b (General lower bound across arbitrary keyword arrays): Every target-free
Affinity instance in `ks` contributes its `affinityFilterReduction` in `foldSelfSpellCostMods`. -/
theorem foldSelfSpellCostMods_expandAll_reduction_ge_affinity (g : Game) (selfEnv : EvalEnv)
    (ks : Array KeywordAbility) :
    affinityReductionSum g selfEnv ks ≤
      (foldSelfSpellCostMods g selfEnv (KeywordAbility.expandAll ks).staticAbilities).2.1 := by
  suffices ∀ (xs : List KeywordAbility),
      affinityReductionSum g selfEnv xs.toArray ≤
        (foldSelfSpellCostMods g selfEnv (KeywordAbility.expandAll xs.toArray).staticAbilities).2.1 by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => simp [affinityReductionSum]
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, affinityReductionSum_append, KeywordAbility.expandAll_append_staticAbilities_af,
      foldSelfSpellCostMods_append_af]
    dsimp only
    by_cases haff : ∃ f, k = .affinity f
    · rcases haff with ⟨f, rfl⟩
      have hsingleSum : affinityReductionSum g selfEnv #[.affinity f] =
          if !f.mentionsTarget then affinityFilterReduction g selfEnv f else 0 := by
        unfold affinityReductionSum
        rw [← Array.foldl_toList]
        simp only [List.foldl_cons, List.foldl_nil]
        split <;> simp
      rw [hsingleSum]
      cases hnt : f.mentionsTarget with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have hsingleExp : (KeywordAbility.expandAll #[.affinity f]).staticAbilities =
            #[KeywordAbility.affinityCostMod f] := by
          simpa using KeywordAbility.expandAll_replicate_affinity_staticAbilities 1 f
        rw [hsingleExp, foldSelfSpellCostMods_affinityCostMod g selfEnv f hnt]
        dsimp only
        omega
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        omega
    · have hnon : ∀ f, k ≠ .affinity f := fun f heq => haff ⟨f, heq⟩
      rw [affinityReductionSum_singleton_nonAffinity g selfEnv k hnon]
      omega

/-! ### 7. CR 702.41a–b — Full `evalSpellCostMods`, Stack Scope, Grants, Face-Down Masking & Peer Independence -/

/-- Canonical stack `GameObject` constructed by `Game.evalSpellCostMods` when computing cast
costs for `(card, face, caster)` (CR 702.41a / 601.2f / 708.2a). -/
def affinityEvalSpellObj (card : GameObject) (face : CardDef) (caster : PlayerId) : GameObject :=
  let isFaceDown := face.name == "" || (card.zone != .exile && card.status.faceDown)
  { card with
    printed := face
    zone := .stack
    controller := some caster
    status := { card.status with faceDown := isFaceDown } }

/-- Canonical `EvalEnv` constructed by `Game.evalSpellCostMods` for `(g, card, caster)`. -/
def affinityEvalSelfEnv (g : Game) (card : GameObject) (caster : PlayerId) : EvalEnv :=
  { controller := caster
    sourceId := some card.id
    chosenX := card.chosenX.getD 0
    costPaidObjects :=
      match g.proposedSpell with
      | some prop =>
        if prop.spellId == card.id || prop.original.id == card.id then prop.additionalSacrificeIds
        else #[]
      | none => #[] }

/-- CR 702.41a: `affinityEvalSpellObj` places the spell on `.stack` under `caster`'s control. -/
theorem affinityEvalSpellObj_zone_ctrl (card : GameObject) (face : CardDef) (caster : PlayerId) :
    (affinityEvalSpellObj card face caster).zone = .stack ∧
    (affinityEvalSpellObj card face caster).controller = some caster :=
  ⟨rfl, rfl⟩

/-- `affinityEvalSelfEnv` uses live board state (`lookBackState? = none`) and no LKI overrides
(`lkiObjects = #[]`). -/
theorem affinityEvalSelfEnv_clean (g : Game) (card : GameObject) (caster : PlayerId) :
    (affinityEvalSelfEnv g card caster).lookBackState? = none ∧
    (affinityEvalSelfEnv g card caster).lkiObjects = #[] ∧
    (affinityEvalSelfEnv g card caster).controller = caster :=
  ⟨rfl, rfl, rfl⟩

/-- CR 708.2 / CR 708.4: Casting a card face down (`face.name = ""`) sets
`isFaceDownMasked = true` on `affinityEvalSpellObj`. -/
theorem affinityEvalSpellObj_faceDown_masked (card : GameObject) (face : CardDef)
    (caster : PlayerId) (hname : face.name = "") :
    isFaceDownMasked (affinityEvalSpellObj card face caster) = true := by
  unfold isFaceDownMasked affinityEvalSpellObj
  have hst : (Zone.stack == Zone.stack) = true := rfl
  simp [hname, hst]

/-- CR 708.2 / CR 708.4 / CR 702.41a: When casting a card face down (`face.name = ""`) on a
clean board (empty battlefield, command zone, and active continuous effects; no counters on
`card`), the synthetic stack object `affinityEvalSpellObj` has no Affinity keywords (`hasAffinity =
false`, `affinityFilters = #[]`, `affinityCount = 0`) and empty `staticAbilities`, regardless of
any printed Affinity on `face` (and regardless of Morph vs. Disguise `ward {2}`). -/
theorem affinityEvalSpellObj_faceDown_no_affinity (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (hname : face.name = "")
    (hlki : card.isLkiSnapshot = false) (hcnts : card.status.counters = #[])
    (hnoWard : card.status.faceDownWard = false)
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.currentKeywords (affinityEvalSpellObj card face caster) = #[] ∧
    g.hasAffinity (affinityEvalSpellObj card face caster) = false ∧
    g.affinityFilters (affinityEvalSpellObj card face caster) = #[] ∧
    g.affinityCount (affinityEvalSpellObj card face caster) = 0 ∧
    g.staticAbilities (affinityEvalSpellObj card face caster) = #[] := by
  have hmask := affinityEvalSpellObj_faceDown_masked card face caster hname
  have hnonBf : (affinityEvalSpellObj card face caster).isOnBattlefield = false := rfl
  have hlkiObj : (affinityEvalSpellObj card face caster).isLkiSnapshot = false := hlki
  have hcntsObj : (affinityEvalSpellObj card face caster).status.counters = #[] := hcnts
  have hnoWardObj : (affinityEvalSpellObj card face caster).status.faceDownWard = false := hnoWard
  have hkw : g.currentKeywords (affinityEvalSpellObj card face caster) = #[] :=
    (evalLayer6Aux_nonBattlefield_clean_faceDown g false .keywords 2
      (affinityEvalSpellObj card face caster) hlkiObj hnonBf hcntsObj hmask hnoWardObj
      hbf hcmd heff).1
  have hst : g.staticAbilities (affinityEvalSpellObj card face caster) = #[] := by
    unfold staticAbilities
    rw [(evalLayer6Aux_nonBattlefield_clean_faceDown g false .statics 2
      (affinityEvalSpellObj card face caster) hlkiObj hnonBf hcntsObj hmask hnoWardObj
      hbf hcmd heff).2]
    simp
  refine ⟨hkw, ?_, ?_, ?_, hst⟩
  · unfold hasAffinity; rw [hkw]; simp [KeywordAbility.hasAffinity]
  · unfold affinityFilters; rw [hkw]; simp [KeywordAbility.affinityFilters]
  · unfold affinityCount; rw [hkw]; simp [KeywordAbility.affinityCount]

/-- Casting a face-down exiled card face up (`card.zone = .exile`, `face.name ≠ ""`) sets
`isFaceDownMasked = false` on `affinityEvalSpellObj` (the spell is cast face up, not face down). -/
theorem affinityEvalSpellObj_exile_faceUp_unmasked (card : GameObject) (face : CardDef)
    (caster : PlayerId) (hex : card.zone = .exile) (hname : face.name ≠ "") :
    isFaceDownMasked (affinityEvalSpellObj card face caster) = false := by
  unfold isFaceDownMasked affinityEvalSpellObj
  have hnb : (face.name == "") = false := beq_false_of_ne hname
  have hzx : (Zone.exile != Zone.exile) = false := rfl
  simp [hex, hnb, hzx]

/-- CR 613.1a,c,f: When casting a face-down exiled card face up (`card.zone = .exile`,
`face.name ≠ ""`) on a clean board (empty battlefield, command zone, active continuous effects,
and no copy effects; no counters on `card` and `face.staticAbilities = #[]`), Layer-6
evaluation of `affinityEvalSpellObj` yields the exact printed `affinityFilters` (and
`affinityCount`) of `face.keywords`. -/
theorem affinityEvalSpellObj_exile_faceUp_affinity (g : Game) (card : GameObject)
    (face : CardDef) (caster : PlayerId)
    (hex : card.zone = .exile) (hname : face.name ≠ "")
    (hlki : card.isLkiSnapshot = false) (hcnts : card.status.counters = #[])
    (hfaceStat : face.staticAbilities = #[])
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.affinityFilters (affinityEvalSpellObj card face caster) =
      (KeywordAbility.affinityFilters face.keywords).map
        (HasTextChange.applyTextChanges (g.evalLayer3 (affinityEvalSpellObj card face caster))) ∧
    g.affinityCount (affinityEvalSpellObj card face caster) =
      KeywordAbility.affinityCount face.keywords := by
  have hmask := affinityEvalSpellObj_exile_faceUp_unmasked card face caster hex hname
  have hnonBf : (affinityEvalSpellObj card face caster).isOnBattlefield = false := rfl
  have hlkiObj : (affinityEvalSpellObj card face caster).isLkiSnapshot = false := hlki
  have hcntsObj : (affinityEvalSpellObj card face caster).status.counters = #[] := hcnts
  have hbc : g.baseCard (affinityEvalSpellObj card face caster) = face := by
    unfold baseCard copiableValues unmaskedCopiableValues
    have hnotFdEx : isFaceDownExiled (affinityEvalSpellObj card face caster) = false := by
      unfold isFaceDownExiled affinityEvalSpellObj
      simp
      intro _
      rfl
    simp only [hmask, hnotFdEx, hnoCopy, Bool.false_eq_true, Bool.not_false, Bool.or_true, ↓reduceIte]
    split <;> rfl
  have hbcStat : (g.baseCard (affinityEvalSpellObj card face caster)).staticAbilities = #[] := by
    rw [hbc]; exact hfaceStat
  have hkw := evalLayer6Aux_nonBattlefield_clean_faceUp_keywords g 2
    (affinityEvalSpellObj card face caster) hlkiObj hnonBf hcntsObj hmask hbcStat hbf hcmd heff
  have hflts : g.affinityFilters (affinityEvalSpellObj card face caster) =
      (KeywordAbility.affinityFilters face.keywords).map
        (HasTextChange.applyTextChanges (g.evalLayer3 (affinityEvalSpellObj card face caster))) := by
    unfold affinityFilters currentKeywords
    rw [hkw, resolveProtectionKeywords_affinityFilters, hbc]
    split
    · rename_i hemp
      have htcs : g.evalLayer3 (affinityEvalSpellObj card face caster) = #[] :=
        Array.isEmpty_iff.mp hemp
      have hfn : HasTextChange.applyTextChanges #[] = (id : ObjectFilter → ObjectFilter) :=
        funext fun _ => rfl
      rw [htcs, hfn]
      simp
    · exact KeywordAbility.affinityFilters_applyTextChanges _ face.keywords
  refine ⟨hflts, ?_⟩
  unfold affinityCount
  rw [KeywordAbility.affinityCount_eq_affinityFilters_size,
    KeywordAbility.affinityCount_eq_affinityFilters_size]
  change (g.affinityFilters (affinityEvalSpellObj card face caster)).size = _
  rw [hflts, Array.size_map]

/-- CR 702.41a–b (End-to-end `evalSpellCostMods` lower bound): For any spell and board state,
`(g.evalSpellCostMods card face caster checkFreeAlt checkOmni).reduction` includes at least
the sum of `affinityReductionSum` over `g.currentKeywords spellObj` (printed/Layer-6 Affinity),
`g.staticSpellKeywordGrants caster spellObj` (static grants such as `"Spells you cast have
affinity for artifacts"`), and `g.matchingNextSpellKeywords caster spellObj` (next-spell grants
such as `"the next noncreature spell you cast this turn has affinity for artifacts"`). -/
theorem evalSpellCostMods_reduction_ge_affinity (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (checkFreeAlt checkOmni : Bool) :
    let spellObj := affinityEvalSpellObj card face caster
    let selfEnv := affinityEvalSelfEnv g card caster
    affinityReductionSum g selfEnv (g.currentKeywords spellObj) +
      affinityReductionSum g selfEnv (g.staticSpellKeywordGrants caster spellObj) +
      affinityReductionSum g selfEnv (g.matchingNextSpellKeywords caster spellObj) ≤
      (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).reduction := by
  unfold evalSpellCostMods
  dsimp only
  let spellObj : GameObject := affinityEvalSpellObj card face caster
  let selfEnv : EvalEnv := affinityEvalSelfEnv g card caster
  let grantedKws := g.staticSpellKeywordGrants caster spellObj ++
    g.matchingNextSpellKeywords caster spellObj
  let faceKws := KeywordAbility.merge (g.currentKeywords spellObj) grantedKws
  have hsum : affinityReductionSum g selfEnv faceKws =
      affinityReductionSum g selfEnv (g.currentKeywords spellObj) +
        affinityReductionSum g selfEnv (g.staticSpellKeywordGrants caster spellObj) +
        affinityReductionSum g selfEnv (g.matchingNextSpellKeywords caster spellObj) := by
    change affinityReductionSum g selfEnv
      (KeywordAbility.merge (g.currentKeywords spellObj) grantedKws) = _
    rw [affinityReductionSum_merge, affinityReductionSum_append]
    omega
  have hge := foldSelfSpellCostMods_expandAll_reduction_ge_affinity g selfEnv faceKws
  have happ := foldSelfSpellCostMods_append_af g selfEnv (g.staticAbilities spellObj)
    (KeywordAbility.expandAll faceKws).staticAbilities
  change affinityReductionSum g selfEnv (g.currentKeywords spellObj) +
      affinityReductionSum g selfEnv (g.staticSpellKeywordGrants caster spellObj) +
      affinityReductionSum g selfEnv (g.matchingNextSpellKeywords caster spellObj) ≤
    (foldSelfSpellCostMods g selfEnv
      (g.staticAbilities spellObj ++ (KeywordAbility.expandAll faceKws).staticAbilities)).2.1 + _
  rw [← hsum, happ]
  dsimp only
  omega

private theorem array_foldl_const_af {α β : Type} (xs : Array α) (f : β → α → β) (init : β)
    (hstep : ∀ x ∈ xs, f init x = init) :
    xs.foldl f init = init := by
  rw [← Array.foldl_toList]
  suffices ∀ (l : List α), (∀ x ∈ l, f init x = init) → l.foldl f init = init by
    exact this xs.toList (fun x hx => hstep x (Array.mem_toList_iff.mp hx))
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro h
    simp only [List.foldl_cons, h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- CR 702.41a (Stack-only scope / peer battlefield & command-zone independence): In
`evalSpellCostMods`'s peer loop over `g.battlefield ++ g.zoneObjects .command`, any permanent
or command-zone object carrying only `KeywordAbility.affinityCostMod _` (`.thisSpell`)
contributes `0` increase, `0` reduction, `#[]` mana reductions, and `false` Omnipresence to
other spells being cast (Affinity functions only for the spell with affinity on the stack). -/
theorem evalSpellCostMods_peer_ignores_affinityCostMod (g : Game) (card : GameObject)
    (face : CardDef) (caster : PlayerId) (checkFreeAlt checkOmni : Bool)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ∃ f, ab = KeywordAbility.affinityCostMod f) :
    let spellObj := affinityEvalSpellObj card face caster
    let selfEnv := affinityEvalSelfEnv g card caster
    let grantedKws := g.staticSpellKeywordGrants caster spellObj ++
      g.matchingNextSpellKeywords caster spellObj
    let faceKws := KeywordAbility.merge (g.currentKeywords spellObj) grantedKws
    let selfMods := foldSelfSpellCostMods g selfEnv
      (g.staticAbilities spellObj ++ (KeywordAbility.expandAll faceKws).staticAbilities)
    (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).increase = selfMods.1 ∧
    (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).reduction = selfMods.2.1 ∧
    (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).manaReds = selfMods.2.2.1 ∧
    (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).coloredOnlyManaReds = selfMods.2.2.2 ∧
    (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).omnipresent = false := by
  unfold evalSpellCostMods
  dsimp only
  rw [array_foldl_const_af (g.battlefield ++ g.zoneObjects .command) _ (0, 0, (#[] : Array ManaCost), (#[] : Array ManaCost), false)]
  · dsimp only [affinityEvalSpellObj, affinityEvalSelfEnv]
    cases g.proposedSpell <;> simp
  · intro o ho
    dsimp only
    apply array_foldl_const_af (g.staticAbilities o) _ (0, 0, (#[] : Array ManaCost), (#[] : Array ManaCost), false)
    intro ab hab
    rcases hpeers o ho ab hab with ⟨f, heq⟩
    subst heq
    dsimp only [KeywordAbility.affinityCostMod]
    split <;> rfl

/-- CR 702.41a–b (Exact `evalSpellCostMods` for any array of target-free Affinity instances):
When no peer battlefield/command objects carry non-affinity static abilities, `spellObj` has
no other static abilities (`g.staticAbilities spellObj = #[]`), and the spell's merged keywords
on the stack (`faceKws`) equal `fs.map KeywordAbility.affinity` (covering both identical and
distinct Affinity filters), `evalSpellCostMods` computes `increase = 0`,
`reduction = fs.foldl (fun acc f => acc + affinityFilterReduction g (affinityEvalSelfEnv g card caster) f) 0`,
`manaReds = #[]`, `coloredOnlyManaReds = #[]`, `freeSelf = false`, and `omnipresent = false`. -/
theorem evalSpellCostMods_affinity_exact (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (checkFreeAlt checkOmni : Bool) (fs : Array ObjectFilter)
    (hnt : ∀ f ∈ fs, f.mentionsTarget = false)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ∃ f, ab = KeywordAbility.affinityCostMod f)
    (hstat : g.staticAbilities (affinityEvalSpellObj card face caster) = #[])
    (hkw : KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face caster)) =
      fs.map KeywordAbility.affinity) :
    g.evalSpellCostMods card face caster checkFreeAlt checkOmni =
      { increase := 0
        reduction := fs.foldl (fun acc f =>
          acc + affinityFilterReduction g (affinityEvalSelfEnv g card caster) f) 0
        manaReds := #[]
        coloredOnlyManaReds := #[]
        freeSelf := false
        omnipresent := false } := by
  have hp := evalSpellCostMods_peer_ignores_affinityCostMod g card face caster checkFreeAlt checkOmni hpeers
  rcases hp with ⟨hinc, hred, hmreds, hcmreds, homni⟩
  have hfree : (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).freeSelf = false := by
    unfold evalSpellCostMods
    change (checkFreeAlt && (g.staticAbilities (affinityEvalSpellObj card face caster)).any _) = false
    rw [hstat]
    simp
  have hself : foldSelfSpellCostMods g (affinityEvalSelfEnv g card caster)
      (g.staticAbilities (affinityEvalSpellObj card face caster) ++
        (KeywordAbility.expandAll
          (KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face caster))
            (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face caster) ++
              g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face caster)))).staticAbilities) =
      (0, fs.foldl (fun acc f =>
        acc + affinityFilterReduction g (affinityEvalSelfEnv g card caster) f) 0, #[], #[]) := by
    rw [hstat, hkw, Array.empty_append,
      foldSelfSpellCostMods_expandAll_map_affinity g _ fs hnt]
  cases hmod : g.evalSpellCostMods card face caster checkFreeAlt checkOmni with
  | mk inc red mr cmr fs' om =>
    rw [hmod] at hinc hred hmreds hcmreds homni hfree
    dsimp only at hinc hred hmreds hcmreds homni hfree
    rw [hself] at hinc hred hmreds hcmreds
    subst hinc hred hmreds hcmreds homni hfree
    rfl

/-- CR 702.41a–b (Exact `evalSpellCostMods` for `k` identical Affinity instances):
Specializes `evalSpellCostMods_affinity_exact` to `Array.replicate k (.affinity forWhat)`,
yielding exact generic reduction `k * affinityFilterReduction g (affinityEvalSelfEnv g card caster) forWhat`. -/
theorem evalSpellCostMods_affinity_replicate_exact (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (checkFreeAlt checkOmni : Bool) (forWhat : ObjectFilter) (k : Nat)
    (hnt : forWhat.mentionsTarget = false)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ∃ f, ab = KeywordAbility.affinityCostMod f)
    (hstat : g.staticAbilities (affinityEvalSpellObj card face caster) = #[])
    (hkw : KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face caster)) =
      Array.replicate k (.affinity forWhat)) :
    g.evalSpellCostMods card face caster checkFreeAlt checkOmni =
      { increase := 0
        reduction := k * affinityFilterReduction g (affinityEvalSelfEnv g card caster) forWhat
        manaReds := #[]
        freeSelf := false
        omnipresent := false } := by
  have hrepMap : Array.replicate k (.affinity forWhat) =
      (Array.replicate k forWhat).map KeywordAbility.affinity := by
    simp [Array.map_replicate]
  rw [hrepMap] at hkw
  rw [evalSpellCostMods_affinity_exact g card face caster checkFreeAlt checkOmni
    (Array.replicate k forWhat) (fun f hf => by
      have heq : f = forWhat := Array.eq_of_mem_replicate hf
      subst heq; exact hnt) hpeers hstat hkw]
  have hfold : ∀ m : Nat, (Array.replicate m forWhat).foldl (fun acc f =>
      acc + affinityFilterReduction g (affinityEvalSelfEnv g card caster) f) 0 =
      m * affinityFilterReduction g (affinityEvalSelfEnv g card caster) forWhat := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      rw [Array.replicate_succ, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
        List.foldl_cons, List.foldl_nil, Array.foldl_toList, ih, Nat.succ_mul]
  rw [hfold k]

/-- CR 702.41b (Exact `evalSpellCostMods` for two distinct or identical Affinity instances):
When a spell carries two target-free Affinity instances `.affinity f1` and `.affinity f2`
(for example, Affinity for artifacts and Affinity for Islands), each applies and their
reductions add together. -/
theorem evalSpellCostMods_affinity_two_distinct_exact (g : Game) (card : GameObject)
    (face : CardDef) (caster : PlayerId) (checkFreeAlt checkOmni : Bool)
    (f1 f2 : ObjectFilter) (hnt1 : f1.mentionsTarget = false) (hnt2 : f2.mentionsTarget = false)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ∃ f, ab = KeywordAbility.affinityCostMod f)
    (hstat : g.staticAbilities (affinityEvalSpellObj card face caster) = #[])
    (hkw : KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face caster)) =
      #[.affinity f1, .affinity f2]) :
    g.evalSpellCostMods card face caster checkFreeAlt checkOmni =
      { increase := 0
        reduction := affinityFilterReduction g (affinityEvalSelfEnv g card caster) f1 +
          affinityFilterReduction g (affinityEvalSelfEnv g card caster) f2
        manaReds := #[]
        freeSelf := false
        omnipresent := false } := by
  have hmap : (#[.affinity f1, .affinity f2] : Array KeywordAbility) =
      #[f1, f2].map KeywordAbility.affinity := by simp
  rw [hmap] at hkw
  rw [evalSpellCostMods_affinity_exact g card face caster checkFreeAlt checkOmni #[f1, f2]
    (fun f hf => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact hnt1
      · exact hnt2) hpeers hstat hkw]
  simp

/-- CR 702.41a–b (Concrete end-to-end `evalSpellCostMods` for `k` instances of
`Affinity for [CardType]`, e.g., `Affinity for artifacts`): exact generic reduction equals
`k` times the number of phased-in battlefield permanents of type `ct` controlled by living
`caster`. -/
theorem evalSpellCostMods_affinity_hasType_exact (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (checkFreeAlt checkOmni : Bool) (ct : CardType) (k : Nat)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ∃ f, ab = KeywordAbility.affinityCostMod f)
    (hstat : g.staticAbilities (affinityEvalSpellObj card face caster) = #[])
    (hkw : KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face caster)) =
      Array.replicate k (.affinity { zones := .battlefield, pred := .all #[.hasType ct, .controlledBy .you] })) :
    g.evalSpellCostMods card face caster checkFreeAlt checkOmni =
      { increase := 0
        reduction := k * (g.battlefield.filter (fun o =>
          g.hasType o ct && (g.stillInGame caster && g.controlledBy o caster))).size
        manaReds := #[]
        freeSelf := false
        omnipresent := false } := by
  rw [evalSpellCostMods_affinity_replicate_exact g card face caster checkFreeAlt checkOmni _ k
    (ObjectFilter.mentionsTarget_battlefield_hasType_you ct) hpeers hstat hkw,
    affinityFilterReduction_hasType_you g (affinityEvalSelfEnv g card caster) ct rfl rfl]
  rfl

/-- CR 702.41a–b (Concrete end-to-end `evalSpellCostMods` for `k` instances of
`Affinity for [CardSubtype]`, e.g., `Affinity for Islands`, `Affinity for Elves`,
`Affinity for Auras`): exact generic reduction equals `k` times the number of phased-in
battlefield permanents with subtype `sub` controlled by living `caster`. -/
theorem evalSpellCostMods_affinity_hasSubtype_exact (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (checkFreeAlt checkOmni : Bool) (sub : CardSubtype) (k : Nat)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ∃ f, ab = KeywordAbility.affinityCostMod f)
    (hstat : g.staticAbilities (affinityEvalSpellObj card face caster) = #[])
    (hkw : KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face caster)) =
      Array.replicate k (.affinity { zones := .battlefield, pred := .all #[.hasSubtype (.literal sub), .controlledBy .you] })) :
    g.evalSpellCostMods card face caster checkFreeAlt checkOmni =
      { increase := 0
        reduction := k * (g.battlefield.filter (fun o =>
          g.hasSubtype o sub && (g.stillInGame caster && g.controlledBy o caster))).size
        manaReds := #[]
        freeSelf := false
        omnipresent := false } := by
  rw [evalSpellCostMods_affinity_replicate_exact g card face caster checkFreeAlt checkOmni _ k
    (ObjectFilter.mentionsTarget_battlefield_hasSubtype_you sub) hpeers hstat hkw,
    affinityFilterReduction_hasSubtype_you g (affinityEvalSelfEnv g card caster) sub rfl rfl]
  rfl

/-- CR 702.41a (Explicit wording equivalence at `evalSpellCostMods`): On a board with no
peer static abilities beyond `affinityCostMod _`, replacing one target-free `.affinity forWhat`
on a spell's merged stack keywords with `KeywordAbility.affinityCostMod forWhat` in its stack
static abilities yields the exact same `SpellCostMods`. -/
theorem evalSpellCostMods_affinity_eq_explicit_static (g : Game) (card : GameObject)
    (face1 face2 : CardDef) (caster : PlayerId) (checkFreeAlt checkOmni : Bool)
    (forWhat : ObjectFilter) (hnt : forWhat.mentionsTarget = false)
    (baseStatics : Array StaticAbility) (baseKws : Array KeywordAbility)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ∃ f, ab = KeywordAbility.affinityCostMod f)
    (hs1 : g.staticAbilities (affinityEvalSpellObj card face1 caster) = baseStatics)
    (hs2 : g.staticAbilities (affinityEvalSpellObj card face2 caster) =
      baseStatics.push (KeywordAbility.affinityCostMod forWhat))
    (hk1 : KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face1 caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face1 caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face1 caster)) =
      baseKws.push (.affinity forWhat))
    (hk2 : KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face2 caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face2 caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face2 caster)) =
      baseKws) :
    g.evalSpellCostMods card face1 caster checkFreeAlt checkOmni =
      g.evalSpellCostMods card face2 caster checkFreeAlt checkOmni := by
  have hp1 := evalSpellCostMods_peer_ignores_affinityCostMod g card face1 caster checkFreeAlt checkOmni hpeers
  have hp2 := evalSpellCostMods_peer_ignores_affinityCostMod g card face2 caster checkFreeAlt checkOmni hpeers
  rcases hp1 with ⟨hi1, hr1, hm1, hcm1, ho1⟩
  rcases hp2 with ⟨hi2, hr2, hm2, hcm2, ho2⟩
  let selfEnv := affinityEvalSelfEnv g card caster
  have hfoldEq :
      foldSelfSpellCostMods g selfEnv
        (g.staticAbilities (affinityEvalSpellObj card face1 caster) ++
          (KeywordAbility.expandAll
            (KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face1 caster))
              (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face1 caster) ++
                g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face1 caster)))).staticAbilities) =
      foldSelfSpellCostMods g selfEnv
        (g.staticAbilities (affinityEvalSpellObj card face2 caster) ++
          (KeywordAbility.expandAll
            (KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face2 caster))
              (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face2 caster) ++
                g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face2 caster)))).staticAbilities) := by
    rw [hs1, hs2, hk1, hk2]
    exact foldSelfSpellCostMods_affinity_eq_explicit_static g selfEnv forWhat hnt baseStatics baseKws
  have hfsEq :
      (g.evalSpellCostMods card face1 caster checkFreeAlt checkOmni).freeSelf =
      (g.evalSpellCostMods card face2 caster checkFreeAlt checkOmni).freeSelf := by
    unfold evalSpellCostMods
    let isFreeAlt : StaticAbility → Bool := fun ab =>
      match ab with
      | .costModifier cond? .thisSpell .alternativeFree =>
        !cond?.any Condition.mentionsTarget && cond?.all (EvalExpr.evalCondition g selfEnv)
      | _ => false
    change (checkFreeAlt && (g.staticAbilities (affinityEvalSpellObj card face1 caster)).any isFreeAlt) =
      (checkFreeAlt && (g.staticAbilities (affinityEvalSpellObj card face2 caster)).any isFreeAlt)
    rw [hs1, hs2, ← Array.any_toList, ← Array.any_toList, Array.toList_push, List.any_append,
      List.any_cons, List.any_nil]
    have hnotFree : isFreeAlt (KeywordAbility.affinityCostMod forWhat) = false := rfl
    simp [hnotFree]
  cases hm1e : g.evalSpellCostMods card face1 caster checkFreeAlt checkOmni
  cases hm2e : g.evalSpellCostMods card face2 caster checkFreeAlt checkOmni
  rw [hm1e] at hi1 hr1 hm1 hcm1 ho1 hfsEq
  rw [hm2e] at hi2 hr2 hm2 hcm2 ho2 hfsEq
  dsimp only at hi1 hr1 hm1 hcm1 ho1 hi2 hr2 hm2 hcm2 ho2 hfsEq
  rw [hfoldEq] at hi1 hr1 hm1 hcm1
  rw [hi1.trans hi2.symm, hr1.trans hr2.symm, hm1.trans hm2.symm, hcm1.trans hcm2.symm, hfsEq, ho1.trans ho2.symm]

/-- CR 708.2 / CR 708.4 / CR 702.41a (Face-down cast receives zero printed Affinity reduction):
On a clean board (empty battlefield, command zone, and active continuous effects; no counters
on `card`), casting a card face down (`face.name = ""`) yields
`(g.evalSpellCostMods ...).reduction = 0`, even if `face.keywords` contains any Affinity
instances. -/
theorem evalSpellCostMods_faceDown_affinity_reduction_zero (g : Game) (card : GameObject)
    (face : CardDef) (caster : PlayerId) (checkFreeAlt checkOmni : Bool) (hname : face.name = "")
    (hlki : card.isLkiSnapshot = false) (hcnts : card.status.counters = #[])
    (hnoWard : card.status.faceDownWard = false)
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).reduction = 0 := by
  have hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ∃ f, ab = KeywordAbility.affinityCostMod f := by
    intro o ho; simp [hbf, hcmd] at ho
  have hfd := affinityEvalSpellObj_faceDown_no_affinity g card face caster hname hlki hcnts hnoWard
    hbf hcmd heff
  rcases hfd with ⟨hkw, _, _, _, hstat⟩
  have hsg : g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face caster) = #[] := by
    simp [staticSpellKeywordGrants, battlefieldAndEmblems, hbf, hcmd]
  have hng : g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face caster) = #[] := by
    unfold matchingNextSpellKeywords nextSpellKeywordGrants
    rw [heff]
    simp
  have hmerged : KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face caster)) =
      (#[] : Array ObjectFilter).map KeywordAbility.affinity := by
    rw [hkw, hsg, hng]
    simp [KeywordAbility.merge]
  rw [evalSpellCostMods_affinity_exact g card face caster checkFreeAlt checkOmni #[]
    (fun _ h => by simp at h) hpeers hstat hmerged]
  rfl

/-- CR 702.41a–b (Face-up cast of a face-down exiled card retains printed Affinity reduction):
On a clean board (empty battlefield, command zone, active continuous effects, and no copy
effects; no counters on `card` and `face.staticAbilities = #[]`), casting a face-down exiled
card face up (`card.zone = .exile`, `face.name ≠ ""`) retains its printed Affinity keywords
(evaluating `affinityReductionSum` over its Layer-6 text-changed printed keywords) and
contributes at least that generic reduction in `evalSpellCostMods`. -/
theorem evalSpellCostMods_exile_faceUp_reduction_ge_affinity (g : Game) (card : GameObject)
    (face : CardDef) (caster : PlayerId) (checkFreeAlt checkOmni : Bool)
    (hex : card.zone = .exile) (hname : face.name ≠ "")
    (hlki : card.isLkiSnapshot = false) (hcnts : card.status.counters = #[])
    (hfaceStat : face.staticAbilities = #[])
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hbf : g.battlefield = #[]) (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    let spellObj := affinityEvalSpellObj card face caster
    let selfEnv := affinityEvalSelfEnv g card caster
    let effFilters := (KeywordAbility.affinityFilters face.keywords).map
      (HasTextChange.applyTextChanges (g.evalLayer3 spellObj))
    affinityReductionSum g selfEnv (effFilters.map KeywordAbility.affinity) ≤
      (g.evalSpellCostMods card face caster checkFreeAlt checkOmni).reduction := by
  have hge := evalSpellCostMods_reduction_ge_affinity g card face caster checkFreeAlt checkOmni
  have hflts := (affinityEvalSpellObj_exile_faceUp_affinity g card face caster hex hname hlki
    hcnts hfaceStat hnoCopy hbf hcmd heff).1
  dsimp only at hge ⊢
  have hsumEq : ∀ (ks : Array KeywordAbility),
      affinityReductionSum g (affinityEvalSelfEnv g card caster) ks =
        affinityReductionSum g (affinityEvalSelfEnv g card caster)
          ((KeywordAbility.affinityFilters ks).map KeywordAbility.affinity) := by
    intro ks
    suffices ∀ (xs : List KeywordAbility),
        affinityReductionSum g (affinityEvalSelfEnv g card caster) xs.toArray =
          affinityReductionSum g (affinityEvalSelfEnv g card caster)
            ((KeywordAbility.affinityFilters xs.toArray).map KeywordAbility.affinity) by
      simpa using this ks.toList
    intro xs
    induction xs with
    | nil => simp [affinityReductionSum, KeywordAbility.affinityFilters]
    | cons k rest ih =>
      have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
      have hfltApp : KeywordAbility.affinityFilters (#[k] ++ rest.toArray) =
          KeywordAbility.affinityFilters #[k] ++ KeywordAbility.affinityFilters rest.toArray := by
        unfold KeywordAbility.affinityFilters
        apply Array.ext'
        rw [Array.toList_filterMap, Array.toList_append, Array.toList_append,
          Array.toList_filterMap, Array.toList_filterMap, List.filterMap_append]
      rw [hsplit, affinityReductionSum_append, hfltApp, Array.map_append,
        affinityReductionSum_append, ih]
      congr 1
      by_cases haff : ∃ f, k = .affinity f
      · rcases haff with ⟨f, rfl⟩
        have hflts1 : KeywordAbility.affinityFilters #[KeywordAbility.affinity f] = #[f] := by
          simp [KeywordAbility.affinityFilters]
        rw [hflts1]
        simp
      · have hnon : ∀ f, k ≠ .affinity f := fun f heq => haff ⟨f, heq⟩
        rw [affinityReductionSum_singleton_nonAffinity g (affinityEvalSelfEnv g card caster) k hnon,
          affinityFilters_singleton_nonAffinity k hnon]
        simp [affinityReductionSum]
  have hcur := hsumEq (g.currentKeywords (affinityEvalSpellObj card face caster))
  change affinityReductionSum g (affinityEvalSelfEnv g card caster) _ =
      affinityReductionSum g (affinityEvalSelfEnv g card caster)
        ((g.affinityFilters (affinityEvalSpellObj card face caster)).map KeywordAbility.affinity) at hcur
  rw [hflts] at hcur
  omega

end Game

/-! ### 8. CR 601.2f / CR 118.7 / CR 118.7a / CR 118.9d / CR 107.3 / CR 107.4b,d / CR 118.5 / CR 202.1b,3 — `ManaCost`, `applyCastCostReductions`, `playManaCost` & Mana Value Invariance -/

namespace ManaCost

private theorem reduceGeneric_go_zero_af (syms : List ManaSymbol) :
    reduceGeneric.go syms 0 = syms := by
  induction syms with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | generic g => unfold reduceGeneric.go; simp [ih]
    | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      unfold reduceGeneric.go; simp [ih]

/-- CR 118.7a / CR 702.41a: Reducing generic mana by `0` (for example, when you control `0`
matching permanents) leaves any `ManaCost` unchanged. -/
theorem reduceGeneric_zero_affinity (cost : ManaCost) :
    cost.reduceGeneric 0 = cost := by
  unfold reduceGeneric
  rw [reduceGeneric_go_zero_af]

private theorem reduceGeneric_go_add_af (syms : List ManaSymbol) (a b : Nat) :
    reduceGeneric.go (reduceGeneric.go syms a) b = reduceGeneric.go syms (a + b) := by
  induction syms generalizing a b with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | generic g =>
      by_cases ha0 : a = 0
      · subst ha0; rw [reduceGeneric_go_zero_af, Nat.zero_add]
      · have ha0b : (a == 0) = false := beq_false_of_ne ha0
        have hab0b : (a + b == 0) = false := beq_false_of_ne (by omega)
        by_cases hga : a ≥ g
        · have hgab : a + b ≥ g := by omega
          have hsub : a - g + b = a + b - g := by omega
          have h1 : reduceGeneric.go (.generic g :: rest) a = reduceGeneric.go rest (a - g) := by
            conv => lhs; rw [reduceGeneric.go]
            simp only [ha0b, Bool.false_eq_true, ↓reduceIte, hga]
          have h2 : reduceGeneric.go (.generic g :: rest) (a + b) =
              reduceGeneric.go rest (a + b - g) := by
            conv => lhs; rw [reduceGeneric.go]
            simp only [hab0b, Bool.false_eq_true, ↓reduceIte, hgab]
          rw [h1, h2, ih (a - g) b, hsub]
        · by_cases hb0 : b = 0
          · subst hb0; rw [reduceGeneric_go_zero_af, Nat.add_zero]
          · have hb0b : (b == 0) = false := beq_false_of_ne hb0
            have hremNe0 : (g - a == 0) = false := beq_false_of_ne (by omega)
            have hstep1 : reduceGeneric.go (.generic g :: rest) a =
                .generic (g - a) :: rest := by
              conv => lhs; rw [reduceGeneric.go]
              simp only [ha0b, Bool.false_eq_true, ↓reduceIte, hga, hremNe0,
                List.singleton_append, reduceGeneric_go_zero_af]
            rw [hstep1]
            by_cases hgb : b ≥ g - a
            · have hgab : a + b ≥ g := by omega
              have hsub : b - (g - a) = a + b - g := by omega
              have h1 : reduceGeneric.go (.generic (g - a) :: rest) b =
                  reduceGeneric.go rest (b - (g - a)) := by
                conv => lhs; rw [reduceGeneric.go]
                simp only [hb0b, Bool.false_eq_true, ↓reduceIte, hgb]
              have h2 : reduceGeneric.go (.generic g :: rest) (a + b) =
                  reduceGeneric.go rest (a + b - g) := by
                conv => lhs; rw [reduceGeneric.go]
                simp only [hab0b, Bool.false_eq_true, ↓reduceIte, hgab]
              rw [h1, h2, hsub]
            · have hgab : ¬(a + b ≥ g) := by omega
              have hrem2Ne0 : (g - a - b == 0) = false := beq_false_of_ne (by omega)
              have hrem3Ne0 : (g - (a + b) == 0) = false := beq_false_of_ne (by omega)
              have hdiff : g - a - b = g - (a + b) := by omega
              have h1 : reduceGeneric.go (.generic (g - a) :: rest) b =
                  .generic (g - a - b) :: rest := by
                conv => lhs; rw [reduceGeneric.go]
                simp only [hb0b, Bool.false_eq_true, ↓reduceIte, hgb, hrem2Ne0,
                  List.singleton_append, reduceGeneric_go_zero_af]
              have h2 : reduceGeneric.go (.generic g :: rest) (a + b) =
                  .generic (g - (a + b)) :: rest := by
                conv => lhs; rw [reduceGeneric.go]
                simp only [hab0b, Bool.false_eq_true, ↓reduceIte, hgab, hrem3Ne0,
                  List.singleton_append, reduceGeneric_go_zero_af]
              rw [h1, h2, hdiff]
    | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      simp only [reduceGeneric.go, ih]

/-- CR 702.41b / CR 118.7a: Generic cost reductions compose additively — applying two Affinity
instances of sizes `a` and `b` sequentially equals reducing once by `a + b`. -/
theorem reduceGeneric_add_affinity (cost : ManaCost) (a b : Nat) :
    (cost.reduceGeneric a).reduceGeneric b = cost.reduceGeneric (a + b) := by
  unfold reduceGeneric
  simp [reduceGeneric_go_add_af]

private def listGenericCountAf : List ManaSymbol → Nat
  | [] => 0
  | .generic g :: rest => g + listGenericCountAf rest
  | _ :: rest => listGenericCountAf rest

private theorem genericCount_eq_list_af (cost : ManaCost) :
    cost.genericCount = listGenericCountAf cost.symbols.toList := by
  unfold genericCount
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List ManaSymbol) (init : Nat),
      xs.foldl (fun acc s => match s with | .generic n => acc + n | _ => acc) init =
        init + listGenericCountAf xs by
    have h := this cost.symbols.toList 0
    rw [Nat.zero_add] at h
    exact h
  intro xs
  induction xs with
  | nil => intro init; simp [listGenericCountAf]
  | cons s rest ih =>
    intro init
    cases s with
    | generic g =>
      simp only [List.foldl_cons, listGenericCountAf]
      rw [ih (init + g)]; omega
    | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      simp only [List.foldl_cons, listGenericCountAf]
      exact ih init

private theorem listGenericCount_reduceGeneric_go_af (syms : List ManaSymbol) (left : Nat) :
    listGenericCountAf (reduceGeneric.go syms left) = listGenericCountAf syms - left := by
  induction syms generalizing left with
  | nil => simp [reduceGeneric.go, listGenericCountAf]
  | cons s rest ih =>
    cases s with
    | generic g =>
      unfold reduceGeneric.go
      by_cases h0 : left = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte, listGenericCountAf, Nat.sub_zero]
        have h := ih 0; omega
      · have h0b : (left == 0) = false := beq_false_of_ne h0
        simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hge : left ≥ g
        · simp only [hge, ↓reduceIte, listGenericCountAf]
          rw [ih (left - g)]; omega
        · have hne : (g - left == 0) = false := beq_false_of_ne (by omega)
          simp only [hge, ↓reduceIte, hne, Bool.false_eq_true, List.singleton_append,
            listGenericCountAf]
          have h := ih 0; omega
    | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      simp only [reduceGeneric.go, listGenericCountAf]
      exact ih left

/-- CR 118.7a / CR 702.41a: `ManaCost.reduceGeneric cost n` decreases total numeric generic
mana by `n`, clamping cleanly at `0` (`cost.genericCount - n`). -/
theorem genericCount_reduceGeneric_affinity (cost : ManaCost) (n : Nat) :
    (cost.reduceGeneric n).genericCount = cost.genericCount - n := by
  rw [genericCount_eq_list_af, genericCount_eq_list_af]
  unfold reduceGeneric
  simp [listGenericCount_reduceGeneric_go_af]

private def isNotNumericGenericAf : ManaSymbol → Bool
  | .generic _ => false
  | _ => true

private theorem list_filter_notNumericGeneric_reduceGeneric_go_af (syms : List ManaSymbol)
    (left : Nat) :
    (reduceGeneric.go syms left).filter isNotNumericGenericAf =
      syms.filter isNotNumericGenericAf := by
  induction syms generalizing left with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | generic g =>
      unfold reduceGeneric.go
      split
      · simp only [List.filter_cons, isNotNumericGenericAf]; exact ih 0
      · split
        · simp only [List.filter_cons, isNotNumericGenericAf]; exact ih (left - g)
        · dsimp only; split <;> simp [isNotNumericGenericAf, ih 0]
    | colored _ | colorless | hybrid _ _ | colorlessHybrid _ | twobrid _ | phyrexian _
    | phyrexianColorless | snow | landDrop | legendary | x =>
      simp only [reduceGeneric.go, List.filter_cons, isNotNumericGenericAf, ih left]

/-- CR 118.7a / CR 702.41a: Affinity's generic reduction never reduces colored (`{W}`/`{U}`/
`{B}`/`{R}`/`{G}`), colorless (`{C}`), hybrid, twobrid, or Phyrexian mana symbols (preserving
every non-numeric-`.generic` `ManaSymbol` in exact order; chosen `{X}` is substituted into
numeric generic mana before reduction per CR 107.3 / 107.4b / 601.2f, while snow `{S}` per
CR 107.4h is outside `ManaSymbol`). -/
theorem symbols_filter_notNumericGeneric_reduceGeneric_affinity (cost : ManaCost) (n : Nat) :
    (cost.reduceGeneric n).symbols.filter (fun s => match s with | .generic _ => false | _ => true) =
      cost.symbols.filter (fun s => match s with | .generic _ => false | _ => true) := by
  apply Array.ext'
  rw [Array.toList_filter, Array.toList_filter]
  unfold reduceGeneric
  have hfn : (fun s : ManaSymbol => match s with | .generic _ => false | _ => true) =
      isNotNumericGenericAf := funext fun s => by cases s <;> rfl
  rw [hfn]
  simpa using list_filter_notNumericGeneric_reduceGeneric_go_af cost.symbols.toList n

/-- CR 107.3 / CR 107.4b / CR 601.2f / CR 118.7a / CR 702.41a: Substituting a chosen value `x`
for `{X}` converts `{X}` into numeric generic mana so Affinity's `reduceGeneric n` reduces it
to `x - n`. -/
theorem genericCount_substituteX_x_reduceGeneric_affinity (x n : Nat) :
    ((({ symbols := #[.x] } : ManaCost).substituteX x).reduceGeneric n).genericCount = x - n := by
  rw [genericCount_reduceGeneric_affinity]
  unfold substituteX genericCount
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  by_cases hx : x = 0
  · subst hx; rfl
  · have hxb : (x == 0) = false := beq_false_of_ne hx
    simp [hxb]

/-- CR 107.4d / CR 118.5 / CR 118.7 / CR 202.1b / CR 601.2f / CR 702.41a: When a non-empty
purely generic mana cost `{g}` is reduced by Affinity (`n ≥ g`), `ManaCost.afterReduction` yields
payable `ManaCost.zero` (`{0}`), not an unpayable empty mana cost. -/
theorem afterReduction_ofGeneric_ge_eq_zero_affinity (g n : Nat) (hg : 0 < g) (hle : g ≤ n) :
    ManaCost.afterReduction (ManaCost.ofGeneric g) ((ManaCost.ofGeneric g).reduceGeneric n) =
      ManaCost.zero := by
  have hgne : (g == 0) = false := beq_false_of_ne (by omega)
  have hnne : (n == 0) = false := beq_false_of_ne (by omega)
  unfold ManaCost.ofGeneric ManaCost.afterReduction ManaCost.reduceGeneric
  simp [hgne, hnne, reduceGeneric.go, hle]

end ManaCost

namespace CardDef

/-- CR 202.3 / CR 118.7 / CR 702.41a: Adding or modifying Affinity keywords on `c` never
changes `c.manaValue`. -/
theorem manaValue_with_affinity (c : CardDef) (forWhat : ObjectFilter) :
    ({ c with keywords := KeywordAbility.add c.keywords (.affinity forWhat) }).manaValue =
      c.manaValue := rfl

end CardDef

namespace Game

/-- CR 202.3 / CR 118.7 / CR 702.41a: Adding or modifying Affinity keywords on `face` never
changes `Game.actualCastManaValue g card face`. -/
theorem actualCastManaValue_with_affinity (g : Game) (card : GameObject) (face : CardDef)
    (forWhat : ObjectFilter) :
    g.actualCastManaValue card
        { face with keywords := KeywordAbility.add face.keywords (.affinity forWhat) } =
      g.actualCastManaValue card face := rfl

/-- CR 702.41a–b / CR 601.2f: Exact closed-form `Game.applyCastCostReductions` for a spell
carrying any array of target-free Affinity instances `fs.map KeywordAbility.affinity` (and no
other peer/self/this-turn cost reductions): substitutes `card.chosenX` first and then reduces
generic mana by the cumulative sum of `affinityFilterReduction` across `fs`. -/
theorem applyCastCostReductions_affinity_exact (g : Game) (card : GameObject) (face : CardDef)
    (start : ManaCost) (caster : PlayerId) (fs : Array ObjectFilter)
    (hnt : ∀ f ∈ fs, f.mentionsTarget = false)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ∃ f, ab = KeywordAbility.affinityCostMod f)
    (hstat : g.staticAbilities (affinityEvalSpellObj
      (if card.controller.isSome then card else { card with controller := some caster })
      face caster) = #[])
    (hkw : KeywordAbility.merge
      (g.currentKeywords (affinityEvalSpellObj
        (if card.controller.isSome then card else { card with controller := some caster })
        face caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj
        (if card.controller.isSome then card else { card with controller := some caster })
        face caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj
          (if card.controller.isSome then card else { card with controller := some caster })
          face caster)) =
      fs.map KeywordAbility.affinity)
    (hnoTurn :
      let cardForCaster :=
        if card.controller.isSome then card else { card with controller := some caster }
      let cda := g.faceCdaCharacteristics cardForCaster face
      thisTurnSpellCostReduction g caster cda.1 cda.2.1 (some cardForCaster) = 0) :
    let cardForCaster :=
      if card.controller.isSome then card else { card with controller := some caster }
    g.applyCastCostReductions card face start (some caster) =
      (match card.chosenX with | none => start | some x => start.substituteX x).reduceGeneric
        (fs.foldl (fun acc f =>
          acc + affinityFilterReduction g (affinityEvalSelfEnv g cardForCaster caster) f) 0) := by
  unfold applyCastCostReductions
  dsimp only [Option.getD_some]
  rw [evalSpellCostMods_affinity_exact g _ face caster false false fs hnt hpeers hstat hkw]
  dsimp only
  rw [hnoTurn, Nat.add_zero]
  rfl

private theorem playManaCost_direct_eq_af (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (increase : ManaCost) (explicitAltCost : Bool)
    (hctrl : card.controller = some caster)
    (hnonEmpty : face.manaCost.symbols.isEmpty = false)
    (hnoFreeRG : g.pendingFreeRGCreature = none)
    (hnoFreeNext : g.nextSpellFreeThisTurn caster = #[])
    (hnoAnyType : g.playerCanSpendAnyTypeManaForSpell caster card face = false) :
    let printedMc? := g.actualPrintedManaCost? card face
    let usedAltCost := explicitAltCost || printedMc?.isNone || printedMc?.any (fun mc => mc != face.manaCost)
    let checkFreeAlt := !usedAltCost
    let checkOmni := checkFreeAlt && card.zone == .hand caster && printedMc?.any (fun mc => !mc.containsX)
    let mods := g.evalSpellCostMods card face caster checkFreeAlt checkOmni
    let (faceTypes, faceSups, _) := g.faceCdaCharacteristics card face
    let cmdTax :=
      if card.zone == .command && card.isCommander then
        2 * GameEvent.commanderCastCountFromCommandFor g.events caster card.printed
      else 0
    let tax := mods.increase + cmdTax + g.spellCostIncreaseByRule caster
    let effInc := if tax == 0 then increase else increase.addCost (ManaCost.ofGeneric tax)
    let totalRed := mods.reduction + thisTurnSpellCostReduction g caster faceTypes faceSups (some card)
    let omnipresent := checkOmni && mods.omnipresent
    let freeSelf := checkFreeAlt && !omnipresent && mods.freeSelf
    let baseStart := if omnipresent || freeSelf then ManaCost.empty else face.manaCost
    let withInc := baseStart.addCost effInc
    let withX := match card.chosenX with | none => withInc | some x => withInc.substituteX x
    let afterColOnly := mods.coloredOnlyManaReds.foldl (fun acc r => acc.reduceColoredOnly r) withX
    let afterManaReds := mods.manaReds.foldl (fun acc r => acc.reduceByCost r) afterColOnly
    g.playManaCost card face increase none (some false) explicitAltCost false (some false) =
      ManaCost.afterReduction face.manaCost (afterManaReds.reduceGeneric totalRed) := by
  have hstart : g.playCostStart card face (some false) (some false) = face.manaCost := rfl
  have hor : ((none : Option PlayPermission) <|> none) = none := rfl
  unfold playManaCost
  simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, hor, hctrl, Option.getD_some,
    Option.isSome_some, Bool.false_and, Bool.and_false, Bool.and_true,
    Bool.or_false, Bool.false_or, Option.map_none, Option.bind_none, Option.any_none,
    Option.getD_none, Option.isSome_none, hnoFreeRG, hnoFreeNext, Array.any_empty, hnoAnyType, hstart, Nat.add_zero, hnonEmpty]
  rfl

/-- CR 702.41a–b / CR 601.2f / CR 118.7a / CR 118.9d: Exact closed-form `Game.playManaCost`
for a spell with a non-empty `face.manaCost` cast directly (normal cast or explicit alternative
cost, including any additional cost / tax `increase` and `{X}` choice `card.chosenX`) with any
array of target-free Affinity instances `fs.map KeywordAbility.affinity` and no other cost
modifiers: additional costs, commander tax, and `{X}` substitution are applied BEFORE reducing
generic mana by the cumulative Affinity reduction across `fs`, and the final cost is normalized
by `ManaCost.afterReduction`. -/
theorem playManaCost_affinity_exact (g : Game) (card : GameObject) (face : CardDef)
    (caster : PlayerId) (increase : ManaCost) (explicitAltCost : Bool) (fs : Array ObjectFilter)
    (hnt : ∀ f ∈ fs, f.mentionsTarget = false)
    (hctrl : card.controller = some caster)
    (hnonEmpty : face.manaCost.symbols.isEmpty = false)
    (hnoFreeRG : g.pendingFreeRGCreature = none)
    (hnoFreeNext : g.nextSpellFreeThisTurn caster = #[])
    (hnoAnyType : g.playerCanSpendAnyTypeManaForSpell caster card face = false)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ∃ f, ab = KeywordAbility.affinityCostMod f)
    (hstat : g.staticAbilities (affinityEvalSpellObj card face caster) = #[])
    (hkw : KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face caster)) =
      fs.map KeywordAbility.affinity)
    (hnoTurn : let (ft, fsup, _) := g.faceCdaCharacteristics card face
      thisTurnSpellCostReduction g caster ft fsup (some card) = 0)
    (hnoTax : g.spellCostIncreaseByRule caster = 0) :
    let cmdTax :=
      if card.zone == .command && card.isCommander then
        2 * GameEvent.commanderCastCountFromCommandFor g.events caster card.printed
      else 0
    let totInc := if cmdTax == 0 then increase else increase.addCost (ManaCost.ofGeneric cmdTax)
    let withInc := face.manaCost.addCost totInc
    let withX := match card.chosenX with | none => withInc | some x => withInc.substituteX x
    let red := fs.foldl (fun acc f =>
      acc + affinityFilterReduction g (affinityEvalSelfEnv g card caster) f) 0
    g.playManaCost card face increase none (some false) explicitAltCost false (some false) =
      ManaCost.afterReduction face.manaCost (withX.reduceGeneric red) := by
  rw [playManaCost_direct_eq_af g card face caster increase explicitAltCost hctrl hnonEmpty hnoFreeRG hnoFreeNext hnoAnyType]
  dsimp only
  rw [evalSpellCostMods_affinity_exact g card face caster _ _ fs hnt hpeers hstat hkw]
  dsimp only
  rw [hnoTurn, hnoTax]
  simp only [Nat.zero_add, Nat.add_zero, Bool.and_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte]
  rfl

/-- CR 702.41a–b / CR 118.9d (Alternative cost compatibility): Under an explicit alternative
cost (`explicitAltCost := true`, passed via `altFace.manaCost`), `playManaCost_affinity_exact`
still applies Affinity's full cumulative generic reduction to that alternative cost (after any
additional costs / taxes and `{X}` substitution). -/
theorem playManaCost_affinity_altCost (g : Game) (card : GameObject) (altFace : CardDef)
    (caster : PlayerId) (increase : ManaCost) (fs : Array ObjectFilter)
    (hnt : ∀ f ∈ fs, f.mentionsTarget = false)
    (hctrl : card.controller = some caster)
    (hnonEmpty : altFace.manaCost.symbols.isEmpty = false)
    (hnoFreeRG : g.pendingFreeRGCreature = none)
    (hnoFreeNext : g.nextSpellFreeThisTurn caster = #[])
    (hnoAnyType : g.playerCanSpendAnyTypeManaForSpell caster card altFace = false)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ∃ f, ab = KeywordAbility.affinityCostMod f)
    (hstat : g.staticAbilities (affinityEvalSpellObj card altFace caster) = #[])
    (hkw : KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card altFace caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card altFace caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj card altFace caster)) =
      fs.map KeywordAbility.affinity)
    (hnoTurn : let (ft, fsup, _) := g.faceCdaCharacteristics card altFace
      thisTurnSpellCostReduction g caster ft fsup (some card) = 0)
    (hnoTax : g.spellCostIncreaseByRule caster = 0) :
    let cmdTax :=
      if card.zone == .command && card.isCommander then
        2 * GameEvent.commanderCastCountFromCommandFor g.events caster card.printed
      else 0
    let totInc := if cmdTax == 0 then increase else increase.addCost (ManaCost.ofGeneric cmdTax)
    let withInc := altFace.manaCost.addCost totInc
    let withX := match card.chosenX with | none => withInc | some x => withInc.substituteX x
    let red := fs.foldl (fun acc f =>
      acc + affinityFilterReduction g (affinityEvalSelfEnv g card caster) f) 0
    g.playManaCost card altFace increase none (some false) true false (some false) =
      ManaCost.afterReduction altFace.manaCost (withX.reduceGeneric red) :=
  playManaCost_affinity_exact g card altFace caster increase true fs hnt
    hctrl hnonEmpty hnoFreeRG hnoFreeNext hnoAnyType hpeers hstat hkw hnoTurn hnoTax

/-- CR 702.41a (Explicit static-wording equivalence at `playManaCost`): Replacing one
target-free `.affinity forWhat` on a spell with `KeywordAbility.affinityCostMod forWhat` in its
static abilities (keeping the same `manaCost`, `name`, and CDA characteristics) produces the
exact same `Game.playManaCost` under direct normal or explicit-alternative casting. -/
theorem playManaCost_affinity_eq_explicit_static (g : Game) (card : GameObject)
    (face1 face2 : CardDef) (caster : PlayerId) (increase : ManaCost) (explicitAltCost : Bool)
    (forWhat : ObjectFilter) (hnt : forWhat.mentionsTarget = false)
    (baseStatics : Array StaticAbility) (baseKws : Array KeywordAbility)
    (hctrl : card.controller = some caster)
    (hnonEmpty : face1.manaCost.symbols.isEmpty = false)
    (hnoFreeRG : g.pendingFreeRGCreature = none)
    (hnoFreeNext : g.nextSpellFreeThisTurn caster = #[])
    (hnoAnyType1 : g.playerCanSpendAnyTypeManaForSpell caster card face1 = false)
    (hnoAnyType2 : g.playerCanSpendAnyTypeManaForSpell caster card face2 = false)
    (hmc : face1.manaCost = face2.manaCost)
    (hname : face1.name = face2.name)
    (hcda : g.faceCdaCharacteristics card face1 = g.faceCdaCharacteristics card face2)
    (hpeers : ∀ o ∈ g.battlefield ++ g.zoneObjects .command,
      ∀ ab ∈ g.staticAbilities o, ∃ f, ab = KeywordAbility.affinityCostMod f)
    (hs1 : g.staticAbilities (affinityEvalSpellObj card face1 caster) = baseStatics)
    (hs2 : g.staticAbilities (affinityEvalSpellObj card face2 caster) =
      baseStatics.push (KeywordAbility.affinityCostMod forWhat))
    (hk1 : KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face1 caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face1 caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face1 caster)) =
      baseKws.push (.affinity forWhat))
    (hk2 : KeywordAbility.merge (g.currentKeywords (affinityEvalSpellObj card face2 caster))
      (g.staticSpellKeywordGrants caster (affinityEvalSpellObj card face2 caster) ++
        g.matchingNextSpellKeywords caster (affinityEvalSpellObj card face2 caster)) =
      baseKws) :
    g.playManaCost card face1 increase none (some false) explicitAltCost false (some false) =
      g.playManaCost card face2 increase none (some false) explicitAltCost false (some false) := by
  have hnonEmpty2 : face2.manaCost.symbols.isEmpty = false := hmc ▸ hnonEmpty
  have hprinted : g.actualPrintedManaCost? card face1 = g.actualPrintedManaCost? card face2 := by
    unfold actualPrintedManaCost?
    simp only [hname]
  have ht : (g.faceCdaBase card face1).types = (g.faceCdaBase card face2).types :=
    congrArg Prod.fst hcda
  have hs : (g.faceCdaBase card face1).supertypes = (g.faceCdaBase card face2).supertypes :=
    congrArg (fun x => x.2.1) hcda
  rw [playManaCost_direct_eq_af g card face1 caster increase explicitAltCost hctrl hnonEmpty hnoFreeRG hnoFreeNext hnoAnyType1,
    playManaCost_direct_eq_af g card face2 caster increase explicitAltCost hctrl hnonEmpty2 hnoFreeRG hnoFreeNext hnoAnyType2]
  rw [hprinted, hmc, ht, hs]
  rw [evalSpellCostMods_affinity_eq_explicit_static g card face1 face2 caster _ _ forWhat hnt
    baseStatics baseKws hpeers hs1 hs2 hk1 hk2]

end Game
end Mtg.Engine
