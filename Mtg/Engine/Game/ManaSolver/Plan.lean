import Mtg.Engine.Game.ManaSolver.Flow

/-!
# Concrete Mana Payment Planning & Preferred Tap Selection (CR 601.2g–h)

Concrete plain `{T}` mana payment plans (`ManaPlan`, `planPrepared`,
`planManaPayment`, `planStandaloneManaPayment`), cost-preserving subset checks
(`hasCostPreservingPaymentSubset`), and preferred next-tap selection.
-/

namespace Mtg.Engine
namespace Game

/-! ### Concrete Payment Planning & Preferred Tap Selection -/

/-- Concrete plain `{T}` mana payment plan: ordered list of `(source, choice)`
steps whose combined mana plus the current pool pays the target cost. -/
structure ManaPlan where
  steps : Array (GameObject × TapManaChoice) := #[]
deriving Inhabited

/-- Whether activating `ch` covers more of `cost` than `pool`. -/
def choiceHelpsPay (pool : ManaPool) (ch : TapManaChoice)
    (cost : ManaCost) (spend : ManaSpend := {}) : Bool :=
  if ch.totalSize == 0 then false
  else
    let covered (pl : ManaPool) := pl.coveredMana cost spend
    covered (ch.applyToPool pool) > covered pool

/-- Whether `(src, t)` is a better next tap than `(bestSrc, bestT)`: avoid
creatures (and artifacts when `avoidArtifacts` is set) when another source
helps, then prefer colorless. Equal ranks keep the earlier source. -/
def betterManaTap (g : Game) (src : GameObject) (t : ManaType)
    (bestSrc : GameObject) (bestT : ManaType) (avoidArtifacts : Bool := false) : Bool :=
  let penalize (o : GameObject) : Bool :=
    g.isCreature o || (avoidArtifacts && g.isArtifact o)
  (!penalize src && penalize bestSrc) ||
    (penalize src == penalize bestSrc && !g.isCreature src && g.isCreature bestSrc) ||
    (penalize src == penalize bestSrc && g.isCreature src == g.isCreature bestSrc &&
      t == .colorless && bestT != .colorless)

private def sourceTapRank (g : Game) (o : GameObject) (avoidArtifacts : Bool) : Nat :=
  if g.isCreature o then 2
  else if avoidArtifacts && g.isArtifact o then 1
  else 0

private def rankUnitCost : Nat → Int
  | 0 => 100
  | 1 => 1000
  | _ => 10000

/-- Select the best `TapManaChoice` among `choices` for `pool` and `cost`:
prefer single-type `.tapForMana` choices when viable, otherwise mixed-color
`.combination` tuples that cover the most symbols / unmet colors. -/
private def pickViableTapChoice (pool : ManaPool) (cost : ManaCost)
    (spend : ManaSpend) (viable : Array TapManaChoice) : Option TapManaChoice :=
  if viable.isEmpty then none
  else
    let singleViable := viable.filter (fun (ch : TapManaChoice) => ch.singleTapType?.isSome)
    if !singleViable.isEmpty then
      let first := singleViable[0]!
      match Color.all.findSome? (fun c =>
        let req := cost.coloredCount c
        let held := pool.usable (.colored c) spend
        if held < req then
          singleViable.find? (fun (ch : TapManaChoice) => ch.singleTapType? == some (.colored c))
        else none) with
      | some ch => some ch
      | none =>
        (singleViable.find? (fun (ch : TapManaChoice) => ch.singleTapType? == some .colorless)).orElse
          (fun _ => some first)
    else
      let covered (pl : ManaPool) := pl.coveredMana cost spend
      viable.foldl (fun best? (ch : TapManaChoice) =>
        match best? with
        | none => some ch
        | some b =>
          if covered (ch.applyToPool pool) > covered (b.applyToPool pool) then some ch
          else some b) none

/-- Best `TapManaChoice` on `(src, types)` that helps pay `cost` (including
mixed-color `.combination` tuples when no single-color tap leaves `others`
payable). -/
def preferredManaChoice (g : Game) (p : PlayerId) (src : GameObject)
    (types : Array ManaType) (cost : ManaCost)
    (others : List (GameObject × Array ManaType) := []) (spend : ManaSpend := {})
    (prop? : Option ProposedSpell := none) : Option TapManaChoice :=
  let pool := (g.player p).manaPool
  let allChoices := g.tapChoicesForSource src types cost (prop? := prop?) (spend := spend)
  let helpful := allChoices.filter (fun (ch : TapManaChoice) =>
    choiceHelpsPay pool ch cost spend)
  let payable :=
    g.canPayFromSources pool cost ((src, types) :: others) spend prop?
  let viable :=
    if payable then
      helpful.filter (fun (ch : TapManaChoice) =>
        g.canPayFromSources (ch.applyToPool pool) cost others spend prop?)
    else helpful
  pickViableTapChoice pool cost spend viable

/-- A mana type among `types` that helps pay remaining symbols of `cost`. -/
def preferredManaType (g : Game) (p : PlayerId) (src : GameObject)
    (types : Array ManaType) (cost : ManaCost)
    (others : List (GameObject × Array ManaType) := []) (spend : ManaSpend := {}) :
    Option ManaType :=
  (g.preferredManaChoice p src types cost others spend).map
    TapManaChoice.primaryType

/-- Build concrete single-unit `(GameObject × TapManaChoice)` steps from a
`solveFlowForParsedCost` bucket assignment. -/
private def materializeSingleSteps (bucketSources : Array (Array PreparedManaSource))
    (assigns : Array (Array Nat)) : Array (GameObject × TapManaChoice) := Id.run do
  let mut steps : Array (GameObject × TapManaChoice) := #[]
  for k in [0 : bucketSources.size] do
    let srcs := bucketSources[k]!
    let row := assigns[k]!
    let mut sIdx : Nat := 0
    -- Colorless first (t = 5), then W..G, so earlier sources tap for colorless when tied.
    let typeOrder : Array Nat := #[5, 0, 1, 2, 3, 4]
    for t in typeOrder do
      let need := row[t]!
      for _ in [0 : need] do
        if h : sIdx < srcs.size then
          let s := srcs[sIdx]
          sIdx := sIdx + 1
          let ch :=
            match s.singleChoiceIdx[t]! with
            | some cIdx => s.choices[cIdx]!
            | none => s.choices[0]!
          steps := steps.push (s.obj, ch)
  return steps

/-- Compute an optimal concrete `ManaPlan` over `sources` paying `cost` from
`pool`, minimizing creature/artifact taps and dropping redundant multi-unit
sources. -/
partial def planPrepared (g : Game) (pool : ManaPool) (sources : Array PreparedManaSource)
    (cost : ManaCost) (spend : ManaSpend := {}) (avoidArtifacts : Bool := false) :
    Option ManaPlan := Id.run do
  if pool.canPay cost spend then
    return some { steps := #[] }
  let pc := parseManaCost cost spend
  let poolVec := pool.spendableVec spend
  let mut bucketKeys : Array (Nat × Nat) := #[]
  let mut bucketSources : Array (Array PreparedManaSource) := #[]
  let mut detMulti : Array (PreparedManaSource × Nat × ManaVec × Int) := #[]
  let mut branchMulti : Array (PreparedManaSource × Int) := #[]
  for s in sources do
    let rk := sourceTapRank g s.obj avoidArtifacts
    let uc := rankUnitCost rk
    if s.isSingleUnit then
      let key := (s.singleMask, rk)
      match bucketKeys.findIdx? (· == key) with
      | some j => bucketSources := bucketSources.set! j (bucketSources[j]!.push s)
      | none =>
        bucketKeys := bucketKeys.push key
        bucketSources := bucketSources.push #[s]
    else if s.spendableChoices.size == 1 then
      let (v, _, cIdx) := s.spendableChoices[0]!
      detMulti := detMulti.push (s, cIdx, v, uc)
    else
      branchMulti := branchMulti.push (s, uc)
  let singleBuckets : Array SingleBucket :=
    (List.range bucketKeys.size).toArray.map fun k =>
      { mask := bucketKeys[k]!.1
        cap := bucketSources[k]!.size
        unitCost := rankUnitCost bucketKeys[k]!.2 }
  let tryWithMulti (chosenMulti : Array (PreparedManaSource × Nat × ManaVec × Int)) :
      Option (Int × Array (GameObject × TapManaChoice)) := Id.run do
    -- Sort chosen multi-unit sources by rank ascending so we prune higher-rank / later ones first.
    let mut active := chosenMulti.qsort (fun a b => a.2.2.2 < b.2.2.2)
    let multiVec (arr : Array (PreparedManaSource × Nat × ManaVec × Int)) : ManaVec :=
      arr.foldl (fun acc (_, _, v, _) => manaVecAdd acc v) poolVec
    let multiCost (arr : Array (PreparedManaSource × Nat × ManaVec × Int)) : Int :=
      arr.foldl (fun acc (_, _, _, uc) => acc + uc) 0
    let some (initFlowCost, initAssign) :=
        solveFlowForParsedCost (multiVec active) singleBuckets pc (findMinCost := true)
      | return none
    let mut bestFlowCost := initFlowCost
    let mut bestAssign := initAssign
    let mut bestTotalCost := initFlowCost + multiCost active
    -- Drop redundant multi-unit sources in reverse preference order (creatures & later sources first).
    let mut i := active.size
    while i > 0 do
      i := i - 1
      let cand := active.eraseIdxIfInBounds i
      if let some (fc, fa) := solveFlowForParsedCost (multiVec cand) singleBuckets pc (findMinCost := true) then
        let tc := fc + multiCost cand
        if tc ≤ bestTotalCost then
          active := cand
          bestFlowCost := fc
          bestAssign := fa
          bestTotalCost := tc
    let mut steps : Array (GameObject × TapManaChoice) := #[]
    for (s, cIdx, _, _) in active do
      steps := steps.push (s.obj, s.choices[cIdx]!)
    steps := steps ++ materializeSingleSteps bucketSources bestAssign
    return some (bestTotalCost, steps)
  let bestSol? : Option (Int × Array (GameObject × TapManaChoice)) :=
    if branchMulti.isEmpty then
      tryWithMulti detMulti
    else Id.run do
      -- Group identical branching multi-unit sources by their spendable vector signatures.
      let mut groups : Array (Array ManaVec × Array (PreparedManaSource × Int)) := #[]
      for (s, uc) in branchMulti do
        let vecs := s.spendableChoices.map (·.1)
        match groups.findIdx? (fun (vs, _) => vs == vecs) with
        | some j =>
          let (vs, arr) := groups[j]!
          groups := groups.set! j (vs, arr.push (s, uc))
        | none => groups := groups.push (vecs, #[(s, uc)])
      let rec goBranch (gIdx : Nat)
          (picked : Array (PreparedManaSource × Nat × ManaVec × Int))
          (best? : Option (Int × Array (GameObject × TapManaChoice))) :
          Option (Int × Array (GameObject × TapManaChoice)) :=
        if gIdx ≥ groups.size then
          match tryWithMulti (detMulti ++ picked) with
          | none => best?
          | some sol@(tc, _) =>
            match best? with
            | none => some sol
            | some (bc, _) => if tc < bc then some sol else best?
        else
          let (vecs, members) := groups[gIdx]!
          foldMultisetVecs vecs members.size best? (fun _ => false) fun _ counts acc =>
            let nextPicked := Id.run do
              let mut out := picked
              let mut mIdx : Nat := 0
              for vIdx in [0 : counts.size] do
                let take := counts[vIdx]!
                for _ in [0 : take] do
                  if h : mIdx < members.size then
                    let (s, uc) := members[mIdx]
                    mIdx := mIdx + 1
                    let (v, _, cIdx) := s.spendableChoices[vIdx]!
                    out := out.push (s, cIdx, v, uc)
              return out
            goBranch (gIdx + 1) nextPicked acc
      goBranch 0 #[] none
  match bestSol? with
  | none => return none
  | some (_, rawSteps) =>
    -- Order steps greedily by `betterManaTap` so step 0 matches preferred interactive order.
    let mut rem := rawSteps
    let mut ordered : Array (GameObject × TapManaChoice) := #[]
    while !rem.isEmpty do
      let mut bestIdx : Nat := 0
      for i in [1 : rem.size] do
        let (src, ch) := rem[i]!
        let (bSrc, bCh) := rem[bestIdx]!
        if g.betterManaTap src ch.primaryType bSrc bCh.primaryType (avoidArtifacts := avoidArtifacts) then
          bestIdx := i
      ordered := ordered.push rem[bestIdx]!
      rem := rem.eraseIdxIfInBounds bestIdx
    return some { steps := ordered }

/-- Equivalence-class signature for critical mana sources when checking/planning
post-mana cost preservation (uses `effectiveCrewPowerInt`, CR 601.2g–h / 702.122a). -/
abbrev PostManaSourceKey :=
  Bool × Bool × Bool × Bool × Bool × Int × Array Bool ×
    Array (Array ManaType × Array ManaUnit × Option ManaSpendRestriction × Array SpellRiderSpec)

def postManaSourceKey (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (allPicks : Array CostPick) (sacSrc discSrc : Bool)
    (o : GameObject) (choices : Array TapManaChoice) : PostManaSourceKey :=
  let pickMask :=
    allPicks.map fun pk =>
      g.costPickAllows p prop.sourceId pk o
        (tapSource := prop.tapSource)
        (sacrificeOrExileSource := sacSrc)
        (discardOrExileHandSource := discSrc)
  let effPow : Int :=
    match prop.sourceId with
    | some sid => g.effectiveCrewPowerInt o sid
    | none => g.power o
  (some o.id == prop.sourceId, o.attachedTo == prop.sourceId,
    prop.teamworkCreatures.contains o.id,
    g.isCreature o, g.isArtifact o, effPow, pickMask,
    choices.map (fun (ch : TapManaChoice) => (ch.baseAdded, ch.extraRed, ch.restriction, ch.riders)))

def proposalPostManaCritInfo (prop : ProposedSpell) :
    Array CostPick × Bool × Bool :=
  let allPicks : Array CostPick :=
    if prop.kind != .activatedAbility then #[]
    else
      match prop.activation with
      | some ab =>
        costPicksWithSacrificeOther (costPicksOf ab)
          (prop.needsSacrificeOther || ab.cost.sacrificeAnotherCreatureOrArtifact)
      | none => #[]
  let sacSrc :=
    prop.sacrificeSource ||
      prop.activation.any (fun ab => ab.cost.sacrificeSource || ab.cost.exileSourceFromBattlefield)
  let discSrc :=
    prop.discardSource ||
      prop.activation.any (fun ab => ab.cost.discardSource || ab.cost.exileSourceFromHand)
  (allPicks, sacSrc, discSrc)

def isCriticalPostManaSource (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (allPicks : Array CostPick) (sacSrc discSrc : Bool) (o : GameObject) : Bool :=
  g.isCreature o || g.isArtifact o ||
    (prop.tapSource && prop.sourceId == some o.id) ||
    prop.teamworkCreatures.contains o.id ||
    allPicks.any fun pk =>
      match pk with
      | .custom (.tapObjects ..) | .custom (.or _) =>
        g.costPickAllows p prop.sourceId pk o
          (tapSource := prop.tapSource)
          (sacrificeOrExileSource := sacSrc)
          (discardOrExileHandSource := discSrc)
      | _ => false

/-- Core cost-preserving subset / plan solver shared by
`hasCostPreservingPaymentSubset` and `planManaPayment` (CR 601.2g–h).
Prepares each source once, solves non-critical sources via compact flow, and
collapses skipped identical critical sources using `effectiveCrewPowerInt`. -/
partial def findCostPreservingPrepared? (g : Game) (pool : ManaPool) (cost : ManaCost)
    (prepared : Array PreparedManaSource) (spend : ManaSpend)
    (prop? : Option (PlayerId × ProposedSpell))
    (preTappedIds : Array ObjectId := #[])
    (avoidArtifacts : Bool := false)
    (needPlan : Bool := false) : Option ManaPlan :=
  let pc := parseManaCost cost spend
  let poolVec := pool.spendableVec spend
  match prop? with
  | none =>
    if needPlan then g.planPrepared pool prepared cost spend (avoidArtifacts := avoidArtifacts)
    else if canPayPrepared poolVec prepared pc then some { steps := #[] }
    else none
  | some (p, prop) =>
    if !g.tapPreservesPostManaCosts p prop preTappedIds then none
    else if g.tapPreservesPostManaCosts p prop (preTappedIds ++ prepared.map (·.obj.id)) then
      if needPlan then g.planPrepared pool prepared cost spend (avoidArtifacts := avoidArtifacts)
      else if canPayPrepared poolVec prepared pc then some { steps := #[] }
      else none
    else
      let (allPicks, sacSrc, discSrc) := proposalPostManaCritInfo prop
      let (critArr, freeArr) :=
        prepared.partition (fun s => isCriticalPostManaSource g p prop allPicks sacSrc discSrc s.obj)
      let keyedCrit : Array (PreparedManaSource × PostManaSourceKey) :=
        critArr.map fun s => (s, postManaSourceKey g p prop allPicks sacSrc discSrc s.obj s.choices)
      let rec go (curPool : ManaPool) (curVec : ManaVec) (chosenIds : Array ObjectId)
          (chosenSteps : Array (GameObject × TapManaChoice))
          (skippedKeys : Array PostManaSourceKey) (idx : Nat) : Option ManaPlan :=
        if !g.tapPreservesPostManaCosts p prop chosenIds then none
        else if canPayPrepared curVec freeArr pc then
          if !needPlan then some { steps := #[] }
          else
            match g.planPrepared curPool freeArr cost spend (avoidArtifacts := avoidArtifacts) with
            | some freePlan => some { steps := chosenSteps ++ freePlan.steps }
            | none => none
        else
          let remPrepared := (keyedCrit.extract idx keyedCrit.size).map (·.1)
          if !canPayPrepared curVec (remPrepared ++ freeArr) pc then none
          else if h : idx ≥ keyedCrit.size then none
          else
            let (s, k) := keyedCrit[idx]
            let tryTap : Option ManaPlan :=
              if skippedKeys.contains k then none
              else
                s.spendableChoices.findSome? fun (v, _, cIdx) =>
                  let ch := s.choices[cIdx]!
                  let nextPool := if needPlan then ch.applyToPool curPool else curPool
                  let nextSteps := if needPlan then chosenSteps.push (s.obj, ch) else chosenSteps
                  go nextPool (manaVecAdd curVec v) (chosenIds.push s.obj.id)
                    nextSteps skippedKeys (idx + 1)
            match tryTap with
            | some pl => some pl
            | none =>
              let nextSkip := if skippedKeys.contains k then skippedKeys else skippedKeys.push k
              go curPool curVec chosenIds chosenSteps nextSkip (idx + 1)
      go pool poolVec preTappedIds #[] #[] 0

/-- Whether some subset of `sources` (combined with `preTappedIds` and `pool`)
pays `cost` while preserving `prop?`'s unpaid post-mana `.crew` and tap
`CostPick` costs (CR 601.2g–h). Collapses skipped identical sources so 20+
homogeneous dorks/artifacts never branch exponentially. -/
def hasCostPreservingPaymentSubset (g : Game) (pool : ManaPool) (cost : ManaCost)
    (sources : Array (GameObject × Array ManaType))
    (spend : ManaSpend := {})
    (prop? : Option (PlayerId × ProposedSpell) := none)
    (preTappedIds : Array ObjectId := #[]) : Bool :=
  let activeProp? := prop?.map (·.2)
  let prepared := sources.filterMap fun (src, types) =>
    g.prepareManaSource src types cost spend activeProp? (needSingleTapResolution := false)
  (findCostPreservingPrepared? g pool cost prepared spend prop? preTappedIds (needPlan := false)).isSome

/-- Plan a complete sequence of plain `{T}` mana activations to pay `prop` while
preserving `prop`'s unpaid post-mana costs (CR 601.2g–h). Returns `some plan`
with `plan.steps` empty if the pool already pays `prop.cost`, or `none` if plain
sources cannot pay `prop.cost`. -/
def planManaPayment (g : Game) (p : PlayerId) (prop : ProposedSpell) : Option ManaPlan :=
  let spend := g.proposedManaSpend prop
  let pool := (g.player p).manaPool
  if pool.canPay prop.cost spend then some { steps := #[] }
  else
    let sources := g.manaSourcesForProposed p prop
    let avoidArtifacts : Bool :=
      prop.kind == .activatedAbility &&
        prop.activation.any (fun ab => (costPicksOf ab).contains .tapTwoUntappedArtifacts)
    let prepared := sources.filterMap fun (src, types) =>
      g.prepareManaSource src types prop.cost spend (some prop) (needSingleTapResolution := true)
    findCostPreservingPrepared? g pool prop.cost prepared spend (some (p, prop)) #[]
      (avoidArtifacts := avoidArtifacts) (needPlan := true)

/-- Plan a complete sequence of plain `{T}` mana activations to pay a standalone
`cost` (e.g. ward or resolution mana payment, CR 605.3a / 702.21a). -/
def planStandaloneManaPayment (g : Game) (p : PlayerId) (cost : ManaCost)
    (spend : ManaSpend := {}) : Option ManaPlan :=
  let spend := g.withSpendAsAnyColor p spend none
  let pool := (g.player p).manaPool
  if pool.canPay cost spend then some { steps := #[] }
  else
    let prepared := (g.manaSources p).filterMap fun (src, types) =>
      g.prepareManaSource src types cost spend none (needSingleTapResolution := true)
    g.planPrepared pool prepared cost spend (avoidArtifacts := false)

/-- Next plain `{T}` mana choice to activate for `prop` (supporting both
`.tapForMana` single-type taps and mixed-color `.combination` tuples via
`.activateManaAbility`). -/
def preferredManaTapChoice (g : Game) (p : PlayerId) (prop : ProposedSpell) :
    Option (GameObject × TapManaChoice) :=
  let spend := g.proposedManaSpend prop
  let pool := (g.player p).manaPool
  let avoidArtifacts : Bool :=
    prop.kind == .activatedAbility &&
      prop.activation.any (fun ab => (costPicksOf ab).contains .tapTwoUntappedArtifacts)
  let planned? : Option (GameObject × TapManaChoice) :=
    match g.planManaPayment p prop with
    | some plan =>
      if plan.steps.isEmpty then none
      else
        let helpful := plan.steps.filter (fun (_, ch) => choiceHelpsPay pool ch prop.cost spend)
        let cands := if helpful.isEmpty then plan.steps else helpful
        let pc := parseManaCost prop.cost spend
        let poolVec := pool.spendableVec spend
        let anyColorNeed : Bool :=
          (List.range 5).any (fun ci => pc.fixedNeed[ci]! > poolVec[ci]!) ||
            !pc.hybrids.isEmpty || !pc.twobrids.isEmpty
        let meetsRequiredColor (ch : TapManaChoice) : Bool :=
          match ch.primaryType with
          | .colorless => spend.spendAsAnyColor && anyColorNeed
          | .colored c =>
            let i := manaTypeIdx (.colored c)
            pc.fixedNeed[i]! > poolVec[i]! ||
              pc.hybrids.any (fun (a, b, _) => a == i || b == i) ||
              pc.twobrids.any (fun (ci, _) => ci == i) ||
              ((spend.spendAsAnyColor || spend.spendColorAsAny.contains c) && anyColorNeed)
        cands.foldl (fun acc (src, ch) =>
          match acc with
          | none => some (src, ch)
          | some (bestSrc, bestCh) =>
            if g.betterManaTap src ch.primaryType bestSrc bestCh.primaryType (avoidArtifacts := avoidArtifacts) then
              some (src, ch)
            else if g.betterManaTap bestSrc bestCh.primaryType src ch.primaryType (avoidArtifacts := avoidArtifacts) then
              acc
            else if meetsRequiredColor ch && !meetsRequiredColor bestCh then
              some (src, ch)
            else acc) none
    | none => none
  planned?.orElse fun _ =>
    let sources := g.manaSourcesForProposed p prop
    let safeSources := sources.filter (fun (src, _) => g.tapPreservesPostManaCosts p prop #[src.id])
    let pickFrom (candSources : Array (GameObject × Array ManaType))
        (poolSources : Array (GameObject × Array ManaType)) : Option (GameObject × TapManaChoice) :=
      candSources.foldl (fun acc (src, types) =>
        let others := poolSources.filter (fun (o, _) => o.id != src.id) |>.toList
        match g.preferredManaChoice p src types prop.cost others spend (some prop) with
        | none => acc
        | some ch =>
          match acc with
          | none => some (src, ch)
          | some (bestSrc, bestCh) =>
            if g.betterManaTap src ch.primaryType bestSrc bestCh.primaryType (avoidArtifacts := avoidArtifacts) then
              some (src, ch)
            else acc) none
    (if safeSources.isEmpty then none else pickFrom safeSources safeSources).orElse
      (fun _ => pickFrom sources sources)

/-- Next source to tap for `prop` (CR 601.2g–h). -/
def preferredManaTap (g : Game) (p : PlayerId) (prop : ProposedSpell) :
    Option (GameObject × ManaType) :=
  (g.preferredManaTapChoice p prop).map (fun (src, ch) => (src, ch.primaryType))

end Game
end Mtg.Engine
