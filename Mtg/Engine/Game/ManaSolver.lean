import Mtg.Engine.Game.Choices
import Mtg.Engine.Game.Pumps

/-!
# Unified Mana Solver, Payment Planner & Uniqueness Prober (CR 106 / 601.2g / 605)

Single authoritative mana solver consolidating:
- Compact 6-mana-type (`W, U, B, R, G, C`) min-cost max-flow feasibility and concrete
  payment planning (`PreparedManaSource`, `ManaPlan`, `canPayFromSources`, `planManaPayment`,
  `preferredManaTapChoice`, `hasCostPreservingPaymentSubset`);
- Binary-searched `maxAffordableX` (CR 107.3a);
- Convoke / Improvise affordability (`canPaySpellCostWithConvokeImprovise`, CR 702.51 / 702.126);
- Non-plain CR 605 mana-ability reachability (`hasUsableNonPlainManaAbility`);
- Precompiled `CardDef.manaSpentInterest`-backed `spellManaSpentInterest` and
  $O(|P|)$ forced-source probing `uniquePayingSourceSet` / `hasUniqueManaPayment`.
-/

namespace Mtg.Engine
namespace Game

/-! ### Compact 6-Mana-Type Vectors & Min-Cost Max-Flow Core -/

/-- Six-element spendable mana count vector indexed `[W, U, B, R, G, C]`. -/
abbrev ManaVec := Array Nat

@[inline] def manaTypeIdx : ManaType → Nat
  | .colored .white => 0
  | .colored .blue => 1
  | .colored .black => 2
  | .colored .red => 3
  | .colored .green => 4
  | .colorless => 5

@[inline] def idxManaType : Nat → ManaType
  | 0 => .colored .white
  | 1 => .colored .blue
  | 2 => .colored .black
  | 3 => .colored .red
  | 4 => .colored .green
  | _ => .colorless

@[inline] def manaVecZero : ManaVec := #[0, 0, 0, 0, 0, 0]

@[inline] def manaVecTotal (v : ManaVec) : Nat :=
  v[0]! + v[1]! + v[2]! + v[3]! + v[4]! + v[5]!

def manaVecAdd (a b : ManaVec) : ManaVec :=
  #[a[0]! + b[0]!, a[1]! + b[1]!, a[2]! + b[2]!,
    a[3]! + b[3]!, a[4]! + b[4]!, a[5]! + b[5]!]

def manaVecGe (a b : ManaVec) : Bool :=
  a[0]! ≥ b[0]! && a[1]! ≥ b[1]! && a[2]! ≥ b[2]! &&
  a[3]! ≥ b[3]! && a[4]! ≥ b[4]! && a[5]! ≥ b[5]!

def manaVecSingleIdx? (v : ManaVec) : Option Nat :=
  if manaVecTotal v != 1 then none
  else if v[0]! == 1 then some 0
  else if v[1]! == 1 then some 1
  else if v[2]! == 1 then some 2
  else if v[3]! == 1 then some 3
  else if v[4]! == 1 then some 4
  else some 5

/-- Spendable mana count vector produced by activating `ch` under `spend`. -/
def TapManaChoice.spendableVec (ch : TapManaChoice) (spend : ManaSpend) : ManaVec := Id.run do
  let mut v := manaVecZero
  if ch.restriction.all (·.allows spend) then
    for t in ch.baseAdded do
      let i := manaTypeIdx t
      v := v.set! i (v[i]! + 1)
  for u in ch.extraRed do
    if (u.spendPriorityTier spend).isSome then
      let i := manaTypeIdx u.mana
      v := v.set! i (v[i]! + 1)
  return v

/-- Spendable mana count vector already in `pool` under `spend`. -/
def _root_.Mtg.Engine.ManaPool.spendableVec (pool : ManaPool) (spend : ManaSpend) : ManaVec := Id.run do
  let mut v := manaVecZero
  for u in pool.units do
    if (u.spendPriorityTier spend).isSome then
      let i := manaTypeIdx u.mana
      v := v.set! i (v[i]! + 1)
  return v

/-- Precomputed plain `{T}` mana source for a solver call (`tapChoicesForSource`
evaluated once per source). -/
structure PreparedManaSource where
  obj : GameObject
  rawTypes : Array ManaType
  choices : Array TapManaChoice
  /-- Non-dominated spendable choices `(vec, total, choiceIdx)` with `total > 0`. -/
  spendableChoices : Array (ManaVec × Nat × Nat)
  isSingleUnit : Bool
  singleMask : Nat
  /-- Preferred `choices` index for each mana type `0..5` when `isSingleUnit`. -/
  singleChoiceIdx : Array (Option Nat)
  maxSpendable : Nat
deriving Inhabited

/-- Prepare one source's plain `{T}` choices under `(cost, spend, prop?)`,
filtering out choices that produce zero spendable mana and pruning strictly
dominated vectors. -/
def prepareManaSource (g : Game) (src : GameObject) (types : Array ManaType)
    (cost : ManaCost) (spend : ManaSpend := {}) (prop? : Option ProposedSpell := none)
    (needSingleTapResolution : Bool := false) : Option PreparedManaSource :=
  let choices :=
    g.tapChoicesForSource src types cost
      (dedupSingleTypes := fun ts => dedupZeroReqManaTypes g src ts cost prop? spend)
      (prop? := prop?)
      (spend := spend)
      (needSingleTapResolution := needSingleTapResolution)
  if choices.isEmpty then none
  else Id.run do
    let mut raw : Array (ManaVec × Nat × Nat) := #[]
    let mut maxSp : Nat := 0
    for idx in [0 : choices.size] do
      let ch := choices[idx]!
      let v := ch.spendableVec spend
      let tot := manaVecTotal v
      if tot > 0 then
        if tot > maxSp then maxSp := tot
        raw := raw.push (v, tot, idx)
    if raw.isEmpty then return none
    if maxSp == 1 then
      let mut mask : Nat := 0
      let mut choiceIdxs : Array (Option Nat) := Array.replicate 6 none
      for (v, _, idx) in raw do
        if let some tIdx := manaVecSingleIdx? v then
          mask := mask ||| (1 <<< tIdx)
          let ch := choices[idx]!
          let prefer : Bool :=
            match choiceIdxs[tIdx]! with
            | none => true
            | some prevIdx =>
              let prev := choices[prevIdx]!
              let curExact := ch.singleTapType? == some (idxManaType tIdx)
              let prevExact := prev.singleTapType? == some (idxManaType tIdx)
              (curExact && !prevExact) ||
                (curExact == prevExact && ch.singleTapType?.isSome && prev.singleTapType?.isNone)
          if prefer then
            choiceIdxs := choiceIdxs.set! tIdx (some idx)
      return some {
        obj := src
        rawTypes := types
        choices
        spendableChoices := raw
        isSingleUnit := true
        singleMask := mask
        singleChoiceIdx := choiceIdxs
        maxSpendable := 1
      }
    else
      -- Deduplicate identical vectors (preferring single-tap choices), then drop strictly dominated ones.
      let mut dedup : Array (ManaVec × Nat × Nat) := #[]
      for (v, tot, idx) in raw do
        match dedup.findIdx? (fun (dv, _, _) => dv == v) with
        | none => dedup := dedup.push (v, tot, idx)
        | some j =>
          let (_, _, prevIdx) := dedup[j]!
          if choices[idx]!.singleTapType?.isSome && choices[prevIdx]!.singleTapType?.isNone then
            dedup := dedup.set! j (v, tot, idx)
      let nonDom := dedup.filter fun (v, _, _) =>
        !dedup.any fun (v2, _, _) => v2 != v && manaVecGe v2 v
      let finalChoices := if nonDom.isEmpty then dedup else nonDom
      let finalMax := finalChoices.foldl (fun m (_, tot, _) => max m tot) 0
      return some {
        obj := src
        rawTypes := types
        choices
        spendableChoices := finalChoices
        isSingleUnit := false
        singleMask := 0
        singleChoiceIdx := Array.replicate 6 none
        maxSpendable := finalMax
      }

/-- Parsed representation of a `ManaCost` for compact 6-type min-cost max-flow. -/
structure ParsedManaCost where
  fixedNeed : ManaVec
  /-- Distinct unordered hybrid pairs `(min a b, max a b, multiplicity)`. -/
  hybrids : Array (Nat × Nat × Nat)
  /-- Distinct twobrid colors `(colorIdx, multiplicity)`. -/
  twobrids : Array (Nat × Nat)
  genericNeed : Nat
  minUnits : Nat
deriving Inhabited

def parseManaCost (cost : ManaCost) : ParsedManaCost := Id.run do
  let mut fixed := manaVecZero
  let mut hybs : Array (Nat × Nat × Nat) := #[]
  let mut tbs : Array (Nat × Nat) := #[]
  let mut gen : Nat := 0
  let mut minU : Nat := 0
  for s in cost.symbols do
    match s with
    | .colored c =>
      let i := manaTypeIdx (.colored c)
      fixed := fixed.set! i (fixed[i]! + 1)
      minU := minU + 1
    | .colorless =>
      fixed := fixed.set! 5 (fixed[5]! + 1)
      minU := minU + 1
    | .hybrid a b =>
      let ia := manaTypeIdx (.colored a)
      let ib := manaTypeIdx (.colored b)
      let lo := min ia ib
      let hi := max ia ib
      match hybs.findIdx? (fun (x, y, _) => x == lo && y == hi) with
      | some j =>
        let (_, _, cnt) := hybs[j]!
        hybs := hybs.set! j (lo, hi, cnt + 1)
      | none => hybs := hybs.push (lo, hi, 1)
      minU := minU + 1
    | .twobrid c =>
      let ic := manaTypeIdx (.colored c)
      match tbs.findIdx? (fun (x, _) => x == ic) with
      | some j =>
        let (_, cnt) := tbs[j]!
        tbs := tbs.set! j (ic, cnt + 1)
      | none => tbs := tbs.push (ic, 1)
      minU := minU + 1
    | .generic n =>
      gen := gen + n
      minU := minU + n
    | .x => pure ()
  return { fixedNeed := fixed, hybrids := hybs, twobrids := tbs, genericNeed := gen, minUnits := minU }

private structure FlowEdge where
  to : Nat
  rev : Nat
  cap : Nat
  cost : Int
deriving Inhabited

/-- Equivalence bucket of single-unit mana sources sharing `(mask, unitCost)`. -/
private structure SingleBucket where
  mask : Nat
  cap : Nat
  unitCost : Int
deriving Inhabited

private def flowInf : Int := 1000000000000

/-- Compact 6-mana-type min-cost max-flow solver for single-unit source buckets
plus an initial spendable mana vector, returning `(minCost, bucketTypeFlows)`
when the full demand is satisfiable. -/
private def solveSingleUnitFlow (basePoolVec : ManaVec) (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hybrids : Array (Nat × Nat × Nat)) (genericNeed : Nat) :
    Option (Int × Array (Array Nat)) := Id.run do
  let hybTotal := hybrids.foldl (fun acc (_, _, c) => acc + c) 0
  let totalNeed := manaVecTotal fixedNeed + hybTotal + genericNeed
  if totalNeed == 0 then
    return some (0, Array.replicate buckets.size (Array.replicate 6 0))
  let bucketSupply := buckets.foldl (fun acc b => acc + b.cap) 0
  if manaVecTotal basePoolVec + bucketSupply < totalNeed then
    return none
  if hybrids.isEmpty && manaVecGe basePoolVec fixedNeed && manaVecTotal basePoolVec ≥ totalNeed then
    return some (0, Array.replicate buckets.size (Array.replicate 6 0))
  let numBuckets := buckets.size
  let numHybs := hybrids.size
  let srcNode : Nat := 0
  let sinkNode : Nat := 1
  let manaBase : Nat := 2
  let bucketBase : Nat := 8
  let hybBase : Nat := bucketBase + numBuckets
  let genNode : Nat := hybBase + numHybs
  let numNodes : Nat := if genericNeed > 0 then genNode + 1 else genNode
  let mut edges : Array FlowEdge := #[]
  let mut adj : Array (Array Nat) := Array.replicate numNodes #[]
  let addEdge (u v cap : Nat) (cost : Int)
      (es : Array FlowEdge) (ad : Array (Array Nat)) :
      Nat × Array FlowEdge × Array (Array Nat) :=
    let fwdIdx := es.size
    let revIdx := fwdIdx + 1
    let es := es.push { to := v, rev := revIdx, cap, cost }
                |>.push { to := u, rev := fwdIdx, cap := 0, cost := -cost }
    let ad := ad.set! u (ad[u]!.push fwdIdx)
    let ad := ad.set! v (ad[v]!.push revIdx)
    (fwdIdx, es, ad)
  -- Pool -> Mana nodes (cost 0)
  for t in [0:6] do
    let cnt := basePoolVec[t]!
    if cnt > 0 then
      let (_, es', ad') := addEdge srcNode (manaBase + t) cnt 0 edges adj
      edges := es'; adj := ad'
  -- Source -> Buckets -> Mana nodes
  let mut bucketTypeEdges : Array (Array (Option Nat)) :=
    Array.replicate numBuckets (Array.replicate 6 none)
  for k in [0:numBuckets] do
    let b := buckets[k]!
    if b.cap > 0 then
      let bNode := bucketBase + k
      let (_, es', ad') := addEdge srcNode bNode b.cap b.unitCost edges adj
      edges := es'; adj := ad'
      let mut row := bucketTypeEdges[k]!
      for t in [0:6] do
        if ((b.mask >>> t) &&& 1) == 1 then
          let typeCost : Int := if t == 5 then 0 else 1
          let (eIdx, es'', ad'') := addEdge bNode (manaBase + t) b.cap typeCost edges adj
          edges := es''; adj := ad''
          row := row.set! t (some eIdx)
      bucketTypeEdges := bucketTypeEdges.set! k row
  -- Mana -> Sink for fixed colored/colorless demands
  for t in [0:6] do
    let need := fixedNeed[t]!
    if need > 0 then
      let (_, es', ad') := addEdge (manaBase + t) sinkNode need 0 edges adj
      edges := es'; adj := ad'
  -- Mana -> Hybrid -> Sink
  for j in [0:numHybs] do
    let (a, b, cnt) := hybrids[j]!
    let hNode := hybBase + j
    let (_, es1, ad1) := addEdge (manaBase + a) hNode cnt 0 edges adj
    let (_, es2, ad2) := addEdge (manaBase + b) hNode cnt 0 es1 ad1
    let (_, es3, ad3) := addEdge hNode sinkNode cnt 0 es2 ad2
    edges := es3; adj := ad3
  -- Mana -> Generic -> Sink
  if genericNeed > 0 then
    for t in [0:6] do
      let (_, es', ad') := addEdge (manaBase + t) genNode genericNeed 0 edges adj
      edges := es'; adj := ad'
    let (_, es', ad') := addEdge genNode sinkNode genericNeed 0 edges adj
    edges := es'; adj := ad'
  -- Successive shortest augmenting path (Bellman-Ford with early exit on small layered graph).
  let mut flow : Nat := 0
  let mut totalCost : Int := 0
  while flow < totalNeed do
    let mut dist : Array Int := Array.replicate numNodes flowInf
    let mut parentNode : Array Nat := Array.replicate numNodes numNodes
    let mut parentEdge : Array Nat := Array.replicate numNodes 0
    dist := dist.set! srcNode 0
    for _ in [0 : numNodes] do
      let mut changed := false
      for u in [0 : numNodes] do
        let du := dist[u]!
        if du < flowInf then
          for eIdx in adj[u]! do
            let e := edges[eIdx]!
            if e.cap > 0 then
              let nd := du + e.cost
              if nd < dist[e.to]! then
                dist := dist.set! e.to nd
                parentNode := parentNode.set! e.to u
                parentEdge := parentEdge.set! e.to eIdx
                changed := true
      if !changed then break
    if dist[sinkNode]! >= flowInf then
      return none
    let mut push := totalNeed - flow
    let mut cur := sinkNode
    while cur != srcNode do
      let eIdx := parentEdge[cur]!
      push := min push edges[eIdx]!.cap
      cur := parentNode[cur]!
    cur := sinkNode
    while cur != srcNode do
      let eIdx := parentEdge[cur]!
      let e := edges[eIdx]!
      edges := edges.set! eIdx { e with cap := e.cap - push }
      let revE := edges[e.rev]!
      edges := edges.set! e.rev { revE with cap := revE.cap + push }
      cur := parentNode[cur]!
    flow := flow + push
    totalCost := totalCost + (Int.ofNat push) * dist[sinkNode]!
  let mut assigns : Array (Array Nat) := Array.replicate numBuckets (Array.replicate 6 0)
  for k in [0:numBuckets] do
    let cap := buckets[k]!.cap
    let mut row := Array.replicate 6 0
    for t in [0:6] do
      if let some eIdx := bucketTypeEdges[k]![t]! then
        row := row.set! t (cap - edges[eIdx]!.cap)
    assigns := assigns.set! k row
  return some (totalCost, assigns)

/-- Solve `ParsedManaCost` (including any `{2/c}` twobrid choices) over
`basePoolVec` and `buckets`. When `findMinCost = false`, returns immediately on
the first feasible twobrid split. -/
private partial def solveFlowForParsedCost (basePoolVec : ManaVec)
    (buckets : Array SingleBucket) (pc : ParsedManaCost)
    (findMinCost : Bool := false) : Option (Int × Array (Array Nat)) :=
  if pc.twobrids.isEmpty then
    solveSingleUnitFlow basePoolVec buckets pc.fixedNeed pc.hybrids pc.genericNeed
  else
    let maxSupply := manaVecTotal basePoolVec + buckets.foldl (fun acc b => acc + b.cap) 0
    let hybTotal := pc.hybrids.foldl (fun acc (_, _, c) => acc + c) 0
    let rec go (idx : Nat) (curFixed : ManaVec) (curGen : Nat)
        (best? : Option (Int × Array (Array Nat))) :
        Option (Int × Array (Array Nat)) :=
      if !findMinCost && best?.isSome then best?
      else if idx ≥ pc.twobrids.size then
        match solveSingleUnitFlow basePoolVec buckets curFixed pc.hybrids curGen with
        | none => best?
        | some sol@(c, _) =>
          match best? with
          | none => some sol
          | some (bc, _) => if c < bc then some sol else best?
      else
        let (cIdx, cnt) := pc.twobrids[idx]!
        let remMinTb := (pc.twobrids.extract (idx + 1) pc.twobrids.size).foldl (fun acc (_, m) => acc + m) 0
        Id.run do
          let mut acc := best?
          -- Try paying more twobrids with color first (fewer total mana units).
          for offset in [0 : cnt + 1] do
            if !findMinCost && acc.isSome then break
            let paidColored := cnt - offset
            let paidGeneric := offset * 2
            let nextFixed := curFixed.set! cIdx (curFixed[cIdx]! + paidColored)
            let nextGen := curGen + paidGeneric
            if manaVecTotal nextFixed + hybTotal + nextGen + remMinTb ≤ maxSupply then
              acc := go (idx + 1) nextFixed nextGen acc
          return acc
    go 0 pc.fixedNeed pc.genericNeed none

/-- Enumerate multiset distributions of `total` identical branching multi-unit
sources across `vecs` (`vecs.size ≥ 1`), invoking `onLeaf addVec acc` until
`isDone acc` holds. -/
private partial def foldMultisetVecs {α : Type} (vecs : Array ManaVec) (total : Nat)
    (init : α) (isDone : α → Bool) (onLeaf : ManaVec → Array Nat → α → α) : α :=
  let rec go (vIdx rem : Nat) (curVec : ManaVec) (counts : Array Nat) (acc : α) : α :=
    if isDone acc then acc
    else if vIdx + 1 ≥ vecs.size then
      let v := vecs[vIdx]!
      let finalVec : ManaVec :=
        #[curVec[0]! + v[0]! * rem, curVec[1]! + v[1]! * rem, curVec[2]! + v[2]! * rem,
          curVec[3]! + v[3]! * rem, curVec[4]! + v[4]! * rem, curVec[5]! + v[5]! * rem]
      onLeaf finalVec (counts.push rem) acc
    else
      let v := vecs[vIdx]!
      Id.run do
        let mut a := acc
        for take in [0 : rem + 1] do
          if isDone a then break
          let nextVec : ManaVec :=
            #[curVec[0]! + v[0]! * take, curVec[1]! + v[1]! * take, curVec[2]! + v[2]! * take,
              curVec[3]! + v[3]! * take, curVec[4]! + v[4]! * take, curVec[5]! + v[5]! * take]
          a := go (vIdx + 1) (rem - take) nextVec (counts.push take) a
        return a
  go 0 total manaVecZero #[] init

/-- Exact feasibility check for `(poolVec, sources)` paying `pc` via compact
6-type flow + equivalence-grouped multi-unit search. -/
def canPayPrepared (poolVec : ManaVec) (sources : Array PreparedManaSource)
    (pc : ParsedManaCost) : Bool := Id.run do
  let mut baseVec := poolVec
  let mut singleMasks : Array (Nat × Nat) := #[]
  let mut branchGroups : Array (Array ManaVec × Nat × Nat) := #[]
  for s in sources do
    if s.isSingleUnit then
      match singleMasks.findIdx? (·.1 == s.singleMask) with
      | some j =>
        let (m, c) := singleMasks[j]!
        singleMasks := singleMasks.set! j (m, c + 1)
      | none => singleMasks := singleMasks.push (s.singleMask, 1)
    else if s.spendableChoices.size == 1 then
      baseVec := manaVecAdd baseVec s.spendableChoices[0]!.1
    else
      let vecs := s.spendableChoices.map (·.1)
      match branchGroups.findIdx? (fun (vs, _, _) => vs == vecs) with
      | some j =>
        let (vs, cnt, mx) := branchGroups[j]!
        branchGroups := branchGroups.set! j (vs, cnt + 1, mx)
      | none => branchGroups := branchGroups.push (vecs, 1, s.maxSpendable)
  let buckets : Array SingleBucket :=
    singleMasks.map fun (m, c) => { mask := m, cap := c, unitCost := 100 }
  let singleSupply := singleMasks.foldl (fun acc (_, c) => acc + c) 0
  if branchGroups.isEmpty then
    (solveFlowForParsedCost baseVec buckets pc (findMinCost := false)).isSome
  else
    let sufBranchMax : Array Nat := Id.run do
      let mut out := Array.replicate (branchGroups.size + 1) 0
      let mut i := branchGroups.size
      while i > 0 do
        i := i - 1
        let (_, cnt, mx) := branchGroups[i]!
        out := out.set! i (cnt * mx + out[i + 1]!)
      return out
    let rec goGroups (gIdx : Nat) (curBase : ManaVec) : Bool :=
      if manaVecTotal curBase + singleSupply + sufBranchMax[gIdx]! < pc.minUnits then
        false
      else if gIdx ≥ branchGroups.size then
        (solveFlowForParsedCost curBase buckets pc (findMinCost := false)).isSome
      else
        let (vecs, cnt, _) := branchGroups[gIdx]!
        foldMultisetVecs vecs cnt false id fun addVec _ _ =>
          goGroups (gIdx + 1) (manaVecAdd curBase addVec)
    goGroups 0 baseVec

/-- Whether some assignment of tap choices (including mixed-color
`ManaOutput.combination` tuples) from `sources` pays `cost`. -/
def canPayFromSources (g : Game) (pool : ManaPool) (cost : ManaCost)
    (sources : List (GameObject × Array ManaType))
    (spend : ManaSpend := {}) (prop? : Option ProposedSpell := none) : Bool :=
  if pool.canPay cost spend then true
  else
    let pc := parseManaCost cost
    let poolVec := pool.spendableVec spend
    let prepared := sources.toArray.filterMap fun (src, types) =>
      g.prepareManaSource src types cost spend prop? (needSingleTapResolution := false)
    canPayPrepared poolVec prepared pc

/-- Whether `p` can pay `cost` for spell `spellObj` from their current mana pool
plus plain tap mana sources (including multi-color `ManaOutput.combination`
choices), excluding `excludeIds` (CR 106.1,6 / 601.2g). -/
def canPaySpellCostFromSources (g : Game) (p : PlayerId) (spellObj : GameObject)
    (cost : ManaCost) (fromHand : Bool := spellObj.zone == .hand p)
    (excludeIds : Array ObjectId := #[])
    (prop? : Option ProposedSpell := none)
    (castFromZone : Option ZoneKind := none) : Bool :=
  let originZone : ZoneKind :=
    castFromZone.getD (match prop? with | some pr => pr.original.zone.kind | none => spellObj.zone.kind)
  let spend : ManaSpend :=
    { spell := true, fromHand := fromHand
      castFromZone := some originZone
      supertypes := g.supertypes spellObj
      types := g.types spellObj
      subtypes := g.subtypes spellObj
      isCommander := spellObj.isCommander }
  let sources :=
    ((g.manaSources p).filter (fun (src, _) => !excludeIds.contains src.id)).toList
  g.canPayFromSources (g.player p).manaPool cost sources spend (prop? := prop?)

/-- Multi-choice `canPayFromSources` counterpart of `canPayAnnouncedAdditional`:
whether `p` can satisfy `o`'s mandatory behold/sacrifice/discard-or-pay-generic
additional cost (CR 118.8 / 601.2b,g). -/
def canPayAnnouncedAdditionalFromSources (g : Game) (p : PlayerId) (o : GameObject)
    (origPerm : Option PlayPermission := none)
    (explicitAltCost : Bool := false) (flashback : Option Bool := none)
    (useImplicitPermissions : Bool := true)
    (fromHand : Bool := o.zone == .hand p)
    (excludeIds : Array ObjectId := #[])
    (faceOverride? : Option CardDef := none)
    (castFromZone : Option ZoneKind := none) : Bool :=
  g.canPayAnnouncedAdditionalWith p o
    (fun payObj _ cost =>
      g.canPaySpellCostFromSources p payObj cost
        (fromHand := fromHand) (excludeIds := excludeIds) (castFromZone := castFromZone))
    (origPerm := origPerm) (explicitAltCost := explicitAltCost)
    (flashback := flashback) (useImplicitPermissions := useImplicitPermissions)
    (faceOverride? := faceOverride?)

/-- Whether `p` can pay `cost` for activated ability `ab` on `o` from their
current mana pool plus plain tap mana sources, excluding `excludeIds`
(CR 106.1,6 / 602.2b). -/
def canPayAbilityCostFromSources (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (cost : ManaCost)
    (isTurnFaceUp : Bool := false)
    (excludeIds : Array ObjectId := #[])
    (prop? : Option ProposedSpell := none) : Bool :=
  let spend : ManaSpend :=
    if isTurnFaceUp then {}
    else ManaSpend.forAbility (g.types o) (g.supertypes o) (g.subtypes o) (equip := ab.isEquip)
  let sources :=
    ((g.manaSources p).filter (fun (src, _) => !excludeIds.contains src.id)).toList
  g.canPayFromSources (g.player p).manaPool cost sources spend (prop? := prop?)

/-- Whether `p` can legally propose and afford casting `o` face down via Morph `{3}`
(CR 702.37a,c / 708.2), accounting for `CastSpell`'s `prepareSource` precedence. -/
def canCastAndPayMorphFaceDown (g : Game) (p : PlayerId) (o : GameObject)
    (excludeIds : Array ObjectId := #[]) : Bool :=
  let bc := g.baseCard o
  let preparedBlocksMorph :=
    o.zone == .exile &&
      ((g.playPermissionFor? p o (face? := some bc)).bind (·.prepareSource)).isSome &&
      g.canCastFrontFace p o
  !preparedBlocksMorph && g.canCastMorphFaceDown p o &&
    let morphObj :=
      { o with
        id := noSourceSentinelId
        controller := some p
        printed := morphSpellFace
        adventurerCard := none
        status := { o.status with faceDown := true } }
    let payMorph (perm? : Option PlayPermission) : Bool :=
      let cost :=
        g.playManaCost morphObj morphSpellFace
          (origPerm := perm?) (flashback := some false)
          (explicitAltCost := true) (useImplicitPermissions := false)
      g.canPaySpellCostFromSources p morphObj cost
        (fromHand := o.zone == .hand p) (excludeIds := excludeIds)
    if o.zone == .exile then
      let perms := g.playPermissionsFor p o
      let cleanPerms :=
        perms.filter fun pm =>
          pm.isCleanAlt &&
            (pm.ignoreTiming || g.timingAllowsCast p morphSpellFace (card? := some o))
      let nullPerm : Option PlayPermission :=
        if g.mayCastExiledBySource p o then some { player := p, anyMana := true } else none
      cleanPerms.any (fun pm => payMorph (some pm)) ||
        ((perms.isEmpty || g.mayCastExiledBySource p o) &&
          g.timingAllowsCast p morphSpellFace (card? := some o) && payMorph nullPerm)
    else
      payMorph none

/-- Whether `p` can legally propose and afford casting `o` via its Impending
alternative cost (CR 118.9a / 601.1a / 702.176a), accounting for `prepareSource`
and Flashback precedence in `CastSpell`. -/
def canCastAndPayImpending (g : Game) (p : PlayerId) (o : GameObject)
    (excludeIds : Array ObjectId := #[]) : Bool :=
  let bc := g.baseCard o
  let kwFace := { bc with keywords := g.currentKeywords o }
  match kwFace.impending with
  | some (_, alt) =>
    let fromGraveyard := o.zone == .graveyard o.owner
    let hadFlashbackPerm := fromGraveyard && g.flashbackUntilEot o
    let hasPlayableFb :=
      kwFace.flashback.any (fun mc => !mc.symbols.isEmpty) ||
        (hadFlashbackPerm && !bc.manaCost.symbols.isEmpty)
    let isFlashbackCast :=
      fromGraveyard &&
        (hasPlayableFb || ((kwFace.flashback.isSome || hadFlashbackPerm) &&
          !g.controlsStaticPlayFromZone p o .graveyard))
    let preparedBlocksImpending :=
      o.zone == .exile &&
        ((g.playPermissionFor? p o (face? := some bc)).bind (·.prepareSource)).isSome
    !isFlashbackCast && !preparedBlocksImpending && g.canCastFrontFace p o &&
      let casterObj := { o with controller := some p }
      let impFace := { bc with manaCost := alt }
      let payImpending (perm? : Option PlayPermission) : Bool :=
        let cost :=
          g.playManaCost casterObj impFace
            (origPerm := perm?) (flashback := some false)
            (explicitAltCost := true) (useImplicitPermissions := false)
        g.canPaySpellCostFromSources p o cost
          (fromHand := o.zone == .hand p) (excludeIds := excludeIds) &&
          g.canPayAnnouncedAdditionalFromSources p o
            (origPerm := perm?) (explicitAltCost := true)
            (flashback := some false) (useImplicitPermissions := false)
            (fromHand := o.zone == .hand p) (excludeIds := excludeIds)
            (faceOverride? := some impFace)
      let perms := g.playPermissionsFor p o
      let hasNullSummoner := o.zone == .exile && g.mayCastExiledBySource p o
      if perms.isEmpty && !hasNullSummoner then
        g.timingAllowsCast p impFace (card? := some o) && payImpending none
      else
        let cleanPerms :=
          perms.filter fun pm =>
            pm.isCleanAlt &&
              (pm.ignoreTiming || g.timingAllowsCast p impFace (card? := some o))
        let nullPerm : Option PlayPermission :=
          if hasNullSummoner then some { player := p, anyMana := true } else none
        cleanPerms.any (fun pm => payImpending (some pm)) ||
          (hasNullSummoner && g.timingAllowsCast p impFace (card? := some o) && payImpending nullPerm)
  | none => false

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
def planPrepared (g : Game) (pool : ManaPool) (sources : Array PreparedManaSource)
    (cost : ManaCost) (spend : ManaSpend := {}) (avoidArtifacts : Bool := false) :
    Option ManaPlan := Id.run do
  if pool.canPay cost spend then
    return some { steps := #[] }
  let pc := parseManaCost cost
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
private abbrev PostManaSourceKey :=
  Bool × Bool × Bool × Bool × Bool × Int × Array Bool ×
    Array (Array ManaType × Array ManaUnit × Option ManaSpendRestriction × Array SpellRiderSpec)

private def postManaSourceKey (g : Game) (p : PlayerId) (prop : ProposedSpell)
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

private def proposalPostManaCritInfo (prop : ProposedSpell) :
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

private def isCriticalPostManaSource (g : Game) (p : PlayerId) (prop : ProposedSpell)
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
private partial def findCostPreservingPrepared? (g : Game) (pool : ManaPool) (cost : ManaCost)
    (prepared : Array PreparedManaSource) (spend : ManaSpend)
    (prop? : Option (PlayerId × ProposedSpell))
    (preTappedIds : Array ObjectId := #[])
    (avoidArtifacts : Bool := false)
    (needPlan : Bool := false) : Option ManaPlan :=
  let pc := parseManaCost cost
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
        let pc := parseManaCost prop.cost
        let poolVec := pool.spendableVec spend
        let meetsRequiredColor (ch : TapManaChoice) : Bool :=
          match ch.primaryType with
          | .colorless => false
          | .colored c =>
            let i := manaTypeIdx (.colored c)
            pc.fixedNeed[i]! > poolVec[i]! ||
              pc.hybrids.any (fun (a, b, _) => a == i || b == i) ||
              pc.twobrids.any (fun (ci, _) => ci == i)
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

/-! ### Binary-Searched `maxAffordableX` (CR 107.3a) -/

/-- Largest `{X}` `p` can currently pay for `cost` (CR 107.3a / 106.6), using
exponential bracketing + binary search over precomputed `PreparedManaSource`s. -/
def maxAffordableX (g : Game) (p : PlayerId) (cost : ManaCost)
    (spend : ManaSpend := {}) (exclude : Option ObjectId := none)
    (excludeIds : Array ObjectId := #[])
    (costForX? : Option (Nat → ManaCost) := none)
    (prop? : Option ProposedSpell := none) : Nat :=
  let ids :=
    match exclude with
    | some id => if excludeIds.contains id then excludeIds else excludeIds.push id
    | none => excludeIds
  let rawSources := (g.manaSources p).filter (fun (src, _) => !ids.contains src.id)
  let pool := (g.player p).manaPool
  let poolVec := pool.spendableVec spend
  let costAt (x : Nat) : ManaCost :=
    match costForX? with
    | some f => f x
    | none => cost.substituteX x
  let c0 := costAt 0
  let prepared := rawSources.filterMap fun (src, types) =>
    g.prepareManaSource src types c0 spend prop? (needSingleTapResolution := false)
  let maxPossibleMana :=
    prepared.foldl (fun acc s => acc + s.maxSpendable) (manaVecTotal poolVec)
  let probeCap := maxPossibleMana + 4096
  let canPayAt (x : Nat) : Bool :=
    let cx := costAt x
    let pc := parseManaCost cx
    pc.minUnits ≤ maxPossibleMana &&
      (pool.canPay cx spend || canPayPrepared poolVec prepared pc)
  if (costForX?.isNone && !cost.containsX) ||
      minManaUnitsForCost (costAt probeCap) ≤ minManaUnitsForCost c0 then
    0
  else if !canPayAt 0 then
    0
  else Id.run do
    -- Exponentially bracket an unpayable upper bound `hi`, then binary search `[lo, hi)`.
    let mut lo : Nat := 0
    let mut hi : Nat := 1
    while hi < probeCap && canPayAt hi do
      lo := hi
      hi := min probeCap (hi * 2)
    if hi == probeCap && canPayAt probeCap then
      return probeCap
    while lo + 1 < hi do
      let mid := lo + (hi - lo) / 2
      if canPayAt mid then
        lo := mid
      else
        hi := mid
    return lo

/-! ### Convoke / Improvise Affordability (CR 702.51 / 702.126) -/

/-- Remove one symbol from `cost` using a single convoke (`colors? = some cols`)
or improvise (`colors? = none`) tap, returning all distinct single-symbol
reductions a player can achieve (CR 702.51a / 702.126a). -/
private def convokeImproviseStepCosts (cost : ManaCost) (colors? : Option ColorSet) :
    Array ManaCost := Id.run do
  let syms := cost.symbols
  let without (i : Nat) : Array ManaSymbol :=
    syms.extract 0 i ++ syms.extract (i + 1) syms.size
  let mut out : Array ManaCost := #[]
  if let some colors := colors? then
    let mut seenSyms : Array ManaSymbol := #[]
    for i in [0:syms.size] do
      let s := syms[i]!
      let matchesCol :=
        match s with
        | .colored c => colors.contains c
        | .hybrid a b => colors.contains a || colors.contains b
        | .twobrid c => colors.contains c
        | _ => false
      if matchesCol && !seenSyms.contains s then
        seenSyms := seenSyms.push s
        out := out.push { symbols := without i }
  if let some i := syms.findIdx? (fun | .generic n => n > 0 | _ => false) then
    if let .generic n := syms[i]! then
      let reduced : ManaCost :=
        if n == 1 then { symbols := without i }
        else { symbols := syms.set! i (.generic (n - 1)) }
      out := out.push reduced
  return out

/-- Whether `p` can pay `cost` for spell `spellObj` (`face`) using pool + plain
mana sources plus Convoke (untapped creatures, CR 702.51a) and/or Improvise
(untapped artifacts, CR 702.126a). -/
partial def canPaySpellCostWithConvokeImprovise (g : Game) (p : PlayerId)
    (spellObj : GameObject) (face : CardDef) (cost : ManaCost)
    (fromHand : Bool := spellObj.zone == .hand p)
    (excludeIds : Array ObjectId := #[])
    (castFromZone : Option ZoneKind := none) : Bool :=
  if g.canPaySpellCostFromSources p spellObj cost
      (fromHand := fromHand) (excludeIds := excludeIds) (castFromZone := castFromZone) then
    true
  else
    let stackDummy : GameObject :=
      { spellObj with
        id := noSourceSentinelId
        zone := .stack
        controller := some p
        printed := face
        status :=
          if face.name == "" then { spellObj.status with faceDown := true }
          else { spellObj.status with faceDown := false } }
    let hasConvoke :=
      KeywordAbility.hasConvoke face.keywords ||
        KeywordAbility.hasConvoke (g.currentKeywords stackDummy)
    let hasImprovise := g.spellHasImprovise face p (spellObj? := some stackDummy)
    if !hasConvoke && !hasImprovise then false
    else
      let manaSrcIds : Array ObjectId := (g.manaSources p).map (·.1.id)
      let rawHelpers : Array (ObjectId × Option ColorSet × Bool) :=
        (g.permanentsOf p).filterMap fun o =>
          if !o.status.tapped && !excludeIds.contains o.id then
            let isConv := hasConvoke && g.isCreature o
            let isImp := hasImprovise && g.isArtifact o
            if isConv then some (o.id, some (g.colors o), manaSrcIds.contains o.id)
            else if isImp then some (o.id, none, manaSrcIds.contains o.id)
            else none
          else none
      if rawHelpers.isEmpty then false
      else
        let helperRank (h : ObjectId × Option ColorSet × Bool) : Nat :=
          match h.2.1 with
          | none => 100
          | some cs =>
            let n := Color.all.foldl (fun acc c => if cs.contains c then acc + 1 else acc) 0
            if n == 0 then 90 else n
        let helpers := rawHelpers.qsort (fun a b => helperRank a < helperRank b)
        let rec dfs (idx : Nat) (curCost : ManaCost) (curExcl : Array ObjectId)
            (budget : Nat) : Bool × Nat :=
          if g.canPaySpellCostFromSources p spellObj curCost
              (fromHand := fromHand) (excludeIds := curExcl) (castFromZone := castFromZone) then
            (true, budget)
          else if idx ≥ helpers.size || budget == 0 then
            (false, budget)
          else
            let (oid, cols?, isManaSrc) := helpers[idx]!
            let nextExcl := if isManaSrc then curExcl.push oid else curExcl
            let stepCosts := convokeImproviseStepCosts curCost cols?
            let (hitTap, remBudget) :=
              stepCosts.foldl (fun (found, b) c' =>
                if found || b == 0 then (found, b)
                else dfs (idx + 1) c' nextExcl (b - 1)) (false, budget)
            if hitTap || remBudget == 0 then (hitTap, remBudget)
            else if isManaSrc || stepCosts.isEmpty then
              dfs (idx + 1) curCost curExcl remBudget
            else (false, remBudget)
        let (hit, rem) := dfs 0 cost excludeIds 256
        hit || rem == 0

/-! ### Non-Plain CR 605 Mana Abilities Reachability -/

private def manaAbilityAllowsZeroOutput (d : ManaAbilityDef) : Bool :=
  d.extraEffect?.isSome ||
    (if d.modeChoices.isEmpty then d.output.allows #[]
     else d.modeChoices.any (fun m => m.output?.isNone || m.output?.any (·.allows #[])))

private def zeroOutputManaAbilityChangesState (o : GameObject) (d : ManaAbilityDef)
    (effCost : ManaCost) : Bool :=
  d.tap || d.removesSource || d.payLife > 0 || d.damageYou > 0 ||
    d.modeChoices.any (fun m => (m.output?.isNone || m.output?.any (·.allows #[])) && m.damageYou > 0) ||
    d.removeStoryCounter || d.removeIndestructibleCounter || d.putStunCounterOnSource ||
    !d.picks.isEmpty || d.crewPower?.isSome || d.exileManaSymbols?.isSome ||
    d.extraEffect?.isSome || d.modeChoices.any (·.output?.isNone) ||
    effCost.includesManaPayment || effCost.containsX || d.hasUnmodeledCostItem ||
    d.turnLimit?.isSome || d.lifetimeLimit?.isSome ||
    d.isBoast || d.isExhaust || d.isPowerUp ||
    (d.removeAnyNumberPlusOne && o.status.plusOnePlusOne > 0)

/-- Whether `p` currently controls a usable non-plain CR 605 mana ability
(`!isPlainTapManaAbilityDef`, such as Treasures, life/mana filter lands, or
counter-removal mana abilities). When `prop? = some prop`, also requires that
the source is not reserved for `prop`'s non-mana costs and that the ability can
produce mana covering `prop.cost` (or another usable mana ability's mana cost),
or spend pool mana when `includePoolSpending` is true. -/
def hasUsableNonPlainManaAbility (g : Game) (p : PlayerId)
    (prop? : Option ProposedSpell := none)
    (includePoolSpending : Bool := false) : Bool :=
  let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
  let perms := g.permanentsOf p
  let handManaObjs :=
    (g.player p).hand.filterMap fun id =>
      (g.findObject? id).bind fun o =>
        if !(g.activatedAbilitiesOf o).isEmpty then some o else none
  let gyManaObjs :=
    (g.player p).graveyard.filterMap fun id =>
      (g.findObject? id).bind fun o =>
        if !(g.activatedAbilitiesOf o).isEmpty then some o else none
  let manaObjs := perms ++ handManaObjs ++ gyManaObjs
  let plainManaSrcs := g.manaSources p
  let propTapReservedIds : Array ObjectId :=
    match prop? with
    | none => #[]
    | some prop => g.proposedTapReservedIds prop sinceIdx
  let propBfSacReservedIds : Array ObjectId :=
    match prop? with
    | none => #[]
    | some prop => g.proposedBattlefieldRemovalReservedIds prop sinceIdx
  let propNonBfReservedIds : Array ObjectId :=
    match prop? with
    | none => #[]
    | some prop => proposedNonBfRemovalReservedIds prop
  let propRemoveReservedIds : Array ObjectId := propBfSacReservedIds ++ propNonBfReservedIds
  let propPostManaPayableAfter (tappedIds removedIds : Array ObjectId) : Bool :=
    match prop? with
    | none => true
    | some prop =>
      let beholdOk :=
        match prop.needsBehold with
        | none => true
        | some quality =>
          perms.any (fun perm =>
            !removedIds.contains perm.id && g.hasSubtype perm quality) ||
            (g.player p).hand.any (fun id =>
              !removedIds.contains id &&
                (g.findObject? id).any (fun card => isDiscardableCard card && g.hasSubtype card quality))
      if !beholdOk then false
      else if prop.kind != .activatedAbility then
        let gSneak := g.probeAfterUnpaidSneak prop
        let sneakPerms := gSneak.permanentsOf p
        let excludeId := prop.sourceId.getD prop.spellId
        let src := gSneak.findObject? excludeId
        let isSpellSrc (s : GameObject) : Bool :=
          s.zone == .stack && (prop.spellId != excludeId || prop.kind == .spell)
        let pred? := src.bind fun s =>
          if isSpellSrc s then gSneak.spellSacrificeCostPredFor? s (gSneak.baseCard s) else none
        let sacOk :=
          !prop.needsSacrificeOther ||
            match pred? with
            | some pred =>
              let env : EvalEnv := { controller := p, sourceId := some excludeId }
              sneakPerms.any fun perm =>
                perm.id != excludeId && !removedIds.contains perm.id &&
                  !propBfSacReservedIds.contains perm.id &&
                  EvalExpr.evalObjectPred gSneak env (.live perm) pred
            | none =>
              sneakPerms.any fun perm =>
                perm.id != excludeId && !removedIds.contains perm.id &&
                  !propBfSacReservedIds.contains perm.id &&
                  (gSneak.isCreature perm || gSneak.isArtifact perm)
        let discardOk :=
          !prop.needsDiscardCard ||
            (gSneak.discardableHandIds p).any (fun id =>
              id != prop.spellId && !removedIds.contains id)
        sacOk && discardOk
      else
        match prop.sourceId, prop.activation with
        | some sid, some ab =>
          let sacSrc :=
            prop.sacrificeSource || ab.cost.sacrificeSource || ab.cost.exileSourceFromBattlefield
          let discSrc :=
            prop.discardSource || ab.cost.discardSource || ab.cost.exileSourceFromHand
          let gySrc := ab.isFromGraveyard
          let srcZoneOk :=
            (!discSrc || !removedIds.contains sid) &&
              (!gySrc || !removedIds.contains sid)
          let allPicks :=
            costPicksWithSacrificeOther (costPicksOf ab)
              (prop.needsSacrificeOther || ab.cost.sacrificeAnotherCreatureOrArtifact)
          let zemoOk :=
            prop.choiceCostPaid ||
              match ab.cost.exileManaSymbols? with
              | none => true
              | some (col?, minSyms, pred) =>
                g.canPayExileManaSymbols p sid col? minSyms pred
                  (excludedIds := removedIds ++ (if ab.cost.exileSourceFromGraveyard then #[sid] else #[]))
          let crewOrPicksOk :=
            if !prop.choiceCostPaid then
              match ab.cost.crewPower? with
              | some n =>
                (g.firstPayableCrewSelection? p sid n allPicks
                  (tapSource := prop.tapSource)
                  (sacrificeOrExileSource := sacSrc)
                  (discardOrExileHandSource := discSrc)
                  (preTappedIds := propTapReservedIds ++ tappedIds)
                  (used := removedIds)
                  (sacReservedIds := propBfSacReservedIds)
                  (excludeSelf := crewExcludesSelf ab.cost)).isSome
              | none =>
                allPicks.isEmpty ||
                  g.costPicksPayable p (some sid) allPicks
                    (tapSource := prop.tapSource)
                    (sacrificeOrExileSource := sacSrc)
                    (discardOrExileHandSource := discSrc)
                    (used := removedIds)
                    (preTappedIds := propTapReservedIds ++ tappedIds)
                    (sacReservedIds := propBfSacReservedIds)
            else
              allPicks.isEmpty ||
                g.costPicksPayable p (some sid) allPicks
                  (tapSource := prop.tapSource)
                  (sacrificeOrExileSource := sacSrc)
                  (discardOrExileHandSource := discSrc)
                  (used := removedIds)
                  (preTappedIds := propTapReservedIds ++ tappedIds)
                  (sacReservedIds := propBfSacReservedIds)
          srcZoneOk && zemoOk && crewOrPicksOk
        | _, _ =>
          let excludeId := prop.sourceId.getD prop.spellId
          !prop.needsSacrificeOther ||
            perms.any (fun perm =>
              perm.id != excludeId && !removedIds.contains perm.id &&
                !propBfSacReservedIds.contains perm.id &&
                (g.isCreature perm || g.isArtifact perm))
  let existsValidDPicks (o : GameObject) (d : ManaAbilityDef)
      (extraEffTapped crewTapped : Array ObjectId) : Bool :=
    g.searchDisjointPicks p d.picks
      { sourceId := some o.id
        tapSource := d.tap
        sacrificeOrExileSource := d.sacrificeSelf || d.exileSelf
        discardOrExileHandSource := d.discardSelf || d.exileSelfFromHand
        preTappedIds := propTapReservedIds ++ extraEffTapped ++ crewTapped
        bfSacReservedIds := propBfSacReservedIds
        nonBfReservedIds := propNonBfReservedIds }
      false id
      (fun _ dTap dRem _ =>
        let totTapped := (if d.tap then #[o.id] else #[]) ++ crewTapped ++ dTap ++ extraEffTapped
        let totRemoved := (if d.removesSource then #[o.id] else #[]) ++ dRem
        propPostManaPayableAfter totTapped totRemoved)
  let existsValidDCrewAndPicks (o : GameObject) (d : ManaAbilityDef)
      (extraEffTapped : Array ObjectId) : Bool :=
    match d.crewPower? with
    | none => existsValidDPicks o d extraEffTapped #[]
    | some crewN =>
      o.isOnBattlefield &&
        g.searchCrewSelections p o.id crewN false id
          (fun picked _ => existsValidDPicks o d extraEffTapped picked)
          (excludeSelf := d.crewExcludesSelf)
          (tapSource := d.tap)
          (preTappedIds := propTapReservedIds ++ extraEffTapped)
  let effectiveDefForProp (o : GameObject) (d : ManaAbilityDef) : ManaAbilityDef :=
    match prop? with
    | some prop =>
      if d.removeAnyNumberPlusOne &&
          prop.sourceId == some o.id && prop.removePlusOneX &&
          !g.sourceCounterCostPaidFor o.id (some prop.spellId) .removeCounters (some .plusOnePlusOne) sinceIdx &&
          o.status.plusOnePlusOne ≤ ((g.findObject? prop.spellId).bind (·.chosenX)).getD 0 then
        g.manaAbilityDefAtZeroPlusOnes p o d
      else d
    | none => d
  let respectsPropReservations (o : GameObject) (d : ManaAbilityDef) : Bool :=
    match prop? with
    | none => true
    | some prop =>
      prop.cost.includesManaPayment &&
      (d.payLife == 0 || g.canPayLife p (prop.payLife + d.payLife)) &&
      (!d.tap || !propTapReservedIds.contains o.id) &&
      (!(d.sacrificeSelf || d.exileSelf) || !propBfSacReservedIds.contains o.id) &&
      (!(d.exileSelfFromHand || d.discardSelf || d.exileSelfFromGraveyard) ||
        !propRemoveReservedIds.contains o.id) &&
      (!d.removeStoryCounter ||
        !(prop.sourceId == some o.id && prop.activation.any (·.cost.removeStoryCounter) &&
          !g.sourceCounterCostPaidFor o.id (some prop.spellId) .removeCounters (some .story) sinceIdx &&
          o.status.story ≤ 1)) &&
      (!d.removeIndestructibleCounter ||
        !(prop.sourceId == some o.id && prop.activation.any (·.cost.removeIndestructibleCounter) &&
          !g.sourceCounterCostPaidFor o.id (some prop.spellId) .removeCounters (some .indestructible) sinceIdx &&
          o.status.indestructibleCounters ≤ 1)) &&
      d.exileManaSymbols?.all (fun (col?, minSyms, pred) =>
        g.canPayExileManaSymbols p o.id col? minSyms pred
          (excludedIds := propRemoveReservedIds ++ (if d.exileSelfFromGraveyard then #[o.id] else #[]))) &&
      existsValidDCrewAndPicks o d #[]
  let canPayEffCost (o : GameObject) (d : ManaAbilityDef) (effCost : ManaCost) : Bool :=
    if !effCost.includesManaPayment then true
    else
      let spendEff := ManaSpend.forAbility (g.types o) (g.supertypes o) (g.subtypes o)
      let effSrcs :=
        plainManaSrcs.filter fun (src, _) =>
          !(d.tap && src.id == o.id) && !propTapReservedIds.contains src.id
      let picksOkWith (extraTapped : Array ObjectId) : Bool :=
        existsValidDCrewAndPicks o d extraTapped
      let pcEff := parseManaCost effCost
      let poolEffVec := (g.player p).manaPool.spendableVec spendEff
      let preparedEff := effSrcs.filterMap fun (src, types) =>
        g.prepareManaSource src types effCost spendEff none (needSingleTapResolution := false)
      if picksOkWith (preparedEff.map (·.obj.id)) then
        (g.player p).manaPool.canPay effCost spendEff || canPayPrepared poolEffVec preparedEff pcEff
      else
        let (propAllPicks, propSacSrc, propDiscSrc) :=
          match prop? with
          | some prop => proposalPostManaCritInfo prop
          | none => (#[], false, false)
        let isCrit (s : GameObject) : Bool :=
          g.isCreature s || g.isArtifact s ||
            (d.tap && s.id == o.id) ||
            d.picks.any (fun pk =>
              match pk with
              | .custom (.tapObjects ..) | .custom (.or _) =>
                g.costPickAllows p (some o.id) pk s
                  (tapSource := d.tap)
                  (sacrificeOrExileSource := d.sacrificeSelf || d.exileSelf)
                  (discardOrExileHandSource := d.discardSelf || d.exileSelfFromHand)
              | _ => false) ||
            prop?.any (fun prop =>
              isCriticalPostManaSource g p prop propAllPicks propSacSrc propDiscSrc s)
        let (critArr, freeArr) := preparedEff.partition (fun (s : PreparedManaSource) => isCrit s.obj)
        let rec searchEff (idx : Nat) (curVec : ManaVec) (tappedIds : Array ObjectId) : Bool :=
          if !picksOkWith tappedIds then false
          else if canPayPrepared curVec freeArr pcEff then true
          else
            let rem := critArr.extract idx critArr.size
            if !canPayPrepared curVec (rem ++ freeArr) pcEff then false
            else if h : idx ≥ critArr.size then false
            else
              let s := critArr[idx]
              s.spendableChoices.any (fun (v, _, _) =>
                searchEff (idx + 1) (manaVecAdd curVec v) (tappedIds.push s.obj.id)) ||
                searchEff (idx + 1) curVec tappedIds
        searchEff 0 poolEffVec #[]
  let hasProducibleChoice (o : GameObject) (d : ManaAbilityDef) (effCost : ManaCost) : Bool :=
    !(d.allChoicesFor (fun ts => if ts.size > 1 then #[ts[0]!] else ts)).isEmpty ||
      d.extraEffect?.isSome || d.modeChoices.any (·.output?.isNone) ||
      (prop?.isNone && manaAbilityAllowsZeroOutput d && zeroOutputManaAbilityChangesState o d effCost) ||
      (includePoolSpending && effCost.includesManaPayment &&
        (!(g.player p).manaPool.units.isEmpty || canPayEffCost o d effCost) &&
        manaAbilityAllowsZeroOutput d)
  let usableAbilityOn (o : GameObject) (d : ManaAbilityDef) (requireNonPlain : Bool) : Bool :=
    let d := effectiveDefForProp o d
    let effCost := g.manaAbilityEffectiveCost p o d
    (!requireNonPlain || !g.isPlainTapManaAbilityDef p o d) &&
      g.manaAbilityDefUsable p o d &&
      hasProducibleChoice o d effCost &&
      (!d.tap ||
        (!o.status.tapped &&
          !(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p)))) &&
      respectsPropReservations o d &&
      canPayEffCost o d effCost
  match prop? with
  | none =>
    manaObjs.any (fun o => (g.manaAbilityDefs o).any (fun d => usableAbilityOn o d true))
  | some prop =>
    if !prop.cost.includesManaPayment then false
    else
      let spend := g.proposedManaSpend prop
      let canChainTo (o : GameObject) (d : ManaAbilityDef) (o2 : GameObject) (d2 : ManaAbilityDef) : Bool :=
        let lifeOk :=
          d.payLife == 0 || d2.payLife == 0 || g.canPayLife p (prop.payLife + d.payLife + d2.payLife)
        if !lifeOk then false
        else if o2.id != o.id then true
        else
          let sameIdx := d.activatedIdx.isSome && d.activatedIdx == d2.activatedIdx
          let turnLimitOk : Bool :=
            if !sameIdx then true
            else
              match d2.turnLimit?, d2.activatedIdx with
              | some lim, some i => g.abilityActivationsThisTurn o.id i (isBoast := d2.isBoast) + 1 < lim
              | some lim, none => g.activationsThisTurn o.id + 1 < lim
              | none, _ => true
          let lifetimeLimitOk : Bool :=
            if !sameIdx then true
            else
              match d2.lifetimeLimit?, d2.activatedIdx with
              | some lim, some i =>
                let effLim := if d2.isPowerUp then g.powerUpActivationLimit p else lim
                g.abilityActivationsSinceEntered o.id i (isPowerUp := d2.isPowerUp) (isExhaust := d2.isExhaust) + 1 < effLim
              | some _, none =>
                !(d2.isExhaust && g.exhaustUsed o.id) &&
                  !(d2.isPowerUp &&
                    Nat.max (g.powerUpActivations o.id) (if g.powerUpUsed o.id then 1 else 0) + 1 ≥
                      g.powerUpActivationLimit p)
              | none, _ => true
          !d.removesSource &&
            !(d.tap && d2.tap) &&
            !(d.removeStoryCounter && d2.removeStoryCounter && o.status.story ≤ 1) &&
            !(d.removeIndestructibleCounter && d2.removeIndestructibleCounter && o.status.indestructibleCounters ≤ 1) &&
            turnLimitOk && lifetimeLimitOk
      let otherManaCosts : Array (GameObject × ManaAbilityDef × ManaCost) :=
        manaObjs.foldl (fun acc o2 =>
          (g.manaAbilityDefs o2).foldl (fun acc d2Raw =>
            let d2 := effectiveDefForProp o2 d2Raw
            let eff2 := g.manaAbilityEffectiveCost p o2 d2
            if eff2.includesManaPayment && g.manaAbilityDefUsable p o2 d2 &&
                hasProducibleChoice o2 d2 eff2 &&
                (!d2.tap ||
                  (!o2.status.tapped &&
                    !(g.hasSummoningSickness o2 && !(g.isCreature o2 && g.activatesAsThoughHaste p)))) &&
                respectsPropReservations o2 d2 then
              acc.push (o2, d2, eff2)
            else acc) acc) #[]
      manaObjs.any fun o =>
        (g.manaAbilityDefs o).any fun dRaw =>
          let d := effectiveDefForProp o dRaw
          let effCost := g.manaAbilityEffectiveCost p o d
          let poolSpendLaunder :=
            includePoolSpending && effCost.includesManaPayment &&
              (!(g.player p).manaPool.units.isEmpty || canPayEffCost o d effCost)
          usableAbilityOn o d true &&
            (poolSpendLaunder || d.extraEffect?.isSome || d.modeChoices.any (·.output?.isNone) ||
              let dedupForProp (ts : Array ManaType) : Array ManaType :=
                if ts.size ≤ 1 then ts
                else Id.run do
                  let mut acc : Array ManaType := #[]
                  let mut seenZero := false
                  for t in ts do
                    match t with
                    | .colored c =>
                      let req :=
                        prop.cost.symbolsIncludingColor c > 0 ||
                          otherManaCosts.any (fun (o2, d2, c2) => canChainTo o d o2 d2 && c2.symbolsIncludingColor c > 0)
                      if !req then
                        if !seenZero then
                          seenZero := true
                          acc := acc.push t
                      else
                        acc := acc.push t
                    | .colorless => acc := acc.push t
                  return acc
              let extra := if o.isOnBattlefield && d.tap then g.extraMountainRedFromTap o #[.colorless] else #[]
              (d.allChoicesFor dedupForProp).any fun (added, restr, riders) =>
                let simPool :=
                  addRestrictedMana (addRestrictedMana ManaPool.empty added restr riders) extra .none
                simPool.coveredMana prop.cost spend > 0 ||
                  otherManaCosts.any (fun (o2, d2, eff2) =>
                    canChainTo o d o2 d2 &&
                      simPool.coveredMana eff2
                        (ManaSpend.forAbility (g.types o2) (g.supertypes o2) (g.subtypes o2)) > 0))

/-! ### Spell-Mana Outcome Tracking & $O(|P|)$ Forced-Source Uniqueness Probing -/

/-- Whether tapping every source in `sources` can pay `cost` for some type assignment. -/
def canPayTappingAll (g : Game) (pool : ManaPool) (cost : ManaCost)
    (sources : List (GameObject × Array ManaType))
    (spend : ManaSpend := {}) (prop? : Option ProposedSpell := none) : Bool :=
  g.canPayFromSources pool cost sources spend (prop? := prop?)

/-- Material spell-mana outcome tracked by `hasUniqueManaPayment`:
`SpellRiderSpec` riders, Treasure-spent, *Path of Ancestry* scry provenance,
and all `ManaSpentPred` / `ValueExpr.manaSpent` attributes (CR 106.6 / 614.1c). -/
structure SpellManaOutcome where
  cantBeCountered : Bool := false
  gainsHaste : Bool := false
  extraPlusOneCounters : Nat := 0
  fromTreasure : Bool := false
  ancestryScry : Bool := false
  fromSources : Array ObjectId := #[]
  spentColors : Array Color := #[]
  spentAmount : Nat := 0
  spentColorCount : Nat := 0
  explicitRiders : Array SpellRiderSpec := #[]
deriving BEq, Repr, Inhabited

/-- Summary of which `ManaSpentPred` / `ValueExpr.manaSpent` attributes are
referenced by the proposed spell, live objects in active zones, or delayed
triggers (CR 106.6 / 400.7d). -/
structure ManaSpentInterest where
  fromTreasure : Bool := false
  fromSourceIds : Array ObjectId := #[]
  colors : Array Color := #[]
  anyAmount : Bool := false
  anyColorCount : Bool := false
  riders : Array SpellRiderSpec := #[]
deriving BEq, Repr, Inhabited

def ManaSpentInterest.isEmpty (i : ManaSpentInterest) : Bool :=
  !i.fromTreasure && i.fromSourceIds.isEmpty && i.colors.isEmpty &&
    !i.anyAmount && !i.anyColorCount && i.riders.isEmpty

private def pushUnique {α : Type} [BEq α] (xs : Array α) (x : α) : Array α :=
  if xs.contains x then xs else xs.push x

def ManaSpentInterest.merge (a b : ManaSpentInterest) : ManaSpentInterest :=
  { fromTreasure := a.fromTreasure || b.fromTreasure
    fromSourceIds := b.fromSourceIds.foldl pushUnique a.fromSourceIds
    colors := b.colors.foldl pushUnique a.colors
    anyAmount := a.anyAmount || b.anyAmount
    anyColorCount := a.anyColorCount || b.anyColorCount
    riders := b.riders.foldl pushUnique a.riders }

/-- Merge a precompiled `StaticManaSpentInterest` into `acc`, binding
`fromSource` to `owner?` when present. -/
def ManaSpentInterest.mergeStatic (acc : ManaSpentInterest) (owner? : Option ObjectId)
    (s : StaticManaSpentInterest) : ManaSpentInterest :=
  if s.isEmpty then acc
  else
    { fromTreasure := acc.fromTreasure || s.fromTreasure
      fromSourceIds :=
        match owner? with
        | some id => if s.fromSource then pushUnique acc.fromSourceIds id else acc.fromSourceIds
        | none => acc.fromSourceIds
      colors := s.colors.foldl pushUnique acc.colors
      anyAmount := acc.anyAmount || s.anyAmount
      anyColorCount := acc.anyColorCount || s.anyColorCount
      riders := s.riders.foldl pushUnique acc.riders }

/-- Whether spending mana with a `.cantBeCountered` rider changes the outcome of
paying for `prop?` by granting `.uncounterableThisCast` (CR 106.6). -/
def cantBeCounteredRiderMatters (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell := none) : Bool :=
  spend.spell &&
    match prop? with
    | none => true
    | some prop =>
      prop.kind == .spell && !(g.findObject? prop.spellId).any g.uncounterableThisCast

/-- Whether spending mana with a creature-spell rider (`.gainsHaste` or
`.entersWithPlusOneCounters`) changes the outcome of paying for `prop?`
(CR 106.6 / 614.1c). -/
def creatureSpellRiderMatters (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell := none) : Bool :=
  spend.spell && spend.hasType .creature &&
    match prop? with
    | none => true
    | some prop =>
      prop.kind == .spell && (g.findObject? prop.spellId).any g.isCreature

private partial def modIsLayer3Or6 : ContinuousModification → Bool
  | .grantKeywords _ | .loseKeywords _ | .grantActivated _ | .grantTriggered _
  | .grantStatic _ | .copyActivatedFrom _ | .loseAllAbilities | .becomeCopyOf .. => true
  | .all mods => mods.any modIsLayer3Or6
  | _ => false

/-- Aggregate all `ManaSpentPred` and `ValueExpr.manaSpent` interests across the
proposed spell, all live objects in active zones, waiting triggers,
`g.delayedTriggers`, and active continuous ability/copy effects, powered by
precompiled `-O1` `CardDef.manaSpentInterest` summaries (CR 106.6 / 400.7d). -/
def spellManaSpentInterest (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell := none) : ManaSpentInterest :=
  if !spend.spell then {}
  else Id.run do
    let mut acc : ManaSpentInterest := {}
    let ls := g.layerSummary
    let anyBfStaticLayer3Or6 : Bool :=
      g.battlefieldAndEmblems.any fun o =>
        (g.staticAbilities o).any fun
          | .continuous _ _ mod => modIsLayer3Or6 mod
          | _ => false
    let hasDynamicLayer3Or6 :=
      ls.hasCopy || ls.hasText || ls.hasAbilities || ls.hasGrantedStaticAbilities ||
        ls.hasCwAbilities || anyBfStaticLayer3Or6
    match prop? with
    | none =>
      acc := { acc with fromTreasure := true }
    | some prop =>
      if prop.kind != .spell then return {}
      if let some spell := g.findObject? prop.spellId then
        let bc := g.baseCard spell
        let oid := some spell.id
        if let some eff := g.currentSpellEffect spell then
          acc := acc.mergeStatic oid eff.manaSpentInterest
        else if isModalSpellFace bc then
          for m in g.evalSpellModes prop.caster spell do
            acc := acc.mergeStatic oid m.manaSpentInterest
        for ac in g.additionalCostsFor spell bc do
          acc := acc.mergeStatic oid ac.cost.manaSpentInterest
        acc := acc.mergeStatic oid bc.manaSpentInterest.permanent
        for kw in g.currentKeywords spell do
          acc := acc.mergeStatic oid kw.manaSpentInterest
        for ab in g.activatedAbilitiesOf spell do
          acc := acc.mergeStatic oid ab.manaSpentInterest
        for ab in g.triggeredAbilities spell do
          acc := acc.mergeStatic oid ab.manaSpentInterest
        for sa in g.staticAbilities spell do
          acc := acc.mergeStatic oid sa.manaSpentInterest
        if let some back := bc.otherFace then
          acc := acc.mergeStatic oid back.manaSpentInterest.spell
    for o in g.objects do
      if !o.status.phasedOut then
        let oid := some o.id
        if o.isOnBattlefield || o.zone == .command then
          for kw in g.currentKeywords o do
            acc := acc.mergeStatic oid kw.manaSpentInterest
          for ab in g.activatedAbilitiesOf o do
            acc := acc.mergeStatic oid ab.manaSpentInterest
          for ab in g.triggeredAbilities o do
            acc := acc.mergeStatic oid ab.manaSpentInterest
          for sa in g.staticAbilities o do
            acc := acc.mergeStatic oid sa.manaSpentInterest
        else if o.zone == .stack then
          let zk := o.zone.kind
          let srcOid := o.sourceId.orElse fun () => oid
          for ab in g.activatedAbilitiesOf o do
            if ab.activeZones.contains zk then
              acc := acc.mergeStatic oid ab.manaSpentInterest
          acc := acc.mergeStatic oid ((g.baseCard o).manaSpentInterestForZone zk)
          for ab in g.triggeredAbilities o do
            if ab.activeZones.contains zk then
              acc := acc.mergeStatic oid ab.manaSpentInterest
          if let some eff := o.abilityEffect then
            acc := acc.mergeStatic srcOid eff.manaSpentInterest
          if let some tab := o.triggeredAbility then
            acc := acc.mergeStatic srcOid tab.manaSpentInterest
          if let some eff := g.currentSpellEffect o then
            acc := acc.mergeStatic oid eff.manaSpentInterest
          for kw in g.currentKeywords o do
            acc := acc.mergeStatic oid kw.manaSpentInterest
          for sa in g.staticAbilities o do
            acc := acc.mergeStatic oid sa.manaSpentInterest
        else
          let zk := o.zone.kind
          if !hasDynamicLayer3Or6 then
            if !isFaceDownMasked o then
              acc := acc.mergeStatic oid (o.printed.manaSpentInterestForZone zk)
          else
            acc := acc.mergeStatic oid ((g.baseCard o).manaSpentInterestForZone zk)
            for ab in g.activatedAbilitiesOf o do
              if ab.activeZones.contains zk then
                acc := acc.mergeStatic oid ab.manaSpentInterest
            for ab in g.triggeredAbilities o do
              if ab.activeZones.contains zk then
                acc := acc.mergeStatic oid ab.manaSpentInterest
    for w in g.waitingTriggers do
      let srcOid := some w.source.id
      acc := acc.mergeStatic srcOid w.ability.manaSpentInterest
      if let some eff := w.abilityEffect then
        acc := acc.mergeStatic srcOid eff.manaSpentInterest
    for dt in g.delayedTriggers do
      if let some instr := dt.instruction? then
        acc := acc.mergeStatic (dt.source.map (·.id)) instr.manaSpentInterest
    for (_, eff) in g.activeEffects do
      match eff with
      | .layered sc (.abilities add _) d =>
        if g.durationActive d then
          let srcOid? := match sc with | .objects #[oid] => some oid | _ => none
          for kw in add.keywords do
            acc := acc.mergeStatic srcOid? kw.manaSpentInterest
          for sa in add.staticAbilities do
            acc := acc.mergeStatic srcOid? sa.manaSpentInterest
          for ab in add.triggeredAbilities do
            acc := acc.mergeStatic srcOid? ab.manaSpentInterest
      | .layered sc (.copy card) d =>
        if g.durationActive d then
          let srcOid? := match sc with | .objects #[oid] => some oid | _ => none
          acc := acc.mergeStatic srcOid? card.manaSpentInterest.spell
          if let some back := card.otherFace then
            acc := acc.mergeStatic srcOid? back.manaSpentInterest.spell
      | _ => pure ()
    return acc

/-- Whether spending mana from a Treasure changes the outcome of paying for
`prop?` (CR 106.6 / 111.10a). -/
def treasureManaMatters (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell := none) : Bool :=
  (spellManaSpentInterest g spend prop?).fromTreasure

/-- Whether spending mana from a *Path of Ancestry* source changes the outcome
of paying for `prop?` by triggering its scry 1 (CR 106.6). -/
def ancestryManaMatters (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell := none) : Bool :=
  spend.spell && spend.hasType .creature &&
    match prop? with
    | none => true
    | some prop =>
      prop.kind == .spell &&
        match g.findObject? prop.spellId with
        | none => false
        | some spell =>
          let liveCmds := g.objects.filter (fun o => o.owner == prop.caster && o.isCommander)
          let cmdTypes :=
            if !liveCmds.isEmpty then
              liveCmds.foldl (fun acc o => acc ++ (g.subtypes o).filter CardSubtype.isCreatureType) #[]
            else
              (g.player prop.caster).commanderCreatureTypes
          g.isCreature spell &&
            !g.ancestryManaSpentOn spell.id &&
            (g.subtypes spell).any (fun sub => sub.isCreatureType && cmdTypes.contains sub)

/-- Material spell-mana outcome produced by spending `spentUnits` on `prop?`
(CR 106.6 / 614.1c). -/
def spellManaOutcome (g : Game) (spend : ManaSpend)
    (prop? : Option ProposedSpell) (spentUnits : Array ManaUnit) : SpellManaOutcome :=
  let interest := spellManaSpentInterest g spend prop?
  let cbcMatters := cantBeCounteredRiderMatters g spend prop?
  let crMatters := creatureSpellRiderMatters g spend prop?
  let trMatters := interest.fromTreasure
  let ancMatters := ancestryManaMatters g spend prop?
  let colorCount : Nat :=
    if !interest.anyColorCount then 0
    else
      (spentUnits.foldl (fun (acc : Array Color) u =>
        match u.mana with
        | .colored c => if acc.contains c then acc else acc.push c
        | .colorless => acc) #[]).size
  { cantBeCountered := cbcMatters && spentUnits.any (·.hasRider .cantBeCountered)
    gainsHaste := crMatters && spentUnits.any (·.hasRider .gainsHaste)
    extraPlusOneCounters :=
      if !crMatters then 0
      else
        spentUnits.foldl (fun acc u =>
          acc + u.allRiders.foldl (fun s r =>
            match r with
            | .entersWithPlusOneCounters n => s + n
            | _ => s) 0) 0
    fromTreasure := trMatters && spentUnits.any (·.fromTreasure)
    ancestryScry := ancMatters && spentUnits.any (fun u => u.source.any g.isAncestrySourceId)
    fromSources :=
      interest.fromSourceIds.filter (fun sid => spentUnits.any (·.source == some sid))
    spentColors :=
      interest.colors.filter (fun c => spentUnits.any (·.mana == .colored c))
    spentAmount := if interest.anyAmount then spentUnits.size else 0
    spentColorCount := colorCount
    explicitRiders :=
      interest.riders.filter (fun r => spentUnits.any (·.hasRider r)) }

/-- Whether activating non-plain mana ability `d` on `o` can change the material
spell-mana outcome relative to `outcome0` for `prop` (CR 106.6 / 614.1c). -/
def manaAbilityDefCanChangeOutcome (g : Game) (spend : ManaSpend)
    (prop : ProposedSpell) (o : GameObject) (d : ManaAbilityDef)
    (outcome0 : SpellManaOutcome) : Bool :=
  if d.extraEffect?.isSome || d.modeChoices.any (·.output?.isNone) then
    true
  else
  let interest := spellManaSpentInterest g spend (some prop)
  let cbcMatters := cantBeCounteredRiderMatters g spend (some prop)
  let crMatters := creatureSpellRiderMatters g spend (some prop)
  let ancMatters := ancestryManaMatters g spend (some prop)
  let hasTwobrid := prop.cost.symbols.any (fun | .twobrid _ => true | _ => false)
  let p := (g.controllerOf o).getD o.owner
  let spendsPoolMana := (g.manaAbilityEffectiveCost p o d).includesManaPayment
  let anyOutcomeMatters := cbcMatters || crMatters || ancMatters || !interest.isEmpty
  if spendsPoolMana && anyOutcomeMatters && !(g.player p).manaPool.units.isEmpty then
    true
  else
  let checkVariant (prodTypes : Array ManaType) (restr : Option ManaSpendRestriction)
      (riders : Array SpellRiderSpec) (srcId? : Option ObjectId) (isTr : Bool) : Bool :=
    !prodTypes.isEmpty && g.restrictionAllowsProposed restr prop &&
      let allRiders : Array SpellRiderSpec :=
        let fromRestr := match restr with | some r => r.riders | none => #[]
        riders.foldl (fun acc r => if acc.contains r then acc else acc.push r) fromRestr
      let hasCbc := allRiders.contains .cantBeCountered
      let hasHaste := allRiders.contains .gainsHaste
      let hasCounters := allRiders.any (fun | .entersWithPlusOneCounters n => n > 0 | _ => false)
      let isAnc := srcId?.any g.isAncestrySourceId
      let hasHybridOrTwobridDisplace :=
        prop.cost.symbols.any fun
          | .hybrid a b => prodTypes.contains (.colored a) || prodTypes.contains (.colored b)
          | .twobrid c => prodTypes.contains (.colored c)
          | _ => false
      let canDisplaceRiderTier :=
        restr.isSome || !allRiders.isEmpty || hasHybridOrTwobridDisplace || spendsPoolMana
      let addsAttr :=
        (hasCbc && !outcome0.cantBeCountered && cbcMatters) ||
        (hasHaste && !outcome0.gainsHaste && crMatters) ||
        (hasCounters && crMatters) ||
        (isTr && !outcome0.fromTreasure && interest.fromTreasure) ||
        (isAnc && !outcome0.ancestryScry && ancMatters) ||
        (srcId?.any (fun sid =>
          interest.fromSourceIds.contains sid && !outcome0.fromSources.contains sid)) ||
        interest.colors.any (fun c =>
          !outcome0.spentColors.contains c && prodTypes.contains (.colored c)) ||
        (interest.anyColorCount &&
          prodTypes.any (fun | .colored _ => true | .colorless => false)) ||
        (interest.anyAmount && hasTwobrid && hasHybridOrTwobridDisplace) ||
        interest.riders.any (fun r =>
          allRiders.contains r && !outcome0.explicitRiders.contains r)
      let displacesAttr :=
        prop.cost.includesManaPayment &&
          ((outcome0.cantBeCountered && !hasCbc && canDisplaceRiderTier) ||
           (outcome0.gainsHaste && !hasHaste && canDisplaceRiderTier) ||
           (outcome0.extraPlusOneCounters > 0 && !hasCounters && canDisplaceRiderTier) ||
           (outcome0.fromTreasure && !isTr && canDisplaceRiderTier) ||
           (outcome0.ancestryScry && !isAnc) ||
           outcome0.fromSources.any (fun sid => srcId? != some sid) ||
           outcome0.spentColors.any (fun c => prodTypes.any (· != .colored c)) ||
           (interest.anyColorCount && outcome0.spentColorCount > 0) ||
           (interest.anyAmount && hasTwobrid && (hasHybridOrTwobridDisplace || spendsPoolMana)) ||
           outcome0.explicitRiders.any (fun r =>
             !allRiders.contains r && canDisplaceRiderTier))
      addsAttr || displacesAttr
  let isTr := g.hasSubtype o .treasure
  let variants : Array (Array ManaType × Option ManaSpendRestriction × Array SpellRiderSpec) :=
    if d.modeChoices.isEmpty then
      #[(d.output.producibleTypes, d.restriction, d.riders)]
    else
      d.modeChoices.filterMap fun m =>
        m.output?.map fun out => (out.producibleTypes, m.restriction, m.riders)
  let mainFlips :=
    variants.any fun (pts, restr, riders) =>
      checkVariant pts restr riders (some o.id) isTr
  if mainFlips then true
  else
    let producesAny := variants.any (fun (pts, _, _) => !pts.isEmpty)
    if o.isOnBattlefield && g.hasSubtype o .mountain && d.tap && producesAny then
      (g.mountainExtraRedEntriesThisTurn p).any fun (n, src?) =>
        n > 0 && checkVariant #[.colored .red] none #[] src? false
    else false

private def maskBit (mask i : Nat) : Bool :=
  ((mask >>> i) &&& 1) == 1

private def sameLeftoverPool (a b : ManaPool) : Bool :=
  let ua := a.units
  let ub := b.units
  ua.size == ub.size &&
    ua.all (fun x => (ua.filter (· == x)).size == (ub.filter (· == x)).size)

/-- Whether tapping one or more cost-preserving extra plain sources in
`allSources \ baseIds` alongside `minSubBlocks` on top of `initPool` can change
`SpellManaOutcome` away from `outcome0` (CR 106.6). -/
private partial def canExtraPlainSourcesChangeOutcome (g : Game) (initPool : ManaPool)
    (minSubBlocks : Array (Array ManaUnit)) (cost : ManaCost)
    (allSources : Array (GameObject × Array ManaType))
    (baseIds : Array ObjectId) (spend : ManaSpend)
    (prop? : Option (PlayerId × ProposedSpell)) (outcome0 : SpellManaOutcome) : Bool :=
  let activeProp? := prop?.map (·.2)
  let interest := spellManaSpentInterest g spend activeProp?
  let cbcMatters := cantBeCounteredRiderMatters g spend activeProp?
  let crMatters := creatureSpellRiderMatters g spend activeProp?
  let trMatters := interest.fromTreasure
  let ancMatters := ancestryManaMatters g spend activeProp?
  let extraEntries : Array (GameObject × Array TapManaChoice) :=
    allSources.filterMap fun (src, types) =>
      if baseIds.contains src.id then none
      else if !prop?.all (fun (p, prop) => g.tapPreservesPostManaCosts p prop (baseIds.push src.id)) then
        none
      else
        let cs := g.tapChoicesForSource src types cost (prop? := activeProp?)
          (maxZeroReps? := some 0) (needSingleTapResolution := false)
        if cs.isEmpty then none else some (src, cs)
  if extraEntries.isEmpty then false
  else
    let flips (extraBlocks : Array (Array ManaUnit)) : Bool :=
      let checkBlocks (blocks : Array (Array ManaUnit)) : Bool :=
        let units := blocks.foldl (fun acc blk => acc ++ blk) initPool.units
        match ({ units } : ManaPool).payUnits? cost spend with
        | some (_, spent) => spellManaOutcome g spend activeProp? spent != outcome0
        | none => false
      let testBaseWithSingleExtra (base : Array (Array ManaUnit)) (ex : Array ManaUnit) : Bool :=
        if base.isEmpty then checkBlocks #[ex]
        else
          let k := base.size
          (List.range (k + 1)).any fun pos =>
            checkBlocks (base.extract 0 pos ++ #[ex] ++ base.extract pos k)
      let anyDistinctPermWithinBudget (blocks : Array (Array ManaUnit)) (budget : Nat)
          (onPerm : Array (Array ManaUnit) → Bool) : Bool :=
        let n := blocks.size
        let rec go (chosen : Array (Array ManaUnit)) (usedMask : Nat) (rem : Nat) : Bool × Nat :=
          if rem == 0 then
            (true, 0)
          else if chosen.size == n then
            (onPerm chosen, rem - 1)
          else Id.run do
            let mut r := rem
            let mut tried : Array (Array ManaUnit) := #[]
            for i in [0:n] do
              if !maskBit usedMask i then
                let blk := blocks[i]!
                if !tried.contains blk then
                  tried := tried.push blk
                  let (hit, r') := go (chosen.push blk) (usedMask ||| (1 <<< i)) r
                  if hit then return (true, r')
                  r := r'
            return (false, r)
        (go #[] 0 budget).1
      if extraBlocks.size == 1 then
        let ex := extraBlocks[0]!
        if minSubBlocks.size ≤ 1 then
          testBaseWithSingleExtra minSubBlocks ex
        else
          anyDistinctPermWithinBudget minSubBlocks 128 (fun base => testBaseWithSingleExtra base ex)
      else
        anyDistinctPermWithinBudget (minSubBlocks ++ extraBlocks) 128 checkBlocks
    let singleFlips :=
      extraEntries.any fun (_, cs) => cs.any fun ch => flips #[(ch.applyToPool {}).units]
    if singleFlips then true
    else
      let choiceRiders (ch : TapManaChoice) : Array SpellRiderSpec :=
        let fromRestr := match ch.restriction with | some r => r.riders | none => #[]
        ch.riders.foldl (fun acc r => if acc.contains r then acc else acc.push r) fromRestr
      let choiceHasCbc (ch : TapManaChoice) : Bool := (choiceRiders ch).contains .cantBeCountered
      let choiceHasHaste (ch : TapManaChoice) : Bool := (choiceRiders ch).contains .gainsHaste
      let choiceHasCounters (ch : TapManaChoice) : Bool :=
        (choiceRiders ch).any (fun | .entersWithPlusOneCounters n => n > 0 | _ => false)
      let choiceHasSource (ch : TapManaChoice) (sid : ObjectId) : Bool :=
        ch.source == some sid || ch.extraRed.any (·.source == some sid)
      let choiceIsAnc (ch : TapManaChoice) : Bool :=
        ch.source.any g.isAncestrySourceId ||
          ch.extraRed.any (fun u => u.source.any g.isAncestrySourceId)
      let choiceHasColor (ch : TapManaChoice) (c : Color) : Bool :=
        ch.baseAdded.contains (.colored c) || ch.extraRed.any (·.mana == .colored c)
      let choiceHasColored (ch : TapManaChoice) : Bool :=
        ch.baseAdded.any (fun | .colored _ => true | .colorless => false) ||
          ch.extraRed.any (fun u => match u.mana with | .colored _ => true | .colorless => false)
      let manaOrderRank : ManaType → Nat
        | .colorless => 6
        | .colored .white => 5
        | .colored .blue => 4
        | .colored .black => 3
        | .colored .red => 2
        | .colored .green => 1
      let neededTypesInit : Array ManaType :=
        cost.symbols.foldl (fun acc sym =>
          match sym with
          | .colored c => acc.push (.colored c)
          | .colorless => acc.push .colorless
          | .hybrid a b => acc.push (.colored a) |>.push (.colored b)
          | .twobrid c => acc.push (.colored c)
          | .generic _ | .x => acc) #[]
      let greedyPass (keepChoice : TapManaChoice → Bool) : Bool := Id.run do
        let mut remNeeded := neededTypesInit
        let scoreChoice (ch : TapManaChoice) : Nat :=
          let restrScore :=
            match ch.restriction with
            | some r => if r.isNarrow then 4000 else 3000
            | none => 0
          let needHits :=
            ch.baseAdded.foldl (fun acc t => if remNeeded.contains t then acc + 1 else acc) 0
          let orderBonus :=
            ch.baseAdded.foldl (fun acc t => max acc (manaOrderRank t)) 0
          restrScore + needHits * 100 + ch.totalSize * 10 + orderBonus
        let mut cands : Array (Nat × GameObject × TapManaChoice) := #[]
        for (src, cs) in extraEntries do
          let mut best? : Option (Nat × TapManaChoice) := none
          for ch in cs do
            if keepChoice ch then
              let sc := scoreChoice ch
              match best? with
              | none => best? := some (sc, ch)
              | some (bestSc, _) => if sc > bestSc then best? := some (sc, ch)
          if let some (sc, ch) := best? then
            cands := cands.push (sc, src, ch)
        let sorted := cands.qsort (fun a b => a.1 > b.1)
        let mut extraBlocks : Array (Array ManaUnit) := #[]
        let mut usedIds := baseIds
        for (_, src, ch0) in sorted do
          let mut chosen := ch0
          if let some (_, cs) := extraEntries.find? (fun e => e.1.id == src.id) then
            let mut bestSc := scoreChoice ch0
            for ch in cs do
              if keepChoice ch then
                let sc := scoreChoice ch
                if sc > bestSc then
                  bestSc := sc
                  chosen := ch
          let nextIds := usedIds.push src.id
          if prop?.all (fun (p, prop) => g.tapPreservesPostManaCosts p prop nextIds) then
            usedIds := nextIds
            extraBlocks := extraBlocks.push (chosen.applyToPool {}).units
            for t in chosen.baseAdded do
              if let some idx := remNeeded.findIdx? (· == t) then
                remNeeded := remNeeded.eraseIdxIfInBounds idx
            if flips extraBlocks then
              return true
        return false
      let greedyFlips : Bool :=
        (outcome0.cantBeCountered && greedyPass (fun ch => !choiceHasCbc ch)) ||
        (outcome0.gainsHaste && greedyPass (fun ch => !choiceHasHaste ch)) ||
        (outcome0.extraPlusOneCounters > 0 && greedyPass (fun ch => !choiceHasCounters ch)) ||
        (outcome0.fromTreasure && greedyPass (fun ch => !ch.fromTreasure)) ||
        (outcome0.ancestryScry && greedyPass (fun ch => !choiceIsAnc ch)) ||
        (cbcMatters && !outcome0.cantBeCountered && greedyPass choiceHasCbc) ||
        (crMatters && !outcome0.gainsHaste && greedyPass choiceHasHaste) ||
        (crMatters && greedyPass choiceHasCounters) ||
        (trMatters && !outcome0.fromTreasure && greedyPass (fun ch => ch.fromTreasure)) ||
        (ancMatters && !outcome0.ancestryScry && greedyPass choiceIsAnc) ||
        interest.fromSourceIds.any (fun sid =>
          if outcome0.fromSources.contains sid then greedyPass (fun ch => !choiceHasSource ch sid)
          else greedyPass (fun ch => choiceHasSource ch sid)) ||
        interest.colors.any (fun c =>
          if outcome0.spentColors.contains c then greedyPass (fun ch => !choiceHasColor ch c)
          else greedyPass (fun ch => choiceHasColor ch c)) ||
        (interest.anyColorCount &&
          (greedyPass choiceHasColored ||
           greedyPass (fun ch => ch.baseAdded.contains .colorless) ||
           Color.all.any (fun c => greedyPass (fun ch => choiceHasColor ch c)))) ||
        (interest.anyAmount &&
          cost.symbols.any (fun | .twobrid _ => true | _ => false) &&
          cost.symbols.any (fun
            | .twobrid c => greedyPass (fun ch => choiceHasColor ch c)
            | .hybrid a b =>
              greedyPass (fun ch => choiceHasColor ch a) ||
                greedyPass (fun ch => choiceHasColor ch b)
            | _ => false)) ||
        interest.riders.any (fun r =>
          if outcome0.explicitRiders.contains r then
            greedyPass (fun ch => !(choiceRiders ch).contains r)
          else
            greedyPass (fun ch => (choiceRiders ch).contains r))
      if greedyFlips then true
      else
        let maxDepth := min extraEntries.size (max 2 cost.manaValue)
        let rec dfs (idx depth : Nat) (curExtra : Array (Array ManaUnit))
            (usedIds : Array ObjectId) (budget : Nat) : Bool × Nat :=
          if budget == 0 then (false, 0)
          else if depth ≥ maxDepth || idx ≥ extraEntries.size then (false, budget)
          else
            let (src, cs) := extraEntries[idx]!
            let nextIds := usedIds.push src.id
            let (hitTake, remBudget) :=
              if prop?.all (fun (p, prop) => g.tapPreservesPostManaCosts p prop nextIds) then
                cs.foldl (fun (found, b) ch =>
                  if found || b == 0 then (found, b)
                  else
                    let nextExtra := curExtra.push (ch.applyToPool {}).units
                    if flips nextExtra then (true, b - 1)
                    else dfs (idx + 1) (depth + 1) nextExtra nextIds (b - 1)) (false, budget)
              else (false, budget)
            if hitTake || remBudget == 0 then (hitTake, remBudget)
            else dfs (idx + 1) depth curExtra usedIds remBudget
        let (hit, remBudget) := dfs 0 0 #[] baseIds 256
        hit || remBudget == 0

private partial def minSubOrderFlips (g : Game) (initPool : ManaPool)
    (blocks : Array (Array ManaUnit)) (cost : ManaCost) (spend : ManaSpend)
    (activeProp? : Option ProposedSpell) (left0 : ManaPool)
    (out0 : SpellManaOutcome) : Bool :=
  let testOrder (perm : Array (Array ManaUnit)) : Bool :=
    let u := perm.foldl (fun acc blk => acc ++ blk) initPool.units
    match ({ units := u } : ManaPool).payUnits? cost spend with
    | none => true
    | some (lp', su') =>
      let ro' := spellManaOutcome g spend activeProp? su'
      ro' != out0 || !sameLeftoverPool lp' left0
  let k := blocks.size
  if k < 2 || left0.units.isEmpty then false
  else if k ≤ 4 then
    let rec permSearch (chosen : Array (Array ManaUnit)) (usedMask : Nat) : Bool :=
      if chosen.size == k then
        testOrder chosen
      else
        (List.range k).any fun i =>
          if maskBit usedMask i then false
          else permSearch (chosen.push blocks[i]!) (usedMask ||| (1 <<< i))
    permSearch #[] 0
  else Id.run do
    if testOrder blocks.reverse then return true
    for j in [0:k] do
      let bj := blocks[j]!
      let rest := blocks.extract 0 j ++ blocks.extract (j + 1) k
      if j > 0 && testOrder (#[bj] ++ rest) then return true
      if j + 1 < k && testOrder (rest.push bj) then return true
    let mut swaps := 0
    for i in [0:k] do
      for j in [i + 1:k] do
        if blocks[i]! != blocks[j]! && swaps < 64 then
          swaps := swaps + 1
          let swapped := (blocks.set! i blocks[j]!).set! j blocks[i]!
          if testOrder swapped then return true
    return false

private partial def uniqueSubsetHasUniqueOutcome (g : Game) (pool : ManaPool) (cost : ManaCost)
    (allSources minSub : Array (GameObject × Array ManaType))
    (spend : ManaSpend := {})
    (prop? : Option (PlayerId × ProposedSpell) := none) : Bool :=
  let activeProp? := prop?.map (·.2)
  let interest := spellManaSpentInterest g spend activeProp?
  let anyOutcomeMatters :=
    cantBeCounteredRiderMatters g spend activeProp? ||
      creatureSpellRiderMatters g spend activeProp? ||
      ancestryManaMatters g spend activeProp? ||
      !interest.isEmpty
  let minSubIds := minSub.map (·.1.id)
  let hasExtraPlain : Bool :=
    allSources.any fun (src, _) =>
      !minSubIds.contains src.id &&
        prop?.all (fun (p, prop) => g.tapPreservesPostManaCosts p prop (minSubIds.push src.id))
  let needReps : Bool := anyOutcomeMatters && hasExtraPlain
  let minUnits := Game.minManaUnitsForCost cost
  let roughMaxAdded : Nat :=
    minSub.foldl (fun acc (src, types) =>
      let cs := g.tapChoicesForSource src types cost (prop? := activeProp?)
        (maxZeroReps? := some 1) (needSingleTapResolution := false)
      acc + cs.foldl (fun m (ch : TapManaChoice) => max m ch.totalSize) 0) 0
  let maxZeroReps : Nat :=
    if anyOutcomeMatters || !pool.units.isEmpty || pool.total + roughMaxAdded > minUnits then 0
    else 1
  let srcArr : Array (GameObject × Array TapManaChoice × Nat) := minSub.map fun (src, types) =>
    let cs := g.tapChoicesForSource src types cost (prop? := activeProp?)
      (maxZeroReps? := some maxZeroReps) (needSingleTapResolution := false)
    let maxOut := cs.foldl (fun m (ch : TapManaChoice) => max m ch.totalSize) 0
    (src, cs, maxOut)
  let sufMax : Array Nat := Id.run do
    let mut out := Array.replicate (srcArr.size + 1) 0
    let mut i := srcArr.size
    while i > 0 do
      i := i - 1
      out := out.set! i (srcArr[i]!.2.2 + out[i + 1]!)
    return out
  let sameBlockSeq (a b : Array (Array ManaUnit)) : Bool :=
    a.size == b.size &&
      (List.range a.size).all fun i =>
        sameLeftoverPool { units := a[i]! } { units := b[i]! }
  let rec collect (curPool : ManaPool) (addedBlocks : Array (Array ManaUnit)) (idx : Nat)
      (outcomes : Array (ManaPool × SpellManaOutcome)) (repAdded : Array (Array (Array ManaUnit)))
      (repOverflow : Bool) (budget : Nat) :
      Array (ManaPool × SpellManaOutcome) × Array (Array (Array ManaUnit)) × Bool × Nat :=
    if outcomes.size ≥ 2 || repOverflow || budget == 0 then
      (outcomes, repAdded, repOverflow, budget)
    else if idx ≥ srcArr.size then
      match curPool.payUnits? cost spend with
      | none => (outcomes, repAdded, repOverflow, budget - 1)
      | some (leftPool, spentUnits) =>
        let rOut := spellManaOutcome g spend activeProp? spentUnits
        if addedBlocks.size ≥ 2 && !leftPool.units.isEmpty &&
            minSubOrderFlips g pool addedBlocks cost spend activeProp? leftPool rOut then
          (outcomes, repAdded, true, budget - 1)
        else
          let (repAdded, repOverflow) :=
            if !needReps || repAdded.any (fun a => sameBlockSeq a addedBlocks) then
              (repAdded, repOverflow)
            else if repAdded.size < 64 then
              (repAdded.push addedBlocks, repOverflow)
            else
              (repAdded, true)
          if outcomes.any (fun (lp, ro) => ro == rOut && sameLeftoverPool lp leftPool) then
            (outcomes, repAdded, repOverflow, budget - 1)
          else
            (outcomes.push (leftPool, rOut), repAdded, repOverflow, budget - 1)
    else if curPool.total + sufMax[idx]! < minUnits then
      (outcomes, repAdded, repOverflow, budget)
    else
      let (_, cs, _) := srcArr[idx]!
      cs.foldl (fun (acc, reps, ov, b) (ch : TapManaChoice) =>
        if acc.size ≥ 2 || ov || b == 0 then (acc, reps, ov, b)
        else
          let blk := (ch.applyToPool {}).units
          collect (ch.applyToPool curPool) (addedBlocks.push blk) (idx + 1) acc reps ov b)
        (outcomes, repAdded, repOverflow, budget)
  let (outcomes, repAdded, repOverflow, remBudget) := collect pool #[] 0 #[] #[] false 4096
  if remBudget == 0 || repOverflow then false
  else
    match outcomes with
    | #[(_, outcome0)] =>
      if !needReps then true
      else if repAdded.isEmpty then false
      else
        !repAdded.any fun minSubBlocks =>
          canExtraPlainSourcesChangeOutcome g pool minSubBlocks cost allSources minSubIds
            spend prop? outcome0
    | _ => false

/-- The unique inclusion-minimal non-empty set of sources that can pay `cost`,
if any, computed via exact $O(|P|)$ forced-source probing with equivalence-class
symmetry collapsing (CR 106.4 / 106.6 / 601.2g).

A non-empty set $M \subseteq S$ is the unique inclusion-minimal paying subset
(when `pool` alone cannot pay `cost`) if and only if $M = F$, where
$F = \{ s \in S \mid \neg \text{anySubsetOk}(S \setminus \{s\}) \}$, and
`subOk(F)` holds. -/
def uniquePayingSourceSet (g : Game) (pool : ManaPool) (cost : ManaCost)
    (sources : Array (GameObject × Array ManaType))
    (spend : ManaSpend := {})
    (prop? : Option (PlayerId × ProposedSpell) := none) :
    Option (Array (GameObject × Array ManaType)) :=
  if sources.isEmpty then none
  else
    let activeProp? := prop?.map (·.2)
    let pc := parseManaCost cost
    let poolVec := pool.spendableVec spend
    let indexedPrepared : Array (Nat × Option PreparedManaSource) :=
      (List.range sources.size).toArray.map fun i =>
        let (src, types) := sources[i]!
        (i, g.prepareManaSource src types cost spend activeProp? (needSingleTapResolution := false))
    let preparedAt (indices : Array Nat) : Array PreparedManaSource :=
      indices.filterMap fun i => indexedPrepared[i]!.2
    let subOkIndices (indices : Array Nat) : Bool :=
      let ids := indices.map (fun i => sources[i]!.1.id)
      prop?.all (fun (p, prop) => g.tapPreservesPostManaCosts p prop ids) &&
        (pool.canPay cost spend || canPayPrepared poolVec (preparedAt indices) pc)
    let anySubsetOkIndices (indices : Array Nat) : Bool :=
      (findCostPreservingPrepared? g pool cost (preparedAt indices) spend prop? #[]
        (needPlan := false)).isSome
    let checkOutcome (indices : Array Nat) : Option (Array (GameObject × Array ManaType)) :=
      let minSub := indices.map (fun i => sources[i]!)
      if uniqueSubsetHasUniqueOutcome g pool cost sources minSub spend prop? then
        some minSub
      else none
    let allIndices := (List.range sources.size).toArray
    if pool.canPay cost spend then
      -- Only a single valid singleton can be the unique non-empty paying subset.
      let validSingles := allIndices.filter (fun i => subOkIndices #[i])
      if validSingles.size == 1 then checkOutcome validSingles else none
    else if !anySubsetOkIndices allIndices then
      none
    else Id.run do
      -- Probe once per symmetry equivalence class of sources.
      let symKey (i : Nat) : Option PostManaSourceKey :=
        match indexedPrepared[i]!.2 with
        | none => none
        | some s =>
          match prop? with
          | some (p, prop) =>
            let (allPicks, sacSrc, discSrc) := proposalPostManaCritInfo prop
            some (postManaSourceKey g p prop allPicks sacSrc discSrc s.obj s.choices)
          | none =>
            some (false, false, false, false, false, 0, #[],
              s.choices.map (fun ch => (ch.baseAdded, ch.extraRed, ch.restriction, ch.riders)))
      let mut keyCache : Array (PostManaSourceKey × Bool) := #[]
      let mut forcedIndices : Array Nat := #[]
      for i in [0 : sources.size] do
        match symKey i with
        | none => pure () -- Unusable source can never be forced.
        | some k =>
          let mut isForced := false
          match keyCache.find? (·.1 == k) with
          | some (_, f) => isForced := f
          | none =>
            let withoutI := allIndices.extract 0 i ++ allIndices.extract (i + 1) sources.size
            let f := !anySubsetOkIndices withoutI
            keyCache := keyCache.push (k, f)
            isForced := f
          if isForced then
            forcedIndices := forcedIndices.push i
      if !forcedIndices.isEmpty && subOkIndices forcedIndices then
        return checkOutcome forcedIndices
      else
        return none

/-- Alias for `uniquePayingSourceSet`, retained for callers that previously
dispatched to a large-board fallback. -/
abbrev uniquePayingSourceSetLarge := @uniquePayingSourceSet

/-- True when the locked-in mana cost has exactly one legal payment. -/
def hasUniqueManaPayment (g : Game) : Bool :=
  match g.pending, g.proposedSpell with
  | .activateManaAbilities p, some prop =>
    if !g.canPayLife p prop.payLife then false
    else if !g.sourceStillPayable prop then false
    else if !g.tapPreservesPostManaCosts p prop #[] then false
    else
      let canConvokeOrImprovise : Bool :=
        prop.kind == .spell && prop.cost.includesManaPayment &&
          match g.findObject? prop.spellId with
          | none => false
          | some spell =>
            let hasConvoke := KeywordAbility.hasConvoke (g.currentKeywords spell)
            let hasImprovise := g.spellHasImprovise (g.baseCard spell) p (spellObj? := some spell)
            (hasConvoke || hasImprovise) &&
              (g.permanentsOf p).any (fun o =>
                !o.status.tapped && !prop.teamworkCreatures.contains o.id &&
                  ((hasConvoke && g.isCreature o &&
                      (prop.cost.convokePayOne (g.colors o)).isSome) ||
                    (hasImprovise && g.isArtifact o && prop.cost.genericCount > 0)))
      if canConvokeOrImprovise then false
      else
        let pool := (g.player p).manaPool
        let spend := g.proposedManaSpend prop
        let sources := g.manaSourcesForProposed p prop
        let interest := spellManaSpentInterest g spend (some prop)
        let anyOutcomeMatters :=
          cantBeCounteredRiderMatters g spend (some prop) ||
            creatureSpellRiderMatters g spend (some prop) ||
            ancestryManaMatters g spend (some prop) ||
            !interest.isEmpty
        let includePoolSpend := anyOutcomeMatters
        match pool.payUnits? prop.cost spend with
        | some (_, spent0) =>
          let handManaObjs :=
            (g.player p).hand.filterMap fun id =>
              (g.findObject? id).bind fun o =>
                if !(g.activatedAbilitiesOf o).isEmpty then some o else none
          let gyManaObjs :=
            (g.player p).graveyard.filterMap fun id =>
              (g.findObject? id).bind fun o =>
                if !(g.activatedAbilitiesOf o).isEmpty then some o else none
          let manaObjs := g.permanentsOf p ++ handManaObjs ++ gyManaObjs
          let tapReady (o : GameObject) (d : ManaAbilityDef) : Bool :=
            !d.tap ||
              (!o.status.tapped &&
                !(g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p)))
          if !anyOutcomeMatters then
            !(g.hasUsableNonPlainManaAbility p (some prop) (includePoolSpending := false) &&
              manaObjs.any (fun o =>
                (g.manaAbilityDefs o).any (fun d =>
                  !g.isPlainTapManaAbilityDef p o d &&
                    g.manaAbilityDefUsable p o d &&
                    tapReady o d &&
                    (d.extraEffect?.isSome || d.modeChoices.any (·.output?.isNone)))))
          else
            let outcome0 := spellManaOutcome g spend (some prop) spent0
            let plainFlips :=
              canExtraPlainSourcesChangeOutcome g pool #[] prop.cost sources #[]
                spend (some (p, prop)) outcome0
            let nonPlainFlips :=
              g.hasUsableNonPlainManaAbility p (some prop) (includePoolSpending := includePoolSpend) &&
                manaObjs.any (fun o =>
                  (g.manaAbilityDefs o).any (fun d =>
                    !g.isPlainTapManaAbilityDef p o d &&
                      g.manaAbilityDefUsable p o d &&
                      tapReady o d &&
                      manaAbilityDefCanChangeOutcome g spend prop o d outcome0))
            !plainFlips && !nonPlainFlips
        | none =>
          !g.hasUsableNonPlainManaAbility p (some prop) (includePoolSpending := includePoolSpend) &&
            (uniquePayingSourceSet g pool prop.cost sources spend (some (p, prop))).isSome
  | _, _ => false

end Game
end Mtg.Engine
