import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.LandsAndMana

/-!
# Mana Solver Core: Vectors, Prepared Sources & Min-Cost Max-Flow (CR 106 / 107.3a)

Compact 6-mana-type (`W, U, B, R, G, C`) vectors, `PreparedManaSource`,
`ParsedManaCost`, min-cost max-flow feasibility (`canPayFromSources` and spell/
ability/Morph/Impending wrappers), and binary-searched `maxAffordableX`.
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

/-- Parsed representation of a `ManaCost` for compact 6-type min-cost max-flow,
carrying CR 609.4b any-color spending flags (`anyColor` / `wildMask`). -/
structure ParsedManaCost where
  fixedNeed : ManaVec
  /-- Distinct unordered hybrid pairs `(min a b, max a b, multiplicity)`. -/
  hybrids : Array (Nat × Nat × Nat)
  /-- Distinct twobrid colors `(colorIdx, multiplicity)`. -/
  twobrids : Array (Nat × Nat)
  genericNeed : Nat
  minUnits : Nat
  /-- Any mana (including `{C}`) may be spent as any color `0..4` (CR 609.4b). -/
  anyColor : Bool := false
  /-- Bitmask of colors `0..4` that may be spent as any color `0..4` (CR 609.4b). -/
  wildMask : Nat := 0
deriving Inhabited

def parseManaCost (cost : ManaCost) (spend : ManaSpend := {}) : ParsedManaCost := Id.run do
  let mut fixed := manaVecZero
  let mut hybs : Array (Nat × Nat × Nat) := #[]
  let mut tbs : Array (Nat × Nat) := #[]
  let mut gen : Nat := 0
  let mut minU : Nat := 0
  for s in cost.symbols do
    match s with
    | .colored c | .phyrexian c =>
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
  let wildMask : Nat :=
    if spend.spendAsAnyColor || spend.spendColorAsAny.isColorless then 0
    else Color.all.foldl (fun m c =>
      if spend.spendColorAsAny.contains c then m ||| (1 <<< manaTypeIdx (.colored c)) else m) 0
  return {
    fixedNeed := fixed, hybrids := hybs, twobrids := tbs, genericNeed := gen, minUnits := minU
    anyColor := spend.spendAsAnyColor, wildMask
  }

private structure FlowEdge where
  to : Nat
  rev : Nat
  cap : Nat
  cost : Int
deriving Inhabited

/-- Equivalence bucket of single-unit mana sources sharing `(mask, unitCost)`. -/
structure SingleBucket where
  mask : Nat
  cap : Nat
  unitCost : Int
deriving Inhabited

private def flowInf : Int := 1000000000000

/-- Compact 6-mana-type min-cost max-flow solver for single-unit source buckets
plus an initial spendable mana vector, returning `(minCost, bucketTypeFlows)`
when the full demand is satisfiable. -/
private def solveSingleUnitFlow (basePoolVec : ManaVec) (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hybrids : Array (Nat × Nat × Nat)) (genericNeed : Nat)
    (anyColor : Bool := false) (wildMask : Nat := 0) :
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
  -- CR 609.4b: wildcard mana-spending edges between Mana nodes (`W..G` = 0..4, `C` = 5).
  -- Never target node 5 (`{C}`), since colorless is not a color (CR 107.4c).
  -- Positive unit cost (1) avoids 0-cost cycles and prefers natural color when both exist.
  if anyColor then
    for t in [0:6] do
      for dst in [0:5] do
        if t != dst then
          let (_, es', ad') := addEdge (manaBase + t) (manaBase + dst) totalNeed 1 edges adj
          edges := es'; adj := ad'
  else if wildMask != 0 then
    for src in [0:5] do
      if ((wildMask >>> src) &&& 1) == 1 then
        for dst in [0:5] do
          if src != dst then
            let (_, es', ad') := addEdge (manaBase + src) (manaBase + dst) totalNeed 1 edges adj
            edges := es'; adj := ad'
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
partial def solveFlowForParsedCost (basePoolVec : ManaVec)
    (buckets : Array SingleBucket) (pc : ParsedManaCost)
    (findMinCost : Bool := false) : Option (Int × Array (Array Nat)) :=
  if pc.twobrids.isEmpty then
    solveSingleUnitFlow basePoolVec buckets pc.fixedNeed pc.hybrids pc.genericNeed
      (anyColor := pc.anyColor) (wildMask := pc.wildMask)
  else
    let maxSupply := manaVecTotal basePoolVec + buckets.foldl (fun acc b => acc + b.cap) 0
    let hybTotal := pc.hybrids.foldl (fun acc (_, _, c) => acc + c) 0
    let rec go (idx : Nat) (curFixed : ManaVec) (curGen : Nat)
        (best? : Option (Int × Array (Array Nat))) :
        Option (Int × Array (Array Nat)) :=
      if !findMinCost && best?.isSome then best?
      else if idx ≥ pc.twobrids.size then
        match solveSingleUnitFlow basePoolVec buckets curFixed pc.hybrids curGen
            (anyColor := pc.anyColor) (wildMask := pc.wildMask) with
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
partial def foldMultisetVecs {α : Type} (vecs : Array ManaVec) (total : Nat)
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
partial def canPayPrepared (poolVec : ManaVec) (sources : Array PreparedManaSource)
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
    let pc := parseManaCost cost spend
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
    g.withSpendAsAnyColor p
      { spell := true, fromHand := fromHand
        castFromZone := some originZone
        supertypes := g.supertypes spellObj
        types := g.types spellObj
        subtypes := g.subtypes spellObj
        isCommander := spellObj.isCommander } none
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
    g.withSpendAsAnyColor p
      (if isTurnFaceUp then {}
       else ManaSpend.forAbility (g.types o) (g.supertypes o) (g.subtypes o) (equip := ab.isEquip) (powerUp := ab.isPowerUp))
      (forSource? := if isTurnFaceUp then none else some o.id)
  let sources :=
    ((g.manaSources p).filter (fun (src, _) => !excludeIds.contains src.id)).toList
  g.canPayFromSources (g.player p).manaPool cost sources spend (prop? := prop?)

/-- Shared Morph face-down cast legality check (CR 702.37a,c / 708.2) parameterized
by the caller's cost-affordability predicate `canPay morphObj perm?`. -/
def canCastMorphFaceDownWith (g : Game) (p : PlayerId) (o : GameObject)
    (canPay : GameObject → Option PlayPermission → Bool) : Bool :=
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
    if o.zone == .exile then
      let perms := g.playPermissionsFor p o
      let cleanPerms :=
        perms.filter fun pm =>
          pm.isCleanAlt &&
            (pm.ignoreTiming || g.timingAllowsCast p morphSpellFace (card? := some o))
      let nullPerm : Option PlayPermission :=
        if g.mayCastExiledBySource p o then some { player := p, anyMana := true } else none
      cleanPerms.any (fun pm => canPay morphObj (some pm)) ||
        ((perms.isEmpty || g.mayCastExiledBySource p o) &&
          g.timingAllowsCast p morphSpellFace (card? := some o) && canPay morphObj nullPerm)
    else
      canPay morphObj none

/-- Whether `p` can legally propose and afford casting `o` face down via Morph `{3}`
(CR 702.37a,c / 708.2), accounting for `CastSpell`'s `prepareSource` precedence. -/
def canCastAndPayMorphFaceDown (g : Game) (p : PlayerId) (o : GameObject)
    (excludeIds : Array ObjectId := #[]) : Bool :=
  g.canCastMorphFaceDownWith p o fun morphObj perm? =>
    let cost :=
      g.playManaCost morphObj morphSpellFace
        (origPerm := perm?) (flashback := some false)
        (explicitAltCost := true) (useImplicitPermissions := false)
    g.canPaySpellCostFromSources p morphObj cost
      (fromHand := o.zone == .hand p) (excludeIds := excludeIds)

/-- Shared Impending alternative-cost cast legality check (CR 118.9a / 601.1a /
702.176a) parameterized by the caller's cost-affordability predicate
`canPay casterObj impFace perm?`. -/
def canCastImpendingWith (g : Game) (p : PlayerId) (o : GameObject)
    (canPay : GameObject → CardDef → Option PlayPermission → Bool) : Bool :=
  let bc := g.baseCard o
  let kwFace := { bc with keywords := g.currentKeywords o }
  match kwFace.impending with
  | some (_, alt) =>
    let fromGraveyard := o.zone == .graveyard o.owner
    let gyBlocksImpending := fromGraveyard && !g.controlsStaticPlayFromZone p o .graveyard
    let preparedBlocksImpending :=
      o.zone == .exile &&
        ((g.playPermissionFor? p o (face? := some bc)).bind (·.prepareSource)).isSome
    !gyBlocksImpending && !preparedBlocksImpending && g.canCastFrontFace p o &&
      let casterObj := { o with controller := some p }
      let impFace := { bc with manaCost := alt }
      let perms := g.playPermissionsFor p o
      let hasNullSummoner := o.zone == .exile && g.mayCastExiledBySource p o
      if perms.isEmpty && !hasNullSummoner then
        g.timingAllowsCast p impFace (card? := some o) && canPay casterObj impFace none
      else
        let cleanPerms :=
          perms.filter fun pm =>
            pm.isCleanAlt &&
              (pm.ignoreTiming || g.timingAllowsCast p impFace (card? := some o))
        let nullPerm : Option PlayPermission :=
          if hasNullSummoner then some { player := p, anyMana := true } else none
        cleanPerms.any (fun pm => canPay casterObj impFace (some pm)) ||
          (hasNullSummoner && g.timingAllowsCast p impFace (card? := some o) &&
            canPay casterObj impFace nullPerm)
  | none => false

/-- Whether `p` can legally propose and afford casting `o` via its Impending
alternative cost (CR 118.9a / 601.1a / 702.176a), accounting for `prepareSource`
and Flashback precedence in `CastSpell`. -/
def canCastAndPayImpending (g : Game) (p : PlayerId) (o : GameObject)
    (excludeIds : Array ObjectId := #[]) : Bool :=
  g.canCastImpendingWith p o fun casterObj impFace perm? =>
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
  let spend := g.withSpendAsAnyColor p spend (forSource? := prop?.bind (·.sourceId))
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
    let pc := parseManaCost cx spend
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

end Game
end Mtg.Engine
