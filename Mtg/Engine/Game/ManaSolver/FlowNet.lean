import Mtg.Engine.Mana

/-!
# Pure Min-Cost Max-Flow Mana Solver Core (`Game.ManaSolver.FlowNet`)

Zero-`Game`-dependency (`Mtg.Engine.Mana`-only) 6-mana-type (`W, U, B, R, G, C`)
vectors with explicit `ManaVec.Valid` contracts, `ParsedManaCost`, bounds-proven
min-cost max-flow network construction and solving (`buildSingleUnitFlowNet`,
`solveSingleUnitFlow`, `solveFlowForParsedCost`), multiset enumeration
(`foldMultisetVecs`), suffix sums (`buildSuffixSums`), and pure binary-search
drivers (`bracketMaxTrue`, `bsearchMaxTrue`, `maxAffordableXSearch`).

Compiled in its own `-O0` precompiled `dynlib` (`Mtg.Engine.ManaFlow`) directly
above `Mtg.Engine.CardModel`, removing the pure flow core from the late
`Mtg.Engine.Game` critical path and letting `Proofs.ManaSolverFlow*` elaborate
in parallel with `GameCore`, `OracleParser`, `Catalog`, `GameReplay`, and
`Mtg.Engine.Game`.
-/

namespace Mtg.Engine
namespace Game

/-! ### Compact 6-Mana-Type Vectors -/

/-- Six-element spendable mana count vector indexed `[W, U, B, R, G, C]`. -/
abbrev ManaVec := Array Nat

/-- Representation invariant for a 6-mana-type vector `[W, U, B, R, G, C]`. -/
def ManaVec.Valid (v : ManaVec) : Prop :=
  v.size = 6

@[inline] def manaTypeIdx : ManaType → Nat
  | .colored .white => 0
  | .colored .blue => 1
  | .colored .black => 2
  | .colored .red => 3
  | .colored .green => 4
  | .colorless => 5

theorem manaTypeIdx_lt_six (t : ManaType) : manaTypeIdx t < 6 := by
  cases t with
  | colored c => cases c <;> decide
  | colorless => decide

@[inline] def idxManaType : Nat → ManaType
  | 0 => .colored .white
  | 1 => .colored .blue
  | 2 => .colored .black
  | 3 => .colored .red
  | 4 => .colored .green
  | _ => .colorless

theorem idxManaType_manaTypeIdx (t : ManaType) : idxManaType (manaTypeIdx t) = t := by
  cases t with
  | colored c => cases c <;> rfl
  | colorless => rfl

@[inline] def manaVecZero : ManaVec := #[0, 0, 0, 0, 0, 0]

theorem manaVecZero_valid : manaVecZero.Valid := rfl

@[inline] def manaVecAddAt (v : ManaVec) (hv : v.Valid) (i : Nat) (hi : i < 6)
    (delta : Nat) : ManaVec :=
  let hi' : i < v.size := by rw [hv]; exact hi
  v.set i (v[i]'hi' + delta) hi'

theorem manaVecAddAt_valid (v : ManaVec) (hv : v.Valid) (i : Nat) (hi : i < 6)
    (delta : Nat) : (manaVecAddAt v hv i hi delta).Valid := by
  simpa [ManaVec.Valid, manaVecAddAt] using hv

@[inline] def manaVecTotal (v : ManaVec) (hv : v.Valid) : Nat :=
  v[0]'(by rw [hv]; decide) + v[1]'(by rw [hv]; decide) + v[2]'(by rw [hv]; decide) +
  v[3]'(by rw [hv]; decide) + v[4]'(by rw [hv]; decide) + v[5]'(by rw [hv]; decide)

def manaVecAdd (a b : ManaVec) (ha : a.Valid) (hb : b.Valid) : ManaVec :=
  #[a[0]'(by rw [ha]; decide) + b[0]'(by rw [hb]; decide),
    a[1]'(by rw [ha]; decide) + b[1]'(by rw [hb]; decide),
    a[2]'(by rw [ha]; decide) + b[2]'(by rw [hb]; decide),
    a[3]'(by rw [ha]; decide) + b[3]'(by rw [hb]; decide),
    a[4]'(by rw [ha]; decide) + b[4]'(by rw [hb]; decide),
    a[5]'(by rw [ha]; decide) + b[5]'(by rw [hb]; decide)]

theorem manaVecAdd_valid (a b : ManaVec) (ha : a.Valid) (hb : b.Valid) :
    (manaVecAdd a b ha hb).Valid := rfl

def manaVecAddScaled (a b : ManaVec) (ha : a.Valid) (hb : b.Valid) (k : Nat) : ManaVec :=
  #[a[0]'(by rw [ha]; decide) + b[0]'(by rw [hb]; decide) * k,
    a[1]'(by rw [ha]; decide) + b[1]'(by rw [hb]; decide) * k,
    a[2]'(by rw [ha]; decide) + b[2]'(by rw [hb]; decide) * k,
    a[3]'(by rw [ha]; decide) + b[3]'(by rw [hb]; decide) * k,
    a[4]'(by rw [ha]; decide) + b[4]'(by rw [hb]; decide) * k,
    a[5]'(by rw [ha]; decide) + b[5]'(by rw [hb]; decide) * k]

theorem manaVecAddScaled_valid (a b : ManaVec) (ha : a.Valid) (hb : b.Valid) (k : Nat) :
    (manaVecAddScaled a b ha hb k).Valid := rfl

def manaVecGe (a b : ManaVec) (ha : a.Valid) (hb : b.Valid) : Bool :=
  a[0]'(by rw [ha]; decide) ≥ b[0]'(by rw [hb]; decide) &&
  a[1]'(by rw [ha]; decide) ≥ b[1]'(by rw [hb]; decide) &&
  a[2]'(by rw [ha]; decide) ≥ b[2]'(by rw [hb]; decide) &&
  a[3]'(by rw [ha]; decide) ≥ b[3]'(by rw [hb]; decide) &&
  a[4]'(by rw [ha]; decide) ≥ b[4]'(by rw [hb]; decide) &&
  a[5]'(by rw [ha]; decide) ≥ b[5]'(by rw [hb]; decide)

def manaVecSingleIdx? (v : ManaVec) (hv : v.Valid) : Option Nat :=
  if manaVecTotal v hv != 1 then none
  else if v[0]'(by rw [hv]; decide) == 1 then some 0
  else if v[1]'(by rw [hv]; decide) == 1 then some 1
  else if v[2]'(by rw [hv]; decide) == 1 then some 2
  else if v[3]'(by rw [hv]; decide) == 1 then some 3
  else if v[4]'(by rw [hv]; decide) == 1 then some 4
  else some 5

theorem manaVecSingleIdx?_lt_six (v : ManaVec) (hv : v.Valid) (i : Nat)
    (h : manaVecSingleIdx? v hv = some i) : i < 6 := by
  unfold manaVecSingleIdx? at h
  split at h
  · cases h
  · split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · split at h
          · cases h; decide
          · split at h
            · cases h; decide
            · cases h; decide

def addManaTypesToVec (ts : Array ManaType) (idx : Nat) (v : ManaVec) (hv : v.Valid) :
    ManaVec :=
  if h : idx < ts.size then
    let i := manaTypeIdx (ts[idx]'h)
    let v' := manaVecAddAt v hv i (manaTypeIdx_lt_six _) 1
    addManaTypesToVec ts (idx + 1) v' (manaVecAddAt_valid v hv i (manaTypeIdx_lt_six _) 1)
  else v
termination_by ts.size - idx

theorem addManaTypesToVec_valid (ts : Array ManaType) (idx : Nat)
    (v : ManaVec) (hv : v.Valid) : (addManaTypesToVec ts idx v hv).Valid := by
  unfold addManaTypesToVec
  split
  · exact addManaTypesToVec_valid ts (idx + 1) _ _
  · exact hv
termination_by ts.size - idx

def addSpendableUnitsToVec (us : Array ManaUnit) (spend : ManaSpend) (idx : Nat)
    (v : ManaVec) (hv : v.Valid) : ManaVec :=
  if h : idx < us.size then
    let u := us[idx]'h
    if (u.spendPriorityTier spend).isSome then
      let i := manaTypeIdx u.mana
      let v' := manaVecAddAt v hv i (manaTypeIdx_lt_six _) 1
      addSpendableUnitsToVec us spend (idx + 1) v' (manaVecAddAt_valid v hv i (manaTypeIdx_lt_six _) 1)
    else
      addSpendableUnitsToVec us spend (idx + 1) v hv
  else v
termination_by us.size - idx

theorem addSpendableUnitsToVec_valid (us : Array ManaUnit) (spend : ManaSpend) (idx : Nat)
    (v : ManaVec) (hv : v.Valid) : (addSpendableUnitsToVec us spend idx v hv).Valid := by
  unfold addSpendableUnitsToVec
  split
  · dsimp only
    split
    · exact addSpendableUnitsToVec_valid us spend (idx + 1) _ _
    · exact addSpendableUnitsToVec_valid us spend (idx + 1) v hv
  · exact hv
termination_by us.size - idx

/-- Spendable mana count vector already in `pool` under `spend`. -/
def _root_.Mtg.Engine.ManaPool.spendableVec (pool : ManaPool) (spend : ManaSpend) : ManaVec :=
  addSpendableUnitsToVec pool.units spend 0 manaVecZero manaVecZero_valid

theorem _root_.Mtg.Engine.ManaPool.spendableVec_valid (pool : ManaPool) (spend : ManaSpend) :
    (pool.spendableVec spend).Valid :=
  addSpendableUnitsToVec_valid _ _ _ _ _

/-! ### Parsed Mana Costs -/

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

/-- Representation invariant for a `ParsedManaCost`. -/
def ParsedManaCost.Valid (pc : ParsedManaCost) : Prop :=
  pc.fixedNeed.Valid ∧
  (∀ h ∈ pc.hybrids, h.1 < 6 ∧ h.2.1 < 6) ∧
  (∀ tb ∈ pc.twobrids, tb.1 < 6)

private def parseManaCostLoop (syms : Array ManaSymbol) (idx : Nat)
    (fixed : ManaVec) (hfixed : fixed.Valid)
    (hybs : Array (Nat × Nat × Nat)) (tbs : Array (Nat × Nat))
    (gen minU : Nat) (anyType : Bool := false) :
    ManaVec × Array (Nat × Nat × Nat) × Array (Nat × Nat) × Nat × Nat :=
  if h : idx < syms.size then
    match syms[idx]'h with
    | .colored c | .phyrexian c =>
      let i := manaTypeIdx (.colored c)
      let fixed' := manaVecAddAt fixed hfixed i (manaTypeIdx_lt_six _) 1
      parseManaCostLoop syms (idx + 1) fixed' (manaVecAddAt_valid fixed hfixed i (manaTypeIdx_lt_six _) 1)
        hybs tbs gen (minU + 1) anyType
    | .colorless | .phyrexianColorless =>
      let i := if anyType then 0 else 5
      have hi : i < 6 := by dsimp [i]; split <;> decide
      let fixed' := manaVecAddAt fixed hfixed i hi 1
      parseManaCostLoop syms (idx + 1) fixed' (manaVecAddAt_valid fixed hfixed i hi 1)
        hybs tbs gen (minU + 1) anyType
    | .hybrid a b | .hybridPhyrexian a b =>
      let ia := manaTypeIdx (.colored a)
      let ib := manaTypeIdx (.colored b)
      let lo := min ia ib
      let hi := max ia ib
      let hybs' :=
        match hfind : hybs.findIdx? (fun (x, y, _) => x == lo && y == hi) with
        | some j =>
          have hj : j < hybs.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
          let (_, _, cnt) := hybs[j]'hj
          hybs.set j (lo, hi, cnt + 1) hj
        | none => hybs.push (lo, hi, 1)
      parseManaCostLoop syms (idx + 1) fixed hfixed hybs' tbs gen (minU + 1) anyType
    | .colorlessHybrid c =>
      let ia := manaTypeIdx (.colored c)
      let lo := ia
      let hi := 5
      let hybs' :=
        match hfind : hybs.findIdx? (fun (x, y, _) => x == lo && y == hi) with
        | some j =>
          have hj : j < hybs.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
          let (_, _, cnt) := hybs[j]'hj
          hybs.set j (lo, hi, cnt + 1) hj
        | none => hybs.push (lo, hi, 1)
      parseManaCostLoop syms (idx + 1) fixed hfixed hybs' tbs gen (minU + 1) anyType
    | .twobrid c =>
      let ic := manaTypeIdx (.colored c)
      let tbs' :=
        match hfind : tbs.findIdx? (fun (x, _) => x == ic) with
        | some j =>
          have hj : j < tbs.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
          let (_, cnt) := tbs[j]'hj
          tbs.set j (ic, cnt + 1) hj
        | none => tbs.push (ic, 1)
      parseManaCostLoop syms (idx + 1) fixed hfixed hybs tbs' gen (minU + 1) anyType
    | .generic n =>
      parseManaCostLoop syms (idx + 1) fixed hfixed hybs tbs (gen + n) (minU + n) anyType
    | .snow | .legendary =>
      parseManaCostLoop syms (idx + 1) fixed hfixed hybs tbs (gen + 1) (minU + 1) anyType
    | .x | .landDrop =>
      parseManaCostLoop syms (idx + 1) fixed hfixed hybs tbs gen minU anyType
  else (fixed, hybs, tbs, gen, minU)
termination_by syms.size - idx

private theorem parseManaCostLoop_valid (syms : Array ManaSymbol) (idx : Nat)
    (fixed : ManaVec) (hfixed : fixed.Valid)
    (hybs : Array (Nat × Nat × Nat)) (tbs : Array (Nat × Nat))
    (gen minU : Nat) (anyType : Bool)
    (hhybs : ∀ h ∈ hybs, h.1 < 6 ∧ h.2.1 < 6)
    (htbs : ∀ tb ∈ tbs, tb.1 < 6) :
    let res := parseManaCostLoop syms idx fixed hfixed hybs tbs gen minU anyType
    res.1.Valid ∧
    (∀ h ∈ res.2.1, h.1 < 6 ∧ h.2.1 < 6) ∧
    (∀ tb ∈ res.2.2.1, tb.1 < 6) := by
  unfold parseManaCostLoop
  split
  · rename_i h
    dsimp only
    cases syms[idx]'h with
    | colored c => exact parseManaCostLoop_valid syms (idx + 1) _ _ hybs tbs gen (minU + 1) anyType hhybs htbs
    | phyrexian c => exact parseManaCostLoop_valid syms (idx + 1) _ _ hybs tbs gen (minU + 1) anyType hhybs htbs
    | colorless => exact parseManaCostLoop_valid syms (idx + 1) _ _ hybs tbs gen (minU + 1) anyType hhybs htbs
    | phyrexianColorless => exact parseManaCostLoop_valid syms (idx + 1) _ _ hybs tbs gen (minU + 1) anyType hhybs htbs
    | hybrid a b | hybridPhyrexian a b =>
      apply parseManaCostLoop_valid syms (idx + 1) fixed hfixed _ tbs gen (minU + 1) anyType _ htbs
      intro hmem hm
      have ha : manaTypeIdx (.colored a) < 6 := manaTypeIdx_lt_six _
      have hb : manaTypeIdx (.colored b) < 6 := manaTypeIdx_lt_six _
      have hpair : min (manaTypeIdx (.colored a)) (manaTypeIdx (.colored b)) < 6 ∧
          max (manaTypeIdx (.colored a)) (manaTypeIdx (.colored b)) < 6 :=
        ⟨Nat.lt_of_le_of_lt (Nat.min_le_left _ _) ha, Nat.max_lt.mpr ⟨ha, hb⟩⟩
      split at hm
      · rcases Array.mem_or_eq_of_mem_set hm with h1 | rfl
        · exact hhybs hmem h1
        · exact hpair
      · rcases Array.mem_push.mp hm with h1 | rfl
        · exact hhybs hmem h1
        · exact hpair
    | colorlessHybrid c =>
      apply parseManaCostLoop_valid syms (idx + 1) fixed hfixed _ tbs gen (minU + 1) anyType _ htbs
      intro hmem hm
      have ha : manaTypeIdx (.colored c) < 6 := manaTypeIdx_lt_six _
      have hpair : manaTypeIdx (.colored c) < 6 ∧ (5 : Nat) < 6 := ⟨ha, by decide⟩
      split at hm
      · rcases Array.mem_or_eq_of_mem_set hm with h1 | rfl
        · exact hhybs hmem h1
        · exact hpair
      · rcases Array.mem_push.mp hm with h1 | rfl
        · exact hhybs hmem h1
        · exact hpair
    | twobrid c =>
      apply parseManaCostLoop_valid syms (idx + 1) fixed hfixed hybs _ gen (minU + 1) anyType hhybs _
      intro tb htb
      have hc : manaTypeIdx (.colored c) < 6 := manaTypeIdx_lt_six _
      split at htb
      · rcases Array.mem_or_eq_of_mem_set htb with h1 | rfl
        · exact htbs tb h1
        · exact hc
      · rcases Array.mem_push.mp htb with h1 | rfl
        · exact htbs tb h1
        · exact hc
    | generic n => exact parseManaCostLoop_valid syms (idx + 1) fixed hfixed hybs tbs (gen + n) (minU + n) anyType hhybs htbs
    | snow => exact parseManaCostLoop_valid syms (idx + 1) fixed hfixed hybs tbs (gen + 1) (minU + 1) anyType hhybs htbs
    | legendary => exact parseManaCostLoop_valid syms (idx + 1) fixed hfixed hybs tbs (gen + 1) (minU + 1) anyType hhybs htbs
    | x => exact parseManaCostLoop_valid syms (idx + 1) fixed hfixed hybs tbs gen minU anyType hhybs htbs
    | landDrop => exact parseManaCostLoop_valid syms (idx + 1) fixed hfixed hybs tbs gen minU anyType hhybs htbs
  · exact ⟨hfixed, hhybs, htbs⟩
termination_by syms.size - idx

def parseManaCost (cost : ManaCost) (spend : ManaSpend := {}) : ParsedManaCost :=
  let res := parseManaCostLoop cost.symbols 0 manaVecZero manaVecZero_valid #[] #[] 0 0 spend.spendAsAnyType
  let anyTypeOrColor := spend.spendAsAnyType || spend.spendAsAnyColor
  let wildMask : Nat :=
    if anyTypeOrColor || spend.spendColorAsAny.isColorless then 0
    else Color.all.foldl (fun m c =>
      if spend.spendColorAsAny.contains c then m ||| (1 <<< manaTypeIdx (.colored c)) else m) 0
  { fixedNeed := res.1, hybrids := res.2.1, twobrids := res.2.2.1,
    genericNeed := res.2.2.2.1, minUnits := res.2.2.2.2
    anyColor := anyTypeOrColor, wildMask }

theorem parseManaCost_valid (cost : ManaCost) (spend : ManaSpend := {}) :
    (parseManaCost cost spend).Valid :=
  parseManaCostLoop_valid cost.symbols 0 manaVecZero manaVecZero_valid #[] #[] 0 0 spend.spendAsAnyType
    (fun _ h => by simp at h) (fun _ h => by simp at h)

/-! ### Min-Cost Max-Flow Core (`solveSingleUnitFlow`) -/

/-- Directed residual edge in the 6-mana-type min-cost max-flow network. -/
structure FlowEdge where
  src : Nat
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

/-- Residual flow network (`edges` paired forward/reverse + adjacency index lists). -/
structure FlowNet where
  numNodes : Nat
  edges : Array FlowEdge
  adj : Array (Array Nat)
deriving Inhabited

/-- Graph-index invariant for `FlowNet` discharging all residual-graph indexing. -/
def FlowNet.Valid (net : FlowNet) : Prop :=
  net.adj.size = net.numNodes ∧
  (∀ i (hi : i < net.edges.size),
    (net.edges[i]'hi).src < net.numNodes ∧
    (net.edges[i]'hi).to < net.numNodes ∧
    (net.edges[i]'hi).rev < net.edges.size) ∧
  (∀ u (hu : u < net.adj.size), ∀ eIdx ∈ net.adj[u]'hu,
    ∃ (he : eIdx < net.edges.size), (net.edges[eIdx]'he).src = u)

def FlowNet.empty (numNodes : Nat) : FlowNet :=
  { numNodes, edges := #[], adj := Array.replicate numNodes #[] }

theorem FlowNet.empty_valid (numNodes : Nat) : (FlowNet.empty numNodes).Valid := by
  refine ⟨by simp [FlowNet.empty], fun i hi => by simp [FlowNet.empty] at hi, fun u hu eIdx he => ?_⟩
  simp [FlowNet.empty] at he

def FlowNet.addEdge (net : FlowNet) (u v cap : Nat) (cost : Int)
    (hvalid : net.Valid) (hu : u < net.numNodes) (hv : v < net.numNodes) :
    Nat × FlowNet :=
  let fwdIdx := net.edges.size
  let revIdx := fwdIdx + 1
  let edges' := (net.edges.push { src := u, to := v, rev := revIdx, cap, cost }).push
    { src := v, to := u, rev := fwdIdx, cap := 0, cost := -cost }
  have huAdj : u < net.adj.size := hvalid.1.symm ▸ hu
  let adj1 := net.adj.set u ((net.adj[u]'huAdj).push fwdIdx) huAdj
  have hvAdj : v < adj1.size := by simp [adj1, hvalid.1, hv]
  let adj2 := adj1.set v ((adj1[v]'hvAdj).push revIdx) hvAdj
  (fwdIdx, { numNodes := net.numNodes, edges := edges', adj := adj2 })

theorem FlowNet.addEdge_numNodes (net : FlowNet) (u v cap : Nat) (cost : Int)
    (hvalid : net.Valid) (hu : u < net.numNodes) (hv : v < net.numNodes) :
    (net.addEdge u v cap cost hvalid hu hv).2.numNodes = net.numNodes := rfl

theorem FlowNet.addEdge_idx (net : FlowNet) (u v cap : Nat) (cost : Int)
    (hvalid : net.Valid) (hu : u < net.numNodes) (hv : v < net.numNodes) :
    (net.addEdge u v cap cost hvalid hu hv).1 = net.edges.size := rfl

theorem FlowNet.addEdge_edges_size (net : FlowNet) (u v cap : Nat) (cost : Int)
    (hvalid : net.Valid) (hu : u < net.numNodes) (hv : v < net.numNodes) :
    (net.addEdge u v cap cost hvalid hu hv).2.edges.size = net.edges.size + 2 := by
  simp [FlowNet.addEdge]

theorem FlowNet.addEdge_valid (net : FlowNet) (u v cap : Nat) (cost : Int)
    (hvalid : net.Valid) (hu : u < net.numNodes) (hv : v < net.numNodes) :
    (net.addEdge u v cap cost hvalid hu hv).2.Valid := by
  unfold FlowNet.addEdge FlowNet.Valid
  dsimp only
  let fwdEdge : FlowEdge := { src := u, to := v, rev := net.edges.size + 1, cap, cost }
  let revEdge : FlowEdge := { src := v, to := u, rev := net.edges.size, cap := 0, cost := -cost }
  let edges1 := net.edges.push fwdEdge
  let edges2 := edges1.push revEdge
  have hsz1 : edges1.size = net.edges.size + 1 := Array.size_push ..
  have hsz2 : edges2.size = net.edges.size + 2 := by rw [Array.size_push, hsz1]
  have hgetOld : ∀ (i : Nat) (hi : i < net.edges.size),
      edges2[i]'(by omega) = net.edges[i]'hi := by
    intro i hi
    rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hi]
  have hgetFwd : edges2[net.edges.size]'(by omega) = fwdEdge := by
    rw [Array.getElem_push_lt (by omega), Array.getElem_push_eq]
  have hgetRev : edges2[net.edges.size + 1]'(by omega) = revEdge := by
    have hEq : edges2[edges1.size]'(by omega) = revEdge := Array.getElem_push_eq
    simpa [hsz1] using hEq
  have huAdj : u < net.adj.size := hvalid.1.symm ▸ hu
  let adj1 := net.adj.set u ((net.adj[u]'huAdj).push net.edges.size) huAdj
  have hvAdj : v < adj1.size := by simp [adj1, hvalid.1, hv]
  let adj2 := adj1.set v ((adj1[v]'hvAdj).push (net.edges.size + 1)) hvAdj
  change adj2.size = net.numNodes ∧
    (∀ i (hi : i < edges2.size),
      (edges2[i]'hi).src < net.numNodes ∧ (edges2[i]'hi).to < net.numNodes ∧ (edges2[i]'hi).rev < edges2.size) ∧
    (∀ w (hw : w < adj2.size),
      ∀ eIdx ∈ adj2[w]'hw,
      ∃ (he : eIdx < edges2.size), (edges2[eIdx]'he).src = w)
  refine ⟨by simp [adj2, adj1, hvalid.1], ?_, ?_⟩
  · intro i hi
    by_cases h1 : i < net.edges.size
    · rw [hgetOld i h1]
      have hOld := hvalid.2.1 i h1
      exact ⟨hOld.1, hOld.2.1, by omega⟩
    · by_cases h2 : i = net.edges.size
      · subst h2
        rw [hgetFwd]
        exact ⟨hu, hv, by dsimp [fwdEdge]; omega⟩
      · have h3 : i = net.edges.size + 1 := by omega
        subst h3
        rw [hgetRev]
        exact ⟨hv, hu, by dsimp [revEdge]; omega⟩
  · intro w hw eIdx he
    have hwNet : w < net.adj.size := by simp [adj2, adj1] at hw; exact hw
    by_cases hwv : w = v
    · simp only [adj2, Array.getElem_set, hwv, ↓reduceIte] at he
      rcases Array.mem_push.mp he with he1 | rfl
      · by_cases hvu : v = u
        · simp only [adj1, Array.getElem_set, hvu, ↓reduceIte] at he1
          rcases Array.mem_push.mp he1 with he0 | rfl
          · obtain ⟨helt, hsrc⟩ := hvalid.2.2 u huAdj eIdx he0
            exact ⟨by omega, by rw [hgetOld eIdx helt, hsrc, hwv, hvu]⟩
          · exact ⟨by omega, by rw [hgetFwd]; exact (hwv.trans hvu).symm⟩
        · simp only [adj1, Array.getElem_set, Ne.symm hvu, ↓reduceIte] at he1
          obtain ⟨helt, hsrc⟩ := hvalid.2.2 v (hvalid.1.symm ▸ hv) eIdx he1
          exact ⟨by omega, by rw [hgetOld eIdx helt, hsrc, hwv]⟩
      · exact ⟨by omega, by rw [hgetRev]; exact hwv.symm⟩
    · simp only [adj2, Array.getElem_set, Ne.symm hwv, ↓reduceIte] at he
      by_cases hwu : w = u
      · simp only [adj1, Array.getElem_set, hwu, ↓reduceIte] at he
        rcases Array.mem_push.mp he with he0 | rfl
        · obtain ⟨helt, hsrc⟩ := hvalid.2.2 u huAdj eIdx he0
          exact ⟨by omega, by rw [hgetOld eIdx helt, hsrc, hwu]⟩
        · exact ⟨by omega, by rw [hgetFwd]; exact hwu.symm⟩
      · simp only [adj1, Array.getElem_set, Ne.symm hwu, ↓reduceIte] at he
        obtain ⟨helt, hsrc⟩ := hvalid.2.2 w hwNet eIdx he
        exact ⟨by omega, by rw [hgetOld eIdx helt]; exact hsrc⟩

/-- Bellman-Ford shortest-path state over a `FlowNet`. -/
structure BfState where
  dist : Array Int
  parentNode : Array Nat
  parentEdge : Array Nat
  changed : Bool
deriving Inhabited

/-- Bounds & parent-edge consistency invariant for `BfState`. -/
def BfState.Valid (net : FlowNet) (st : BfState) : Prop :=
  st.dist.size = net.numNodes ∧
  st.parentNode.size = net.numNodes ∧
  st.parentEdge.size = net.numNodes ∧
  (∀ v (hv : v < st.parentNode.size) (hvpe : v < st.parentEdge.size),
    st.parentNode[v]'hv < net.numNodes →
    ∃ (he : st.parentEdge[v]'hvpe < net.edges.size),
      (net.edges[st.parentEdge[v]'hvpe]'he).src = st.parentNode[v]'hv ∧
      (net.edges[st.parentEdge[v]'hvpe]'he).to = v ∧
      0 < (net.edges[st.parentEdge[v]'hvpe]'he).cap)

def flowInf : Int := 1000000000000

def bfInit (net : FlowNet) (hsrc : 0 < net.numNodes) : BfState :=
  let dist0 := Array.replicate net.numNodes flowInf
  have h0 : 0 < dist0.size := by simp [dist0, hsrc]
  { dist := dist0.set 0 0 h0
    parentNode := Array.replicate net.numNodes net.numNodes
    parentEdge := Array.replicate net.numNodes 0
    changed := false }

theorem bfInit_valid (net : FlowNet) (hsrc : 0 < net.numNodes) :
    (bfInit net hsrc).Valid net := by
  refine ⟨by simp [bfInit], by simp [bfInit], by simp [bfInit], fun v hv _ hlt => ?_⟩
  simp [bfInit] at hlt

private def bfRelaxUpdate (st : BfState) (u to eIdx : Nat) (nd : Int)
    (htoDist : to < st.dist.size) (htoPN : to < st.parentNode.size)
    (htoPE : to < st.parentEdge.size) : BfState :=
  { dist := st.dist.set to nd htoDist
    parentNode := st.parentNode.set to u htoPN
    parentEdge := st.parentEdge.set to eIdx htoPE
    changed := true }

private theorem bfRelaxUpdate_valid (net : FlowNet) (st : BfState) (hst : st.Valid net)
    (u to eIdx : Nat) (nd : Int)
    (htoDist : to < st.dist.size) (htoPN : to < st.parentNode.size)
    (htoPE : to < st.parentEdge.size)
    (he : eIdx < net.edges.size)
    (hsrc : (net.edges[eIdx]'he).src = u) (hto : (net.edges[eIdx]'he).to = to)
    (hcap : 0 < (net.edges[eIdx]'he).cap) :
    (bfRelaxUpdate st u to eIdx nd htoDist htoPN htoPE).Valid net := by
  refine ⟨by simp [bfRelaxUpdate, hst.1], by simp [bfRelaxUpdate, hst.2.1],
    by simp [bfRelaxUpdate, hst.2.2.1], ?_⟩
  intro v hv hvpe hlt
  by_cases hve : v = to
  · subst hve
    simp only [bfRelaxUpdate, Array.getElem_set_self] at hlt ⊢
    exact ⟨he, hsrc, hto, hcap⟩
  · have hvPN : v < st.parentNode.size := by simpa [bfRelaxUpdate] using hv
    have hvPE : v < st.parentEdge.size := by simpa [bfRelaxUpdate] using hvpe
    simp only [bfRelaxUpdate, Array.getElem_set, Ne.symm hve, ↓reduceIte] at hlt ⊢
    exact hst.2.2.2 v hvPN hvPE hlt

def bfRelaxAdj (net : FlowNet) (hnet : net.Valid) (u : Nat) (hu : u < net.numNodes)
    (du : Int) (idx : Nat) (st : BfState) (hst : st.Valid net) : BfState :=
  have huAdj : u < net.adj.size := hnet.1.symm ▸ hu
  let adjU := net.adj[u]'huAdj
  if hi : idx < adjU.size then
    let eIdx := adjU[idx]'hi
    have heSpec := hnet.2.2 u huAdj eIdx (Array.getElem_mem hi)
    have he : eIdx < net.edges.size := heSpec.1
    let e := net.edges[eIdx]'he
    if hcap : e.cap > 0 then
      let nd := du + e.cost
      have hto : e.to < net.numNodes := (hnet.2.1 eIdx he).2.1
      have htoDist : e.to < st.dist.size := hst.1.symm ▸ hto
      if nd < st.dist[e.to]'htoDist then
        have htoPN : e.to < st.parentNode.size := hst.2.1.symm ▸ hto
        have htoPE : e.to < st.parentEdge.size := hst.2.2.1.symm ▸ hto
        let st' := bfRelaxUpdate st u e.to eIdx nd htoDist htoPN htoPE
        have hst' : st'.Valid net :=
          bfRelaxUpdate_valid net st hst u e.to eIdx nd htoDist htoPN htoPE he heSpec.2 rfl hcap
        bfRelaxAdj net hnet u hu du (idx + 1) st' hst'
      else
        bfRelaxAdj net hnet u hu du (idx + 1) st hst
    else
      bfRelaxAdj net hnet u hu du (idx + 1) st hst
  else st
termination_by (net.adj[u]'(by rw [hnet.1]; exact hu)).size - idx
decreasing_by all_goals (dsimp only [adjU] at hi; omega)

theorem bfRelaxAdj_valid (net : FlowNet) (hnet : net.Valid) (u : Nat) (hu : u < net.numNodes)
    (du : Int) (idx : Nat) (st : BfState) (hst : st.Valid net) :
    (bfRelaxAdj net hnet u hu du idx st hst).Valid net := by
  unfold bfRelaxAdj
  dsimp only
  split
  · split
    · split
      · exact bfRelaxAdj_valid net hnet u hu du (idx + 1) _ _
      · exact bfRelaxAdj_valid net hnet u hu du (idx + 1) st hst
    · exact bfRelaxAdj_valid net hnet u hu du (idx + 1) st hst
  · exact hst
termination_by (net.adj[u]'(by rw [hnet.1]; exact hu)).size - idx

def bfPass (net : FlowNet) (hnet : net.Valid) (u : Nat) (st : BfState) (hst : st.Valid net) :
    BfState :=
  if hu : u < net.numNodes then
    have huDist : u < st.dist.size := hst.1.symm ▸ hu
    let du := st.dist[u]'huDist
    let st' := if du < flowInf then bfRelaxAdj net hnet u hu du 0 st hst else st
    have hst' : st'.Valid net := by
      dsimp only [st']
      split
      · exact bfRelaxAdj_valid net hnet u hu du 0 st hst
      · exact hst
    bfPass net hnet (u + 1) st' hst'
  else st
termination_by net.numNodes - u

theorem bfPass_valid (net : FlowNet) (hnet : net.Valid) (u : Nat) (st : BfState)
    (hst : st.Valid net) : (bfPass net hnet u st hst).Valid net := by
  unfold bfPass
  split
  · exact bfPass_valid net hnet (u + 1) _ _
  · exact hst
termination_by net.numNodes - u

def bfLoop (net : FlowNet) (hnet : net.Valid) :
    Nat → (st : BfState) → st.Valid net → BfState
  | 0, st, _ => st
  | iter + 1, st, hst =>
    let st0 : BfState := { st with changed := false }
    have hst0 : st0.Valid net := hst
    let st1 := bfPass net hnet 0 st0 hst0
    have hst1 : st1.Valid net := bfPass_valid net hnet 0 st0 hst0
    if !st1.changed then st1
    else bfLoop net hnet iter st1 hst1

theorem bfLoop_valid (net : FlowNet) (hnet : net.Valid) (iter : Nat)
    (st : BfState) (hst : st.Valid net) :
    (bfLoop net hnet iter st hst).Valid net := by
  induction iter generalizing st with
  | zero => exact hst
  | succ k ih =>
    unfold bfLoop
    dsimp only
    split
    · exact bfPass_valid net hnet 0 { st with changed := false } hst
    · exact ih _ (bfPass_valid net hnet 0 { st with changed := false } hst)

/-- Trace a simple augmenting path from `srcNode = 0` to `cur` in forward edge order,
returning `(pathEdges, bottleneckCap)` when `0` is reached without repeating nodes. -/
def traceAugmentPath (net : FlowNet) (st : BfState)
    (hnet : net.Valid) (hst : st.Valid net) :
    (fuel cur : Nat) → (cur < net.numNodes) →
    (visited : Array Bool) → (visited.size = net.numNodes) →
    (acc : List Nat) → (minCap : Nat) →
    Option (List Nat × Nat)
  | 0, cur, _, _, _, acc, minCap =>
    if cur == 0 then some (acc, minCap) else none
  | fuel + 1, cur, hcur, visited, hvis, acc, minCap =>
    if cur == 0 then
      some (acc, minCap)
    else
      have hcurVis : cur < visited.size := hvis.symm ▸ hcur
      if visited[cur]'hcurVis then
        none
      else
        have hcurPN : cur < st.parentNode.size := hst.2.1.symm ▸ hcur
        let prev := st.parentNode[cur]'hcurPN
        if hprev : prev < net.numNodes then
          have hcurPE : cur < st.parentEdge.size := hst.2.2.1.symm ▸ hcur
          let eIdx := st.parentEdge[cur]'hcurPE
          have he : eIdx < net.edges.size := (hst.2.2.2 cur hcurPN hcurPE hprev).1
          let cap := (net.edges[eIdx]'he).cap
          let visited' := visited.set cur true hcurVis
          traceAugmentPath net st hnet hst fuel prev hprev visited'
            (by simp [visited', hvis]) (eIdx :: acc) (min minCap cap)
        else
          none

/-- Push `push` units along a single residual edge `eIdx` (and its reverse `e.rev`). -/
def augmentSingleEdge (edges : Array FlowEdge) (eIdx push : Nat)
    (he : eIdx < edges.size) (hrev : (edges[eIdx]'he).rev < edges.size) : Array FlowEdge :=
  let e := edges[eIdx]'he
  let edges1 := edges.set eIdx { e with cap := e.cap - push } he
  have hrev1 : e.rev < edges1.size := by simpa [edges1] using hrev
  let revE := edges1[e.rev]'hrev1
  edges1.set e.rev { revE with cap := revE.cap + push } hrev1

theorem augmentSingleEdge_size (edges : Array FlowEdge) (eIdx push : Nat)
    (he : eIdx < edges.size) (hrev : (edges[eIdx]'he).rev < edges.size) :
    (augmentSingleEdge edges eIdx push he hrev).size = edges.size := by
  simp [augmentSingleEdge]

theorem augmentSingleEdge_topology (edges : Array FlowEdge) (eIdx push : Nat)
    (he : eIdx < edges.size) (hrev : (edges[eIdx]'he).rev < edges.size)
    (i : Nat) (hi : i < edges.size) :
    let e' := (augmentSingleEdge edges eIdx push he hrev)[i]'(by rw [augmentSingleEdge_size]; exact hi)
    let e0 := edges[i]'hi
    e'.src = e0.src ∧ e'.to = e0.to ∧ e'.rev = e0.rev ∧ e'.cost = e0.cost := by
  unfold augmentSingleEdge
  dsimp only
  by_cases h1 : i = (edges[eIdx]'he).rev
  · subst h1
    simp only [Array.getElem_set_self]
    by_cases h2 : (edges[eIdx]'he).rev = eIdx
    · simp [h2]
    · simp [Array.getElem_set, Ne.symm h2]
  · simp only [Array.getElem_set, Ne.symm h1, ↓reduceIte]
    by_cases h2 : i = eIdx
    · subst h2; simp
    · simp [Ne.symm h2]

private theorem applyAugmentEdge_valid (net : FlowNet) (hnet : net.Valid)
    (eIdx push : Nat) (he : eIdx < net.edges.size)
    (hrev : (net.edges[eIdx]'he).rev < net.edges.size) :
    ({ net with edges := augmentSingleEdge net.edges eIdx push he hrev } : FlowNet).Valid := by
  refine ⟨hnet.1, ?_, ?_⟩
  · intro i hi
    have hi0 : i < net.edges.size := by simpa [augmentSingleEdge_size] using hi
    have htop := augmentSingleEdge_topology net.edges eIdx push he hrev i hi0
    have hold := hnet.2.1 i hi0
    exact ⟨by rw [htop.1]; exact hold.1, by rw [htop.2.1]; exact hold.2.1,
      by rw [htop.2.2.1, augmentSingleEdge_size]; exact hold.2.2⟩
  · intro u hu idx hmem
    obtain ⟨hidx0, hsrc0⟩ := hnet.2.2 u hu idx hmem
    have htop := augmentSingleEdge_topology net.edges eIdx push he hrev idx hidx0
    exact ⟨by simp [augmentSingleEdge_size, hidx0], by rw [htop.1]; exact hsrc0⟩

/-- Push `push` units along every edge in `path`, preserving `FlowNet.Valid`. -/
def applyAugmentPath (net : FlowNet) (hnet : net.Valid) (push : Nat) :
    List Nat → FlowNet
  | [] => net
  | eIdx :: rest =>
    if he : eIdx < net.edges.size then
      have hrev : (net.edges[eIdx]'he).rev < net.edges.size := (hnet.2.1 eIdx he).2.2
      let net' : FlowNet := { net with edges := augmentSingleEdge net.edges eIdx push he hrev }
      applyAugmentPath net' (applyAugmentEdge_valid net hnet eIdx push he hrev) push rest
    else net

theorem applyAugmentPath_numNodes (net : FlowNet) (hnet : net.Valid) (push : Nat)
    (path : List Nat) : (applyAugmentPath net hnet push path).numNodes = net.numNodes := by
  induction path generalizing net with
  | nil => rfl
  | cons eIdx rest ih =>
    unfold applyAugmentPath
    split
    · exact ih _ _
    · rfl

theorem applyAugmentPath_edges_size (net : FlowNet) (hnet : net.Valid) (push : Nat)
    (path : List Nat) : (applyAugmentPath net hnet push path).edges.size = net.edges.size := by
  induction path generalizing net with
  | nil => rfl
  | cons eIdx rest ih =>
    unfold applyAugmentPath
    split
    · rename_i he
      have hrev : (net.edges[eIdx]'he).rev < net.edges.size := (hnet.2.1 eIdx he).2.2
      have hstep := ih { net with edges := augmentSingleEdge net.edges eIdx push he hrev }
        (applyAugmentEdge_valid net hnet eIdx push he hrev)
      simpa [augmentSingleEdge_size] using hstep
    · rfl

theorem applyAugmentPath_valid (net : FlowNet) (hnet : net.Valid) (push : Nat)
    (path : List Nat) : (applyAugmentPath net hnet push path).Valid := by
  induction path generalizing net with
  | nil => exact hnet
  | cons eIdx rest ih =>
    unfold applyAugmentPath
    split
    · exact ih _ _
    · exact hnet

/-! ### Network Builder Stages & Streamlined Tier-A Invariants -/

private theorem lt_numNodes_zero {n : Nat} (h8 : 8 ≤ n) : 0 < n :=
  Nat.lt_of_lt_of_le (by decide) h8

private theorem lt_numNodes_one {n : Nat} (h8 : 8 ≤ n) : 1 < n :=
  Nat.lt_of_lt_of_le (by decide) h8

private theorem lt_numNodes_mana {t n : Nat} (ht : t < 6) (h8 : 8 ≤ n) : 2 + t < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht 2) h8

private theorem emptyRowIdx_valid (edgeSz : Nat) :
    ∀ j (hj : j < (Array.replicate 6 (none : Option Nat)).size), ∀ eIdx,
      (Array.replicate 6 (none : Option Nat))[j]'hj = some eIdx → eIdx < edgeSz := by
  intro j hj _ heq
  simp only [Array.getElem_replicate] at heq
  cases heq

private theorem emptyBteRows_valid (n edgeSz : Nat) :
    let bte0 : Array (Array (Option Nat)) := Array.replicate n (Array.replicate 6 none)
    ∀ j (hj : j < bte0.size),
      (bte0[j]'hj).size = 6 ∧
      ∀ t (ht : t < (bte0[j]'hj).size), ∀ eIdx,
        (bte0[j]'hj)[t]'ht = some eIdx → eIdx < edgeSz := by
  intro bte0 j hj
  have hrep : bte0[j]'hj = Array.replicate 6 none := Array.getElem_replicate hj
  rw [hrep]
  exact ⟨by simp, emptyRowIdx_valid edgeSz⟩

private theorem flowNumNodes_bounds (numBuckets numHybs genericNeed : Nat) :
    let numNodes := if genericNeed > 0 then 8 + numBuckets + numHybs + 1
      else 8 + numBuckets + numHybs
    8 ≤ numNodes ∧
    8 + numBuckets ≤ numNodes ∧
    8 + numBuckets + numHybs ≤ numNodes ∧
    (genericNeed > 0 → 8 + numBuckets + numHybs < numNodes) := by
  dsimp only
  split
  · rename_i hpos
    exact ⟨by omega, by omega, by omega, fun _ => Nat.lt_succ_self _⟩
  · rename_i hnot
    exact ⟨by omega, by omega, Nat.le_refl _, fun hpos => absurd hpos hnot⟩

/-- Build Pool → Mana edges (`srcNode = 0 → manaBase + t`). -/
def buildPoolEdges (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (t : Nat) (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) : FlowNet :=
  if ht : t < 6 then
    let cnt := basePoolVec[t]'(hpool.symm ▸ ht)
    if cnt > 0 then
      have h0 : 0 < net.numNodes := lt_numNodes_zero h8
      have ht2 : 2 + t < net.numNodes := lt_numNodes_mana ht h8
      let net' := (net.addEdge 0 (2 + t) cnt 0 hnet h0 ht2).2
      buildPoolEdges basePoolVec hpool (t + 1) net'
        (FlowNet.addEdge_valid net 0 (2 + t) cnt 0 hnet h0 ht2)
        h8
    else
      buildPoolEdges basePoolVec hpool (t + 1) net hnet h8
  else net
termination_by 6 - t

theorem buildPoolEdges_numNodes (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (t : Nat) (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) :
    (buildPoolEdges basePoolVec hpool t net hnet h8).numNodes = net.numNodes := by
  unfold buildPoolEdges
  split
  · dsimp only
    split
    · exact buildPoolEdges_numNodes basePoolVec hpool (t + 1)
        (net.addEdge 0 (2 + t) _ 0 hnet _ _).2 (FlowNet.addEdge_valid ..) h8
    · exact buildPoolEdges_numNodes basePoolVec hpool (t + 1) net hnet h8
  · rfl
termination_by 6 - t

theorem buildPoolEdges_valid (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (t : Nat) (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) :
    (buildPoolEdges basePoolVec hpool t net hnet h8).Valid := by
  unfold buildPoolEdges
  split
  · dsimp only
    split
    · exact buildPoolEdges_valid basePoolVec hpool (t + 1) _ _ _
    · exact buildPoolEdges_valid basePoolVec hpool (t + 1) net hnet h8
  · exact hnet
termination_by 6 - t

/-- Build Bucket `k` → Mana edges (`bNode → manaBase + t` for enabled bits in `b.mask`). -/
def buildOneBucketTypeEdges (netNum bNode : Nat) (hbNode : bNode < netNum) (b : SingleBucket)
    (t : Nat) (net : FlowNet) (hnet : net.Valid) (hnum : net.numNodes = netNum)
    (h8 : 8 ≤ netNum) (row : Array (Option Nat)) (hrow : row.size = 6) :
    FlowNet × Array (Option Nat) :=
  if ht : t < 6 then
    if ((b.mask >>> t) &&& 1) == 1 then
      let typeCost : Int := if t == 5 then 0 else 1
      have hbNet : bNode < net.numNodes := hnum.symm ▸ hbNode
      have ht2 : 2 + t < net.numNodes := hnum.symm ▸ lt_numNodes_mana ht h8
      let addRes := net.addEdge bNode (2 + t) b.cap typeCost hnet hbNet ht2
      let row' := row.set t (some addRes.1) (hrow.symm ▸ ht)
      buildOneBucketTypeEdges netNum bNode hbNode b (t + 1) addRes.2
        (FlowNet.addEdge_valid net bNode (2 + t) b.cap typeCost hnet hbNet ht2)
        hnum h8 row' (by simp [row', hrow])
    else
      buildOneBucketTypeEdges netNum bNode hbNode b (t + 1) net hnet hnum h8 row hrow
  else (net, row)
termination_by 6 - t

private theorem setRowIdx_valid (row : Array (Option Nat)) (t edgeSz newSz : Nat)
    (ht : t < row.size) (hlt : edgeSz < newSz) (hle : edgeSz ≤ newSz)
    (hrowIdx : ∀ j (hj : j < row.size), ∀ eIdx, row[j]'hj = some eIdx → eIdx < edgeSz) :
    let row' := row.set t (some edgeSz) ht
    ∀ j (hj : j < row'.size), ∀ eIdx, row'[j]'hj = some eIdx → eIdx < newSz := by
  intro row' j hj eIdx heq
  by_cases hjt : j = t
  · subst hjt
    simp only [row', Array.getElem_set_self] at heq
    cases heq
    exact hlt
  · have hj0 : j < row.size := by simpa [row'] using hj
    simp only [row', Array.getElem_set, Ne.symm hjt, ↓reduceIte] at heq
    exact Nat.lt_of_lt_of_le (hrowIdx j hj0 eIdx heq) hle

theorem buildOneBucketTypeEdges_props (netNum bNode : Nat) (hbNode : bNode < netNum) (b : SingleBucket)
    (t : Nat) (net : FlowNet) (hnet : net.Valid) (hnum : net.numNodes = netNum)
    (h8 : 8 ≤ netNum) (row : Array (Option Nat)) (hrow : row.size = 6)
    (hrowIdx : ∀ j (hj : j < row.size), ∀ eIdx, row[j]'hj = some eIdx → eIdx < net.edges.size) :
    let res := buildOneBucketTypeEdges netNum bNode hbNode b t net hnet hnum h8 row hrow
    res.1.numNodes = netNum ∧
    res.1.Valid ∧
    net.edges.size ≤ res.1.edges.size ∧
    res.2.size = 6 ∧
    (∀ j (hj : j < res.2.size), ∀ eIdx, res.2[j]'hj = some eIdx → eIdx < res.1.edges.size) := by
  unfold buildOneBucketTypeEdges
  split
  · rename_i ht
    split
    · have hbNet : bNode < net.numNodes := hnum.symm ▸ hbNode
      have ht2 : 2 + t < net.numNodes := hnum.symm ▸ lt_numNodes_mana ht h8
      have hsz : (net.addEdge bNode (2 + t) b.cap (if t == 5 then 0 else 1) hnet hbNet ht2).2.edges.size =
          net.edges.size + 2 := FlowNet.addEdge_edges_size ..
      have hle : net.edges.size ≤
          (net.addEdge bNode (2 + t) b.cap (if t == 5 then 0 else 1) hnet hbNet ht2).2.edges.size :=
        hsz ▸ Nat.le_add_right _ 2
      have hlt : net.edges.size <
          (net.addEdge bNode (2 + t) b.cap (if t == 5 then 0 else 1) hnet hbNet ht2).2.edges.size :=
        hsz ▸ Nat.lt_add_of_pos_right (by decide)
      have hrowIdx' := setRowIdx_valid row t net.edges.size _ (hrow.symm ▸ ht) hlt hle hrowIdx
      have ih := buildOneBucketTypeEdges_props netNum bNode hbNode b (t + 1)
        (net.addEdge bNode (2 + t) b.cap (if t == 5 then 0 else 1) hnet hbNet ht2).2
        (FlowNet.addEdge_valid net bNode (2 + t) b.cap (if t == 5 then 0 else 1) hnet hbNet ht2)
        hnum h8
        (row.set t (some (net.addEdge bNode (2 + t) b.cap (if t == 5 then 0 else 1) hnet hbNet ht2).1)
          (hrow.symm ▸ ht))
        (by simp [hrow]) hrowIdx'
      exact ⟨ih.1, ih.2.1, Nat.le_trans hle ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2⟩
    · exact buildOneBucketTypeEdges_props netNum bNode hbNode b (t + 1) net hnet hnum h8 row hrow hrowIdx
  · exact ⟨hnum, hnet, Nat.le_refl _, hrow, hrowIdx⟩
termination_by 6 - t

/-- Build Source → Bucket → Mana edges for all buckets `k < buckets.size`. -/
def buildBucketEdges (netNum : Nat) (buckets : Array SingleBucket) (k : Nat)
    (net : FlowNet) (hnet : net.Valid) (hnum : net.numNodes = netNum)
    (hb : 8 + buckets.size ≤ netNum)
    (bte : Array (Array (Option Nat))) (hbte : bte.size = buckets.size) :
    FlowNet × Array (Array (Option Nat)) :=
  if hk : k < buckets.size then
    let b := buckets[k]'hk
    if b.cap > 0 then
      let bNode := 8 + k
      have h8 : 8 ≤ netNum := Nat.le_trans (Nat.le_add_right 8 buckets.size) hb
      have hbNode : bNode < netNum := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk 8) hb
      have h0Net : 0 < net.numNodes := hnum.symm ▸ lt_numNodes_zero h8
      have hbNet : bNode < net.numNodes := hnum.symm ▸ hbNode
      let net1 := (net.addEdge 0 bNode b.cap b.unitCost hnet h0Net hbNet).2
      have hnet1 : net1.Valid := FlowNet.addEdge_valid net 0 bNode b.cap b.unitCost hnet h0Net hbNet
      let oneRes :=
        buildOneBucketTypeEdges netNum bNode hbNode b 0 net1 hnet1 hnum h8
          (Array.replicate 6 none) (by simp)
      have hProps :=
        buildOneBucketTypeEdges_props netNum bNode hbNode b 0 net1 hnet1 hnum h8
          (Array.replicate 6 none) (by simp) (emptyRowIdx_valid net1.edges.size)
      let bte' := bte.set k oneRes.2 (hbte.symm ▸ hk)
      buildBucketEdges netNum buckets (k + 1) oneRes.1 hProps.2.1 hProps.1 hb bte' (by simp [bte', hbte])
    else
      buildBucketEdges netNum buckets (k + 1) net hnet hnum hb bte hbte
  else (net, bte)
termination_by buckets.size - k

private theorem setBteRows_valid (bte : Array (Array (Option Nat))) (k oldSz newSz : Nat)
    (newRow : Array (Option Nat)) (hk : k < bte.size)
    (hgrow : oldSz ≤ newSz)
    (hnewSz : newRow.size = 6)
    (hnewIdx : ∀ t (ht : t < newRow.size), ∀ eIdx, newRow[t]'ht = some eIdx → eIdx < newSz)
    (hbteRows : ∀ j (hj : j < bte.size),
      (bte[j]'hj).size = 6 ∧
      ∀ t (ht : t < (bte[j]'hj).size), ∀ eIdx, (bte[j]'hj)[t]'ht = some eIdx → eIdx < oldSz) :
    let bte' := bte.set k newRow hk
    ∀ j (hj : j < bte'.size),
      (bte'[j]'hj).size = 6 ∧
      ∀ t (ht : t < (bte'[j]'hj).size), ∀ eIdx, (bte'[j]'hj)[t]'ht = some eIdx → eIdx < newSz := by
  intro bte' j hj
  by_cases hjk : j = k
  · subst hjk
    simp only [bte', Array.getElem_set_self]
    exact ⟨hnewSz, hnewIdx⟩
  · have hj0 : j < bte.size := by simpa [bte'] using hj
    simp only [bte', Array.getElem_set, Ne.symm hjk, ↓reduceIte]
    exact ⟨(hbteRows j hj0).1, fun t ht eIdx heq =>
      Nat.lt_of_lt_of_le ((hbteRows j hj0).2 t ht eIdx heq) hgrow⟩

theorem buildBucketEdges_props (netNum : Nat) (buckets : Array SingleBucket) (k : Nat)
    (net : FlowNet) (hnet : net.Valid) (hnum : net.numNodes = netNum)
    (hb : 8 + buckets.size ≤ netNum)
    (bte : Array (Array (Option Nat))) (hbte : bte.size = buckets.size)
    (hbteRows : ∀ j (hj : j < bte.size),
      (bte[j]'hj).size = 6 ∧
      ∀ t (ht : t < (bte[j]'hj).size), ∀ eIdx, (bte[j]'hj)[t]'ht = some eIdx → eIdx < net.edges.size) :
    let res := buildBucketEdges netNum buckets k net hnet hnum hb bte hbte
    res.1.numNodes = netNum ∧
    res.1.Valid ∧
    net.edges.size ≤ res.1.edges.size ∧
    res.2.size = buckets.size ∧
    (∀ j (hj : j < res.2.size),
      (res.2[j]'hj).size = 6 ∧
      ∀ t (ht : t < (res.2[j]'hj).size), ∀ eIdx, (res.2[j]'hj)[t]'ht = some eIdx → eIdx < res.1.edges.size) := by
  unfold buildBucketEdges
  split
  · rename_i hk
    dsimp only
    split
    · have h8 : 8 ≤ netNum := Nat.le_trans (Nat.le_add_right 8 buckets.size) hb
      have hbNode : 8 + k < netNum := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk 8) hb
      have h0Net : 0 < net.numNodes := hnum.symm ▸ lt_numNodes_zero h8
      have hbNet : 8 + k < net.numNodes := hnum.symm ▸ hbNode
      have hsz1 : (net.addEdge 0 (8 + k) (buckets[k]'hk).cap (buckets[k]'hk).unitCost hnet h0Net hbNet).2.edges.size =
          net.edges.size + 2 := FlowNet.addEdge_edges_size ..
      have hProps :=
        buildOneBucketTypeEdges_props netNum (8 + k) hbNode (buckets[k]'hk) 0
          (net.addEdge 0 (8 + k) (buckets[k]'hk).cap (buckets[k]'hk).unitCost hnet h0Net hbNet).2
          (FlowNet.addEdge_valid net 0 (8 + k) (buckets[k]'hk).cap (buckets[k]'hk).unitCost hnet h0Net hbNet)
          hnum h8 (Array.replicate 6 none) (by simp) (emptyRowIdx_valid _)
      have hGrow : net.edges.size ≤
          (buildOneBucketTypeEdges netNum (8 + k) hbNode (buckets[k]'hk) 0
            (net.addEdge 0 (8 + k) (buckets[k]'hk).cap (buckets[k]'hk).unitCost hnet h0Net hbNet).2
            (FlowNet.addEdge_valid net 0 (8 + k) (buckets[k]'hk).cap (buckets[k]'hk).unitCost hnet h0Net hbNet)
            hnum h8 (Array.replicate 6 none) (by simp)).1.edges.size :=
        Nat.le_trans (hsz1 ▸ Nat.le_add_right _ 2) hProps.2.2.1
      have hbteRows' := setBteRows_valid bte k net.edges.size _ _ (hbte.symm ▸ hk) hGrow
        hProps.2.2.2.1 hProps.2.2.2.2 hbteRows
      have ih := buildBucketEdges_props netNum buckets (k + 1) _ hProps.2.1 hProps.1 hb _
        (by simp [hbte]) hbteRows'
      exact ⟨ih.1, ih.2.1, Nat.le_trans hGrow ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2⟩
    · exact buildBucketEdges_props netNum buckets (k + 1) net hnet hnum hb bte hbte hbteRows
  · exact ⟨hnum, hnet, Nat.le_refl _, hbte, hbteRows⟩
termination_by buckets.size - k

/-- Build CR 609.4b wildcard Mana → Mana edges from `src` to `dst ∈ 0..4` (`dst ≠ src`). -/
def buildWildEdgesFrom (src totalNeed dst : Nat) (hsrc : src < 6)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) : FlowNet :=
  if hdst : dst < 5 then
    if src != dst then
      have hs2 : 2 + src < net.numNodes := lt_numNodes_mana hsrc h8
      have hd2 : 2 + dst < net.numNodes := lt_numNodes_mana (Nat.lt_trans hdst (by decide)) h8
      let net' := (net.addEdge (2 + src) (2 + dst) totalNeed 1 hnet hs2 hd2).2
      buildWildEdgesFrom src totalNeed (dst + 1) hsrc net'
        (FlowNet.addEdge_valid net (2 + src) (2 + dst) totalNeed 1 hnet hs2 hd2)
        h8
    else
      buildWildEdgesFrom src totalNeed (dst + 1) hsrc net hnet h8
  else net
termination_by 5 - dst

theorem buildWildEdgesFrom_props (src totalNeed dst : Nat) (hsrc : src < 6)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) :
    let res := buildWildEdgesFrom src totalNeed dst hsrc net hnet h8
    res.numNodes = net.numNodes ∧ res.Valid ∧ net.edges.size ≤ res.edges.size := by
  unfold buildWildEdgesFrom
  split
  · rename_i hdst
    split
    · have hs2 : 2 + src < net.numNodes := lt_numNodes_mana hsrc h8
      have hd2 : 2 + dst < net.numNodes := lt_numNodes_mana (Nat.lt_trans hdst (by decide)) h8
      have ih := buildWildEdgesFrom_props src totalNeed (dst + 1) hsrc
        (net.addEdge (2 + src) (2 + dst) totalNeed 1 hnet hs2 hd2).2
        (FlowNet.addEdge_valid net (2 + src) (2 + dst) totalNeed 1 hnet hs2 hd2) h8
      have hle : net.edges.size ≤
          (net.addEdge (2 + src) (2 + dst) totalNeed 1 hnet hs2 hd2).2.edges.size :=
        (FlowNet.addEdge_edges_size ..) ▸ Nat.le_add_right _ 2
      exact ⟨ih.1, ih.2.1, Nat.le_trans hle ih.2.2⟩
    · exact buildWildEdgesFrom_props src totalNeed (dst + 1) hsrc net hnet h8
  · exact ⟨rfl, hnet, Nat.le_refl _⟩
termination_by 5 - dst

/-- Build all CR 609.4b wildcard Mana → Mana edges (`anyColor` or `wildMask`). -/
def buildWildEdges (totalNeed : Nat) (anyColor : Bool) (wildMask : Nat) (src : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) : FlowNet :=
  if anyColor then
    if hsrc : src < 6 then
      let net' := buildWildEdgesFrom src totalNeed 0 hsrc net hnet h8
      have hProps := buildWildEdgesFrom_props src totalNeed 0 hsrc net hnet h8
      buildWildEdges totalNeed anyColor wildMask (src + 1) net' hProps.2.1 (hProps.1.symm ▸ h8)
    else net
  else if wildMask != 0 then
    if hsrc : src < 5 then
      if ((wildMask >>> src) &&& 1) == 1 then
        have hsrc6 : src < 6 := Nat.lt_trans hsrc (by decide)
        let net' := buildWildEdgesFrom src totalNeed 0 hsrc6 net hnet h8
        have hProps := buildWildEdgesFrom_props src totalNeed 0 hsrc6 net hnet h8
        buildWildEdges totalNeed anyColor wildMask (src + 1) net' hProps.2.1 (hProps.1.symm ▸ h8)
      else
        buildWildEdges totalNeed anyColor wildMask (src + 1) net hnet h8
    else net
  else net
termination_by 6 - src

theorem buildWildEdges_props (totalNeed : Nat) (anyColor : Bool) (wildMask : Nat) (src : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) :
    let res := buildWildEdges totalNeed anyColor wildMask src net hnet h8
    res.numNodes = net.numNodes ∧ res.Valid ∧ net.edges.size ≤ res.edges.size := by
  unfold buildWildEdges
  split
  · split
    · rename_i hsrc
      have h1 := buildWildEdgesFrom_props src totalNeed 0 hsrc net hnet h8
      have ih := buildWildEdges_props totalNeed anyColor wildMask (src + 1)
        (buildWildEdgesFrom src totalNeed 0 hsrc net hnet h8) h1.2.1 (h1.1.symm ▸ h8)
      exact ⟨ih.1.trans h1.1, ih.2.1, Nat.le_trans h1.2.2 ih.2.2⟩
    · exact ⟨rfl, hnet, Nat.le_refl _⟩
  · split
    · split
      · rename_i hsrc
        split
        · have hsrc6 : src < 6 := Nat.lt_trans hsrc (by decide)
          have h1 := buildWildEdgesFrom_props src totalNeed 0 hsrc6 net hnet h8
          have ih := buildWildEdges_props totalNeed anyColor wildMask (src + 1)
            (buildWildEdgesFrom src totalNeed 0 hsrc6 net hnet h8) h1.2.1 (h1.1.symm ▸ h8)
          exact ⟨ih.1.trans h1.1, ih.2.1, Nat.le_trans h1.2.2 ih.2.2⟩
        · exact buildWildEdges_props totalNeed anyColor wildMask (src + 1) net hnet h8
      · exact ⟨rfl, hnet, Nat.le_refl _⟩
    · exact ⟨rfl, hnet, Nat.le_refl _⟩
termination_by 6 - src

/-- Build Mana → Sink fixed demand edges (`manaBase + t → sinkNode = 1`). -/
def buildFixedDemandEdges (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid) (t : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) : FlowNet :=
  if ht : t < 6 then
    let need := fixedNeed[t]'(hfixed.symm ▸ ht)
    if need > 0 then
      have ht2 : 2 + t < net.numNodes := lt_numNodes_mana ht h8
      have h1 : 1 < net.numNodes := lt_numNodes_one h8
      let net' := (net.addEdge (2 + t) 1 need 0 hnet ht2 h1).2
      buildFixedDemandEdges fixedNeed hfixed (t + 1) net'
        (FlowNet.addEdge_valid net (2 + t) 1 need 0 hnet ht2 h1)
        h8
    else
      buildFixedDemandEdges fixedNeed hfixed (t + 1) net hnet h8
  else net
termination_by 6 - t

theorem buildFixedDemandEdges_props (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid) (t : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) :
    let res := buildFixedDemandEdges fixedNeed hfixed t net hnet h8
    res.numNodes = net.numNodes ∧ res.Valid ∧ net.edges.size ≤ res.edges.size := by
  unfold buildFixedDemandEdges
  split
  · rename_i ht
    dsimp only
    split
    · have ht2 : 2 + t < net.numNodes := lt_numNodes_mana ht h8
      have h1 : 1 < net.numNodes := lt_numNodes_one h8
      have ih := buildFixedDemandEdges_props fixedNeed hfixed (t + 1)
        (net.addEdge (2 + t) 1 (fixedNeed[t]'(hfixed.symm ▸ ht)) 0 hnet ht2 h1).2
        (FlowNet.addEdge_valid net (2 + t) 1 _ 0 hnet ht2 h1) h8
      have hle : net.edges.size ≤
          (net.addEdge (2 + t) 1 (fixedNeed[t]'(hfixed.symm ▸ ht)) 0 hnet ht2 h1).2.edges.size :=
        (FlowNet.addEdge_edges_size ..) ▸ Nat.le_add_right _ 2
      exact ⟨ih.1, ih.2.1, Nat.le_trans hle ih.2.2⟩
    · exact buildFixedDemandEdges_props fixedNeed hfixed (t + 1) net hnet h8
  · exact ⟨rfl, hnet, Nat.le_refl _⟩
termination_by 6 - t

/-- Build Mana → Hybrid → Sink edges for `hybrids[j]`. -/
def buildHybridDemandEdges (hybBase : Nat) (hybrids : Array (Nat × Nat × Nat))
    (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6) (j : Nat)
    (net : FlowNet) (hnet : net.Valid)
    (h8 : 8 ≤ net.numNodes) (hbound : hybBase + hybrids.size ≤ net.numNodes) : FlowNet :=
  if hj : j < hybrids.size then
    let entry := hybrids[j]'hj
    have hab := hhyb entry (Array.getElem_mem hj)
    let a := entry.1
    let b := entry.2.1
    let cnt := entry.2.2
    let hNode := hybBase + j
    have haNode : 2 + a < net.numNodes := lt_numNodes_mana hab.1 h8
    have hbNode : 2 + b < net.numNodes := lt_numNodes_mana hab.2 h8
    have hhNode : hNode < net.numNodes := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj hybBase) hbound
    have h1Node : 1 < net.numNodes := lt_numNodes_one h8
    let net1 := (net.addEdge (2 + a) hNode cnt 0 hnet haNode hhNode).2
    have hnet1 : net1.Valid := FlowNet.addEdge_valid net (2 + a) hNode cnt 0 hnet haNode hhNode
    let net2 := (net1.addEdge (2 + b) hNode cnt 0 hnet1 hbNode hhNode).2
    have hnet2 : net2.Valid := FlowNet.addEdge_valid net1 (2 + b) hNode cnt 0 hnet1 hbNode hhNode
    let net3 := (net2.addEdge hNode 1 cnt 0 hnet2 hhNode h1Node).2
    have hnet3 : net3.Valid := FlowNet.addEdge_valid net2 hNode 1 cnt 0 hnet2 hhNode h1Node
    buildHybridDemandEdges hybBase hybrids hhyb (j + 1) net3 hnet3 h8 hbound
  else net
termination_by hybrids.size - j

theorem buildHybridDemandEdges_props (hybBase : Nat) (hybrids : Array (Nat × Nat × Nat))
    (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6) (j : Nat)
    (net : FlowNet) (hnet : net.Valid)
    (h8 : 8 ≤ net.numNodes) (hbound : hybBase + hybrids.size ≤ net.numNodes) :
    let res := buildHybridDemandEdges hybBase hybrids hhyb j net hnet h8 hbound
    res.numNodes = net.numNodes ∧ res.Valid ∧ net.edges.size ≤ res.edges.size := by
  unfold buildHybridDemandEdges
  split
  · rename_i hj
    dsimp only
    have hab := hhyb (hybrids[j]'hj) (Array.getElem_mem hj)
    have haNode : 2 + (hybrids[j]'hj).1 < net.numNodes := lt_numNodes_mana hab.1 h8
    have hbNode : 2 + (hybrids[j]'hj).2.1 < net.numNodes := lt_numNodes_mana hab.2 h8
    have hhNode : hybBase + j < net.numNodes := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj hybBase) hbound
    have h1Node : 1 < net.numNodes := lt_numNodes_one h8
    let net1 := (net.addEdge (2 + (hybrids[j]'hj).1) (hybBase + j) (hybrids[j]'hj).2.2 0 hnet haNode hhNode).2
    have hnet1 : net1.Valid := FlowNet.addEdge_valid ..
    let net2 := (net1.addEdge (2 + (hybrids[j]'hj).2.1) (hybBase + j) (hybrids[j]'hj).2.2 0 hnet1 hbNode hhNode).2
    have hnet2 : net2.Valid := FlowNet.addEdge_valid ..
    let net3 := (net2.addEdge (hybBase + j) 1 (hybrids[j]'hj).2.2 0 hnet2 hhNode h1Node).2
    have hnet3 : net3.Valid := FlowNet.addEdge_valid ..
    have hsz1 : net1.edges.size = net.edges.size + 2 := FlowNet.addEdge_edges_size ..
    have hsz2 : net2.edges.size = net1.edges.size + 2 := FlowNet.addEdge_edges_size ..
    have hsz3 : net3.edges.size = net2.edges.size + 2 := FlowNet.addEdge_edges_size ..
    have hle1 : net.edges.size ≤ net1.edges.size := hsz1 ▸ Nat.le_add_right _ 2
    have hle2 : net1.edges.size ≤ net2.edges.size := hsz2 ▸ Nat.le_add_right _ 2
    have hle3 : net2.edges.size ≤ net3.edges.size := hsz3 ▸ Nat.le_add_right _ 2
    have ih := buildHybridDemandEdges_props hybBase hybrids hhyb (j + 1) net3 hnet3 h8 hbound
    exact ⟨ih.1, ih.2.1, Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.le_trans hle3 ih.2.2))⟩
  · exact ⟨rfl, hnet, Nat.le_refl _⟩
termination_by hybrids.size - j

/-- Build Mana → Generic edges (`manaBase + t → genNode`). -/
def buildGenericManaEdges (genNode genericNeed t : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) (hgen : genNode < net.numNodes) :
    FlowNet :=
  if ht : t < 6 then
    have ht2 : 2 + t < net.numNodes := lt_numNodes_mana ht h8
    let net' := (net.addEdge (2 + t) genNode genericNeed 0 hnet ht2 hgen).2
    buildGenericManaEdges genNode genericNeed (t + 1) net'
      (FlowNet.addEdge_valid net (2 + t) genNode genericNeed 0 hnet ht2 hgen)
      h8 hgen
  else net
termination_by 6 - t

theorem buildGenericManaEdges_props (genNode genericNeed t : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes) (hgen : genNode < net.numNodes) :
    let res := buildGenericManaEdges genNode genericNeed t net hnet h8 hgen
    res.numNodes = net.numNodes ∧ res.Valid ∧ net.edges.size ≤ res.edges.size := by
  unfold buildGenericManaEdges
  split
  · rename_i ht
    have ht2 : 2 + t < net.numNodes := lt_numNodes_mana ht h8
    have ih := buildGenericManaEdges_props genNode genericNeed (t + 1)
      (net.addEdge (2 + t) genNode genericNeed 0 hnet ht2 hgen).2
      (FlowNet.addEdge_valid net (2 + t) genNode genericNeed 0 hnet ht2 hgen) h8 hgen
    have hle : net.edges.size ≤
        (net.addEdge (2 + t) genNode genericNeed 0 hnet ht2 hgen).2.edges.size :=
      (FlowNet.addEdge_edges_size ..) ▸ Nat.le_add_right _ 2
    exact ⟨ih.1, ih.2.1, Nat.le_trans hle ih.2.2⟩
  · exact ⟨rfl, hnet, Nat.le_refl _⟩
termination_by 6 - t

/-- Build Mana → Generic → Sink edges when `genericNeed > 0`. -/
def buildGenericDemandEdges (genNode genericNeed : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
    (hgen : genericNeed > 0 → genNode < net.numNodes) : FlowNet :=
  if hpos : genericNeed > 0 then
    let net1 := buildGenericManaEdges genNode genericNeed 0 net hnet h8 (hgen hpos)
    have hProps := buildGenericManaEdges_props genNode genericNeed 0 net hnet h8 (hgen hpos)
    (net1.addEdge genNode 1 genericNeed 0 hProps.2.1 (hProps.1.symm ▸ hgen hpos)
      (hProps.1.symm ▸ lt_numNodes_one h8)).2
  else net

theorem buildGenericDemandEdges_props (genNode genericNeed : Nat)
    (net : FlowNet) (hnet : net.Valid) (h8 : 8 ≤ net.numNodes)
    (hgen : genericNeed > 0 → genNode < net.numNodes) :
    let res := buildGenericDemandEdges genNode genericNeed net hnet h8 hgen
    res.numNodes = net.numNodes ∧ res.Valid ∧ net.edges.size ≤ res.edges.size := by
  unfold buildGenericDemandEdges
  split
  · rename_i hpos
    let net1 := buildGenericManaEdges genNode genericNeed 0 net hnet h8 (hgen hpos)
    have h1 := buildGenericManaEdges_props genNode genericNeed 0 net hnet h8 (hgen hpos)
    let net2 := (net1.addEdge genNode 1 genericNeed 0 h1.2.1 (h1.1.symm ▸ hgen hpos)
      (h1.1.symm ▸ lt_numNodes_one h8)).2
    have hle2 : net1.edges.size ≤ net2.edges.size :=
      (FlowNet.addEdge_edges_size ..) ▸ Nat.le_add_right _ 2
    exact ⟨h1.1, FlowNet.addEdge_valid .., Nat.le_trans h1.2.2 hle2⟩
  · exact ⟨rfl, hnet, Nat.le_refl _⟩

/-- Successive shortest augmenting path loop (`termination_by totalNeed - flow`). -/
def augmentFlowLoop (totalNeed flow : Nat) (totalCost : Int)
    (net : FlowNet) (hnet : net.Valid) (h2 : 2 ≤ net.numNodes) :
    Option (Int × FlowNet) :=
  if hrem : flow < totalNeed then
    have h0 : 0 < net.numNodes := Nat.lt_of_lt_of_le (by decide) h2
    have h1 : 1 < net.numNodes := Nat.lt_of_lt_of_le (by decide) h2
    let st0 := bfInit net h0
    let st := bfLoop net hnet net.numNodes st0 (bfInit_valid net h0)
    have hst : st.Valid net := bfLoop_valid net hnet net.numNodes st0 (bfInit_valid net h0)
    have hsinkDist : 1 < st.dist.size := hst.1.symm ▸ h1
    let sinkDist := st.dist[1]'hsinkDist
    if sinkDist >= flowInf then
      none
    else
      match traceAugmentPath net st hnet hst net.numNodes 1 h1
          (Array.replicate net.numNodes false) (by simp) [] (totalNeed - flow) with
      | none => none
      | some (path, push) =>
        if hpush : push > 0 then
          let net' := applyAugmentPath net hnet push path
          have hnet' : net'.Valid := applyAugmentPath_valid net hnet push path
          have h2' : 2 ≤ net'.numNodes := (applyAugmentPath_numNodes net hnet push path).symm ▸ h2
          augmentFlowLoop totalNeed (flow + push) (totalCost + Int.ofNat push * sinkDist)
            net' hnet' h2'
        else none
  else
    some (totalCost, net)
termination_by totalNeed - flow

theorem augmentFlowLoop_edges_size (totalNeed flow : Nat) (totalCost : Int)
    (net : FlowNet) (hnet : net.Valid) (h2 : 2 ≤ net.numNodes)
    (cost : Int) (netOut : FlowNet)
    (h : augmentFlowLoop totalNeed flow totalCost net hnet h2 = some (cost, netOut)) :
    netOut.edges.size = net.edges.size := by
  unfold augmentFlowLoop at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · have ih := augmentFlowLoop_edges_size totalNeed _ _ _ _ _ cost netOut h
          rw [ih, applyAugmentPath_edges_size]
        · cases h
  · injection h with hpair
    cases hpair
    rfl
termination_by totalNeed - flow

def extractBucketRow (cap : Nat) (bteRow : Array (Option Nat)) (edges : Array FlowEdge)
    (hbteRow : bteRow.size = 6)
    (hidx : ∀ t (ht : t < bteRow.size), ∀ eIdx, bteRow[t]'ht = some eIdx → eIdx < edges.size)
    (t : Nat) (row : Array Nat) (hrow : row.size = 6) : Array Nat :=
  if ht : t < 6 then
    have htBte : t < bteRow.size := hbteRow.symm ▸ ht
    match hopt : bteRow[t]'htBte with
    | none => extractBucketRow cap bteRow edges hbteRow hidx (t + 1) row hrow
    | some eIdx =>
      have he : eIdx < edges.size := hidx t htBte eIdx hopt
      let row' := row.set t (cap - (edges[eIdx]'he).cap) (hrow.symm ▸ ht)
      extractBucketRow cap bteRow edges hbteRow hidx (t + 1) row' (by simp [row', hrow])
  else row
termination_by 6 - t

def extractBucketAssignsLoop (buckets : Array SingleBucket)
    (bte : Array (Array (Option Nat))) (edges : Array FlowEdge)
    (hbte : bte.size = buckets.size)
    (hbteRows : ∀ j (hj : j < bte.size),
      (bte[j]'hj).size = 6 ∧
      ∀ t (ht : t < (bte[j]'hj).size), ∀ eIdx, (bte[j]'hj)[t]'ht = some eIdx → eIdx < edges.size)
    (k : Nat) (assigns : Array (Array Nat)) : Array (Array Nat) :=
  if hk : k < buckets.size then
    have hkBte : k < bte.size := hbte.symm ▸ hk
    let cap := (buckets[k]'hk).cap
    let bteRow := bte[k]'hkBte
    have hrowProps := hbteRows k hkBte
    let row := extractBucketRow cap bteRow edges hrowProps.1 hrowProps.2 0 (Array.replicate 6 0) (by simp)
    extractBucketAssignsLoop buckets bte edges hbte hbteRows (k + 1) (assigns.push row)
  else assigns
termination_by buckets.size - k

/-- Build the initial 6-mana-type min-cost max-flow network together with the
bucket→mana edge index table `bucketTypeEdges`. -/
def buildSingleUnitFlowNet (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat)) (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    (genericNeed totalNeed : Nat)
    (anyColor : Bool := false) (wildMask : Nat := 0) :
    FlowNet × Array (Array (Option Nat)) :=
  let numBuckets := buckets.size
  let numHybs := hybrids.size
  let hybBase : Nat := 8 + numBuckets
  let genNode : Nat := hybBase + numHybs
  let numNodes : Nat := if genericNeed > 0 then genNode + 1 else genNode
  have hBds := flowNumNodes_bounds numBuckets numHybs genericNeed
  have h8 : 8 ≤ numNodes := hBds.1
  have hb8 : 8 + numBuckets ≤ numNodes := hBds.2.1
  have hhybBd : hybBase + numHybs ≤ numNodes := hBds.2.2.1
  have hgenBd : genericNeed > 0 → genNode < numNodes := hBds.2.2.2
  let net0 := FlowNet.empty numNodes
  let net1 := buildPoolEdges basePoolVec hpool 0 net0 (FlowNet.empty_valid numNodes) h8
  have hnum1 : net1.numNodes = numNodes := buildPoolEdges_numNodes ..
  have hnet1 : net1.Valid := buildPoolEdges_valid ..
  let bte0 : Array (Array (Option Nat)) := Array.replicate numBuckets (Array.replicate 6 none)
  let res2 := buildBucketEdges numNodes buckets 0 net1 hnet1 hnum1 hb8 bte0 (by simp [bte0, numBuckets])
  let net2 := res2.1
  let bte := res2.2
  have hProps2 := buildBucketEdges_props numNodes buckets 0 net1 hnet1 hnum1 hb8 bte0
    (by simp [bte0, numBuckets]) (emptyBteRows_valid numBuckets net1.edges.size)
  have hnum2 : net2.numNodes = numNodes := hProps2.1
  let net3 := buildWildEdges totalNeed anyColor wildMask 0 net2 hProps2.2.1 (hnum2.symm ▸ h8)
  have hProps3 := buildWildEdges_props totalNeed anyColor wildMask 0 net2 hProps2.2.1 (hnum2.symm ▸ h8)
  have hnum3 : net3.numNodes = numNodes := hProps3.1.trans hnum2
  let net4 := buildFixedDemandEdges fixedNeed hfixed 0 net3 hProps3.2.1 (hnum3.symm ▸ h8)
  have hProps4 := buildFixedDemandEdges_props fixedNeed hfixed 0 net3 hProps3.2.1 (hnum3.symm ▸ h8)
  have hnum4 : net4.numNodes = numNodes := hProps4.1.trans hnum3
  let net5 := buildHybridDemandEdges hybBase hybrids hhyb 0 net4 hProps4.2.1
    (hnum4.symm ▸ h8) (hnum4.symm ▸ hhybBd)
  have hProps5 := buildHybridDemandEdges_props hybBase hybrids hhyb 0 net4 hProps4.2.1
    (hnum4.symm ▸ h8) (hnum4.symm ▸ hhybBd)
  have hnum5 : net5.numNodes = numNodes := hProps5.1.trans hnum4
  let net6 := buildGenericDemandEdges genNode genericNeed net5 hProps5.2.1
    (hnum5.symm ▸ h8) (fun hpos => hnum5.symm ▸ hgenBd hpos)
  (net6, bte)

theorem buildSingleUnitFlowNet_props (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat)) (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    (genericNeed totalNeed : Nat)
    (anyColor : Bool := false) (wildMask : Nat := 0) :
    let res := buildSingleUnitFlowNet basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
      genericNeed totalNeed anyColor wildMask
    let numNodes := if genericNeed > 0 then 8 + buckets.size + hybrids.size + 1
      else 8 + buckets.size + hybrids.size
    res.1.numNodes = numNodes ∧
    res.1.Valid ∧
    res.2.size = buckets.size ∧
    (∀ j (hj : j < res.2.size),
      (res.2[j]'hj).size = 6 ∧
      ∀ t (ht : t < (res.2[j]'hj).size), ∀ eIdx, (res.2[j]'hj)[t]'ht = some eIdx →
        eIdx < res.1.edges.size) := by
  unfold buildSingleUnitFlowNet
  dsimp only
  let numNodes : Nat := if genericNeed > 0 then 8 + buckets.size + hybrids.size + 1
    else 8 + buckets.size + hybrids.size
  have hBds := flowNumNodes_bounds buckets.size hybrids.size genericNeed
  have h8 : 8 ≤ numNodes := hBds.1
  have hb8 : 8 + buckets.size ≤ numNodes := hBds.2.1
  have hhybBd : 8 + buckets.size + hybrids.size ≤ numNodes := hBds.2.2.1
  have hgenBd : genericNeed > 0 → 8 + buckets.size + hybrids.size < numNodes := hBds.2.2.2
  let net1 := buildPoolEdges basePoolVec hpool 0 (FlowNet.empty numNodes) (FlowNet.empty_valid numNodes) h8
  have hnum1 : net1.numNodes = numNodes := buildPoolEdges_numNodes ..
  have hnet1 : net1.Valid := buildPoolEdges_valid ..
  let bte0 : Array (Array (Option Nat)) := Array.replicate buckets.size (Array.replicate 6 none)
  let res2 := buildBucketEdges numNodes buckets 0 net1 hnet1 hnum1 hb8 bte0 (by simp [bte0])
  have hProps2 := buildBucketEdges_props numNodes buckets 0 net1 hnet1 hnum1 hb8 bte0
    (by simp [bte0]) (emptyBteRows_valid buckets.size net1.edges.size)
  have hnum2 : res2.1.numNodes = numNodes := hProps2.1
  let net3 := buildWildEdges totalNeed anyColor wildMask 0 res2.1 hProps2.2.1 (hnum2.symm ▸ h8)
  have hProps3 := buildWildEdges_props totalNeed anyColor wildMask 0 res2.1 hProps2.2.1 (hnum2.symm ▸ h8)
  have hnum3 : net3.numNodes = numNodes := hProps3.1.trans hnum2
  let net4 := buildFixedDemandEdges fixedNeed hfixed 0 net3 hProps3.2.1 (hnum3.symm ▸ h8)
  have hProps4 := buildFixedDemandEdges_props fixedNeed hfixed 0 net3 hProps3.2.1 (hnum3.symm ▸ h8)
  have hnum4 : net4.numNodes = numNodes := hProps4.1.trans hnum3
  let net5 := buildHybridDemandEdges (8 + buckets.size) hybrids hhyb 0 net4 hProps4.2.1
    (hnum4.symm ▸ h8) (hnum4.symm ▸ hhybBd)
  have hProps5 := buildHybridDemandEdges_props (8 + buckets.size) hybrids hhyb 0 net4 hProps4.2.1
    (hnum4.symm ▸ h8) (hnum4.symm ▸ hhybBd)
  have hnum5 : net5.numNodes = numNodes := hProps5.1.trans hnum4
  have hProps6 := buildGenericDemandEdges_props (8 + buckets.size + hybrids.size) genericNeed net5 hProps5.2.1
    (hnum5.symm ▸ h8) (fun hpos => hnum5.symm ▸ hgenBd hpos)
  have hGrow : res2.1.edges.size ≤
      (buildGenericDemandEdges (8 + buckets.size + hybrids.size) genericNeed net5 hProps5.2.1
        (hnum5.symm ▸ h8) (fun hpos => hnum5.symm ▸ hgenBd hpos)).edges.size :=
    Nat.le_trans hProps3.2.2 (Nat.le_trans hProps4.2.2 (Nat.le_trans hProps5.2.2 hProps6.2.2))
  refine ⟨hProps6.1.trans hnum5, hProps6.2.1, hProps2.2.2.2.1, fun j hj => ?_⟩
  exact ⟨(hProps2.2.2.2.2 j hj).1, fun t ht eIdx heq =>
    Nat.lt_of_lt_of_le ((hProps2.2.2.2.2 j hj).2 t ht eIdx heq) hGrow⟩

/-- Compact 6-mana-type min-cost max-flow solver for single-unit source buckets
plus an initial spendable mana vector, returning `(minCost, bucketTypeFlows)`
when the full demand is satisfiable. -/
def solveSingleUnitFlow (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket)
    (fixedNeed : ManaVec) (hfixed : fixedNeed.Valid)
    (hybrids : Array (Nat × Nat × Nat)) (hhyb : ∀ h ∈ hybrids, h.1 < 6 ∧ h.2.1 < 6)
    (genericNeed : Nat)
    (anyColor : Bool := false) (wildMask : Nat := 0) :
    Option (Int × Array (Array Nat)) :=
  let hybTotal := hybrids.foldl (fun acc (_, _, c) => acc + c) 0
  let totalNeed := manaVecTotal fixedNeed hfixed + hybTotal + genericNeed
  if totalNeed == 0 then
    some (0, Array.replicate buckets.size (Array.replicate 6 0))
  else
    let bucketSupply := buckets.foldl (fun acc b => acc + b.cap) 0
    if manaVecTotal basePoolVec hpool + bucketSupply < totalNeed then
      none
    else if hybrids.isEmpty && manaVecGe basePoolVec fixedNeed hpool hfixed &&
        manaVecTotal basePoolVec hpool ≥ totalNeed then
      some (0, Array.replicate buckets.size (Array.replicate 6 0))
    else
      let initRes :=
        buildSingleUnitFlowNet basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
          genericNeed totalNeed anyColor wildMask
      let netInit := initRes.1
      let bte := initRes.2
      have hInit :=
        buildSingleUnitFlowNet_props basePoolVec hpool buckets fixedNeed hfixed hybrids hhyb
          genericNeed totalNeed anyColor wildMask
      have h2 : 2 ≤ netInit.numNodes :=
        hInit.1.symm ▸ Nat.le_trans (by decide) (flowNumNodes_bounds buckets.size hybrids.size genericNeed).1
      match hloop : augmentFlowLoop totalNeed 0 0 netInit hInit.2.1 h2 with
      | none => none
      | some (totalCost, netFinal) =>
        have hSzEq : netFinal.edges.size = netInit.edges.size :=
          augmentFlowLoop_edges_size totalNeed 0 0 netInit hInit.2.1 h2 totalCost netFinal hloop
        have hbteFinal : ∀ j (hj : j < bte.size),
            (bte[j]'hj).size = 6 ∧
            ∀ t (ht : t < (bte[j]'hj).size), ∀ eIdx, (bte[j]'hj)[t]'ht = some eIdx →
              eIdx < netFinal.edges.size := fun j hj =>
          ⟨(hInit.2.2.2 j hj).1, fun t ht eIdx heq =>
            hSzEq.symm ▸ (hInit.2.2.2 j hj).2 t ht eIdx heq⟩
        let assigns := extractBucketAssignsLoop buckets bte netFinal.edges hInit.2.2.1 hbteFinal 0 #[]
        some (totalCost, assigns)

/-! ### Twobrid Branching, Multiset Enumeration & Suffix Sums -/

private def foldNatRange {α : Type} (n : Nat) (init : α) (stop : α → Bool)
    (f : Nat → α → α) : α :=
  let rec loop (i : Nat) (acc : α) : α :=
    if stop acc then acc
    else if h : i < n then loop (i + 1) (f i acc)
    else acc
  termination_by n - i
  loop 0 init

/-- Solve `ParsedManaCost` (including any `{2/c}` twobrid choices) over
`basePoolVec` and `buckets`. When `findMinCost = false`, returns immediately on
the first feasible twobrid split. -/
def solveFlowForParsedCost (basePoolVec : ManaVec) (hpool : basePoolVec.Valid)
    (buckets : Array SingleBucket) (pc : ParsedManaCost) (hpc : pc.Valid)
    (findMinCost : Bool := false) : Option (Int × Array (Array Nat)) :=
  if pc.twobrids.isEmpty then
    solveSingleUnitFlow basePoolVec hpool buckets pc.fixedNeed hpc.1 pc.hybrids hpc.2.1
      pc.genericNeed (anyColor := pc.anyColor) (wildMask := pc.wildMask)
  else
    let maxSupply := manaVecTotal basePoolVec hpool + buckets.foldl (fun acc b => acc + b.cap) 0
    let hybTotal := pc.hybrids.foldl (fun acc (_, _, c) => acc + c) 0
    let rec go (idx : Nat) (curFixed : ManaVec) (hfixed : curFixed.Valid) (curGen : Nat)
        (best? : Option (Int × Array (Array Nat))) :
        Option (Int × Array (Array Nat)) :=
      if !findMinCost && best?.isSome then best?
      else if hidx : idx < pc.twobrids.size then
        let tb := pc.twobrids[idx]'hidx
        let cIdx := tb.1
        let cnt := tb.2
        have hcIdx : cIdx < 6 := hpc.2.2 tb (Array.getElem_mem hidx)
        let remMinTb :=
          (pc.twobrids.extract (idx + 1) pc.twobrids.size).foldl (fun acc (_, m) => acc + m) 0
        foldNatRange (cnt + 1) best? (fun acc => !findMinCost && acc.isSome) fun offset acc =>
          let paidColored := cnt - offset
          let paidGeneric := offset * 2
          let nextFixed := manaVecAddAt curFixed hfixed cIdx hcIdx paidColored
          have hnextFixed := manaVecAddAt_valid curFixed hfixed cIdx hcIdx paidColored
          let nextGen := curGen + paidGeneric
          if manaVecTotal nextFixed hnextFixed + hybTotal + nextGen + remMinTb ≤ maxSupply then
            go (idx + 1) nextFixed hnextFixed nextGen acc
          else acc
      else
        match solveSingleUnitFlow basePoolVec hpool buckets curFixed hfixed pc.hybrids hpc.2.1
            curGen (anyColor := pc.anyColor) (wildMask := pc.wildMask) with
        | none => best?
        | some sol@(c, _) =>
          match best? with
          | none => some sol
          | some (bc, _) => if c < bc then some sol else best?
    termination_by pc.twobrids.size - idx
    go 0 pc.fixedNeed hpc.1 pc.genericNeed none

/-- Enumerate multiset distributions of `total` identical branching multi-unit
sources across `vecs` (`0 < vecs.size`, every `v ∈ vecs` valid), invoking
`onLeaf addVec haddValid counts hcountsSize acc` until `isDone acc` holds. -/
def foldMultisetVecs {α : Type} (vecs : Array ManaVec)
    (hvecs : 0 < vecs.size) (hvalid : ∀ v ∈ vecs, v.Valid) (total : Nat)
    (init : α) (isDone : α → Bool)
    (onLeaf : (v : ManaVec) → v.Valid → (counts : Array Nat) → counts.size = vecs.size → α → α) :
    α :=
  let rec go (vIdx : Nat) (hvIdx : vIdx < vecs.size) (rem : Nat)
      (curVec : ManaVec) (hcur : curVec.Valid)
      (counts : Array Nat) (hcnt : counts.size = vIdx) (acc : α) : α :=
    if isDone acc then acc
    else
      let v := vecs[vIdx]'hvIdx
      have hv : v.Valid := hvalid v (Array.getElem_mem hvIdx)
      if hnext : vIdx + 1 < vecs.size then
        foldNatRange (rem + 1) acc isDone fun take a =>
          let nextVec := manaVecAddScaled curVec v hcur hv take
          go (vIdx + 1) hnext (rem - take) nextVec
            (manaVecAddScaled_valid curVec v hcur hv take)
            (counts.push take) (by simp [hcnt]) a
      else
        let finalVec := manaVecAddScaled curVec v hcur hv rem
        onLeaf finalVec (manaVecAddScaled_valid curVec v hcur hv rem)
          (counts.push rem) (by simp [hcnt]; omega) acc
  termination_by vecs.size - vIdx
  go 0 hvecs total manaVecZero manaVecZero_valid #[] rfl init

/-- Build suffix sums `out[i] = ∑_{j=i}^{n-1} f j` of size `n + 1`. -/
def buildSuffixSums (n : Nat) (f : (i : Nat) → i < n → Nat) : Array Nat :=
  let rec go (i : Nat) (hi : i ≤ n) (out : Array Nat) (hout : out.size = n + 1) : Array Nat :=
    match i, hi with
    | 0, _ => out
    | k + 1, hk =>
      have hkLt : k < n := by omega
      have hkOut : k < out.size := by omega
      have hk1Out : k + 1 < out.size := by omega
      let out' := out.set k (f k hkLt + out[k + 1]'hk1Out) hkOut
      go k (by omega) out' (by simp [out', hout])
  go n (Nat.le_refl n) (Array.replicate (n + 1) 0) (by simp)

theorem buildSuffixSums_size (n : Nat) (f : (i : Nat) → i < n → Nat) :
    (buildSuffixSums n f).size = n + 1 := by
  unfold buildSuffixSums
  suffices ∀ (i : Nat) (hi : i ≤ n) (out : Array Nat) (hout : out.size = n + 1),
      (buildSuffixSums.go n f i hi out hout).size = n + 1 from
    this n (Nat.le_refl n) (Array.replicate (n + 1) 0) (by simp)
  intro i
  induction i with
  | zero => intro hi out hout; exact hout
  | succ k ih =>
    intro hk out hout
    exact ih (by omega) _ (by simp [hout])

/-! ### Binary-Search Drivers for `maxAffordableX` (CR 107.3a) -/

/-- Exponentially bracket an unpayable upper bound `hi ≤ probeCap` starting from `lo < hi`. -/
def bracketMaxTrue (canPayAt : Nat → Bool) (probeCap lo hi : Nat) (hhiPos : 0 < hi) : Nat × Nat :=
  if h : hi < probeCap ∧ canPayAt hi = true then
    let nextHi := min probeCap (hi * 2)
    have hlt : hi < nextHi := by omega
    bracketMaxTrue canPayAt probeCap hi nextHi (by omega)
  else
    (lo, hi)
termination_by probeCap - hi

/-- Binary search the largest `x ∈ [lo, hi)` satisfying `canPayAt x = true`. -/
def bsearchMaxTrue (canPayAt : Nat → Bool) (lo hi : Nat) : Nat :=
  if h : lo + 1 < hi then
    let mid := lo + (hi - lo) / 2
    if canPayAt mid then
      bsearchMaxTrue canPayAt mid hi
    else
      bsearchMaxTrue canPayAt lo mid
  else
    lo
termination_by hi - lo

/-- Total exponential-bracketing + binary-search driver for `maxAffordableX`. -/
def maxAffordableXSearch (canPayAt : Nat → Bool) (probeCap : Nat) : Nat :=
  if !canPayAt 0 then
    0
  else
    let (lo, hi) := bracketMaxTrue canPayAt probeCap 0 1 (by omega)
    if hi == probeCap && canPayAt probeCap then
      probeCap
    else
      bsearchMaxTrue canPayAt lo hi

end Game
end Mtg.Engine
