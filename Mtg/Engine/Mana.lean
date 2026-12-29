import Mtg.Engine.Card.ManaTypes

/-!
# Mana (CR 106, 107.4, 202)

Mana is the primary resource in the game. There are six types of mana: the
five colors and colorless (CR 106.1b). Players spend mana to pay costs.
Layer-0 runtime mana types (`ManaType`, `ManaOutput`, `ManaObjectPred`,
`ManaAbilityPred`, `SpellRiderSpec`, `ManaSpend`, `ManaSpendRestriction`)
live in `Mtg.Engine.Card.ManaTypes` and are re-exported here alongside
`ManaCost` and `ManaPool`; symbolic `ManaSpec` / `ManaPoolPalette` live in
`Mtg.Engine.Card.ManaSpec` above `Mtg.Engine.Card.Expr`.
-/

namespace Mtg.Engine

/-- A symbol that can appear in a mana cost (subset of CR 107.4). -/
inductive ManaSymbol where
  /-- Generic mana in costs, payable with any type (CR 107.4b). -/
  | generic (n : Nat)
  /-- One mana of a specific color (CR 107.4a). -/
  | colored (color : Color)
  /-- The colorless mana symbol `{C}` (CR 107.4c). -/
  | colorless
  /-- A monocolored hybrid symbol `{A/B}` (CR 107.4e). Payable with either color. -/
  | hybrid (a b : Color)
  /-- A colorless/colored hybrid symbol `{C/W}`, `{C/U}`, `{C/B}`, `{C/R}`, or `{C/G}`
  (CR 107.4e, e.g. Ulalek, Fused Atrocity). Payable with `{C}` or one mana of `color`.
  Mana value is 1; contributes `color` to object color (CR 202.2). -/
  | colorlessHybrid (color : Color)
  /-- A monocolored hybrid with generic mana `{2/C}` (CR 107.4e). Payable with
  two mana of any type, or one mana of `c`. Mana value is 2. -/
  | twobrid (c : Color)
  /-- A Phyrexian mana symbol `{C/P}` (CR 107.4f). Payable with one mana of `color`
  or 2 life. Mana value is 1. -/
  | phyrexian (color : Color)
  /-- A hybrid Phyrexian mana symbol `{A/B/P}` (CR 107.4f, e.g. *Lukka, Bound to Ruin*,
  *Nahiri, the Unforgiving*). Payable with one mana of color `a`, one mana of color `b`,
  or 2 life. Mana value is 1; contributes both `a` and `b` to object color (CR 202.2). -/
  | hybridPhyrexian (a b : Color)
  /-- Colorless Phyrexian mana `{C/P}` (MB2 playtest *Kozilek, Compleated*). Payable
  with `{C}` or 2 life. Mana value is 1. -/
  | phyrexianColorless
  /-- Snow mana `{S}` (CR 107.4h). Payable with one mana produced by a snow source.
  Mana value is 1. -/
  | snow
  /-- Land-drop cost symbol `{D}` (MB2 playtest *Boulder Jockey*). Payable by giving up
  one potential land drop this turn. Mana value is 0. -/
  | landDrop
  /-- Legendary-source mana `{L}` (MB2 playtest *Keeper of the Crown*). Payable with one
  mana produced by a legendary source. Mana value is 1. -/
  | legendary
  /-- The variable symbol `{X}` (CR 107.3). Treated as 0 off the stack (CR 107.3g). -/
  | x
deriving DecidableEq, Repr, Inhabited

namespace ManaSymbol

def toNotation : ManaSymbol → String
  | .generic n => s!"\{{n}}"
  | .colored c => s!"\{{c.letter}}"
  | .colorless => "{C}"
  | .hybrid a b => s!"\{{a.letter}/{b.letter}}"
  | .colorlessHybrid c => s!"\{C/{c.letter}}"
  | .twobrid c => s!"\{2/{c.letter}}"
  | .phyrexian c => s!"\{{c.letter}/P}"
  | .hybridPhyrexian a b => s!"\{{a.letter}/{b.letter}/P}"
  | .phyrexianColorless => "{C/P}"
  | .snow => "{S}"
  | .landDrop => "{D}"
  | .legendary => "{L}"
  | .x => "{X}"

/-- Color contributed by this symbol to an object’s color (CR 202.2). -/
def colorContribution : ManaSymbol → ColorSet
  | .colored c => ColorSet.singleton c
  | .hybrid a b | .hybridPhyrexian a b => ColorSet.singleton a |>.union (ColorSet.singleton b)
  | .colorlessHybrid c => ColorSet.singleton c
  | .twobrid c => ColorSet.singleton c
  | .phyrexian c => ColorSet.singleton c
  | .generic _ | .colorless | .phyrexianColorless | .snow | .landDrop | .legendary | .x => ColorSet.empty

instance : ToString ManaSymbol where
  toString := toNotation

end ManaSymbol

/-- A mana cost printed on a card (CR 202). -/
structure ManaCost where
  symbols : Array ManaSymbol
deriving DecidableEq, BEq, Repr, Inhabited

namespace ManaCost

def empty : ManaCost := { symbols := #[] }

/-- The payable zero mana cost `{0}` (CR 107.4d / 118.5). Distinct from
`empty`, which is no mana cost and cannot be paid (CR 202.1b / 118.6). -/
def zero : ManaCost := { symbols := #[.generic 0] }

def ofGeneric (n : Nat) : ManaCost :=
  if n == 0 then empty else { symbols := #[.generic n] }

def ofColor (c : Color) : ManaCost :=
  { symbols := #[.colored c] }

def ofGenericAndColor (n : Nat) (c : Color) : ManaCost :=
  if n == 0 then ofColor c
  else { symbols := #[.generic n, .colored c] }

def ofColors (cs : List Color) : ManaCost :=
  { symbols := cs.toArray.map ManaSymbol.colored }

def ofGenericAndColors (n : Nat) (cs : List Color) : ManaCost :=
  let colored := cs.toArray.map ManaSymbol.colored
  if n == 0 then { symbols := colored }
  else { symbols := #[.generic n] ++ colored }

/-- One monocolored hybrid symbol `{a/b}` (CR 107.4e). -/
def ofHybrid (a b : Color) : ManaCost :=
  { symbols := #[.hybrid a b] }

/-- `{n}` followed by `count` copies of `{a/b}`. -/
def ofGenericAndHybrids (n : Nat) (a b : Color) (count : Nat := 1) : ManaCost :=
  let hybrids := Array.replicate count (ManaSymbol.hybrid a b)
  if n == 0 then { symbols := hybrids }
  else { symbols := #[.generic n] ++ hybrids }

/-- Mana value is the total amount of mana in a mana cost (CR 202.3). `{X}` is 0. -/
def manaValue (cost : ManaCost) : Nat :=
  cost.symbols.foldl
    (fun acc s =>
      match s with
      | .generic n => acc + n
      | .colored _ => acc + 1
      | .colorless => acc + 1
      | .hybrid _ _ | .hybridPhyrexian _ _ => acc + 1
      | .colorlessHybrid _ => acc + 1
      | .twobrid _ => acc + 2
      | .phyrexian _ | .phyrexianColorless | .snow | .legendary => acc + 1
      | .landDrop | .x => acc)
    0

/-- Convert colored, colorless, hybrid, twobrid, and Phyrexian mana symbols to `{1}` each
while preserving `{X}`, `{S}` (snow), and legendary mana symbols (CR 106.1b / 107.3 /
107.4e–h / 118.14 / 609.4b: snow is not a type of mana, so spending mana as though it were
mana of any type/color does not remove `{S}` requirements). -/
def asAnyMana (cost : ManaCost) : ManaCost :=
  if cost.symbols.isEmpty then empty
  else
    let gen := cost.symbols.foldl
      (fun acc s =>
        match s with
        | .generic n => acc + n
        | .colored _ | .colorless | .hybrid _ _ | .hybridPhyrexian _ _ | .colorlessHybrid _ | .twobrid _ | .phyrexian _
        | .phyrexianColorless => acc + 1
        | .landDrop | .x | .snow | .legendary => acc)
      0
    let xs := cost.symbols.filter (· == .x)
    let nonType := cost.symbols.filter fun
      | .snow | .legendary => true
      | _ => false
    if gen == 0 && xs.isEmpty && nonType.isEmpty then zero
    else if gen == 0 then { symbols := xs ++ nonType }
    else { symbols := xs ++ #[.generic gen] ++ nonType }

/-- Whether paying this cost requires spending mana (CR 601.2g). `{X}` is 0 until chosen. -/
def includesManaPayment (cost : ManaCost) : Bool :=
  cost.manaValue > 0

/-- Whether this cost still has an unsubstituted `{X}` (CR 107.3a / 601.2b). -/
def containsX (cost : ManaCost) : Bool :=
  cost.symbols.any (fun
    | .x => true
    | _ => false)

/-- Replace each `{X}` with `{x}` generic mana. `{X}` chosen as 0 is dropped
(CR 107.3a / 107.3c). -/
def substituteX (cost : ManaCost) (x : Nat) : ManaCost :=
  { symbols := cost.symbols.foldl (fun acc s =>
      match s with
      | .x => if x == 0 then acc else acc.push (.generic x)
      | _ => acc.push s) (#[] : Array ManaSymbol) }

/-- How many dedicated `{C}` mana symbols of color `c` appear in this cost.
Hybrid symbols are not counted; use `symbolsIncludingColor` for Zemo's
boast and similar “black mana symbols” checks (MSH 128). -/
def coloredCount (cost : ManaCost) (c : Color) : Nat :=
  cost.symbols.foldl
    (fun n s =>
      match s with
      | .colored d => if d == c then n + 1 else n
      | .generic _ | .colorless | .hybrid _ _ | .hybridPhyrexian _ _ | .colorlessHybrid _ | .twobrid _ | .phyrexian _
      | .phyrexianColorless | .snow | .landDrop | .legendary | .x => n)
    0

/-- How many mana symbols include color `c`, counting `{c}`, `{c/x}` hybrids,
`{2/c}` twobrids, and `{c/P}` Phyrexian symbols (CR 107.4e–f / 700.5 / MSH 128). -/
def symbolsIncludingColor (cost : ManaCost) (c : Color) : Nat :=
  cost.symbols.foldl
    (fun n s =>
      match s with
      | .colored d => if d == c then n + 1 else n
      | .hybrid a b | .hybridPhyrexian a b => if a == c || b == c then n + 1 else n
      | .colorlessHybrid d => if d == c then n + 1 else n
      | .twobrid d => if d == c then n + 1 else n
      | .phyrexian d => if d == c then n + 1 else n
      | .generic _ | .colorless | .phyrexianColorless | .snow | .landDrop | .legendary | .x => n)
    0

/-- How many mana symbols include at least one color in `cols`, counting each
symbol at most once (CR 700.5). When `cols.isColorless`, counts all non-generic,
non-`{X}` mana symbols. -/
def symbolsIncludingColors (cost : ManaCost) (cols : ColorSet) : Nat :=
  if cols.isColorless then
    cost.symbols.foldl
      (fun n s =>
        match s with
        | .colored _ | .colorless | .hybrid _ _ | .hybridPhyrexian _ _ | .colorlessHybrid _ | .twobrid _ | .phyrexian _
        | .phyrexianColorless | .snow | .legendary => n + 1
        | .generic _ | .landDrop | .x => n)
      0
  else
    cost.symbols.foldl
      (fun n s =>
        let sc := s.colorContribution
        let hit := (sc.white && cols.white) || (sc.blue && cols.blue) ||
          (sc.black && cols.black) || (sc.red && cols.red) || (sc.green && cols.green)
        if hit then n + 1 else n)
      0

/-- Color of an object from the colored mana symbols in its mana cost (CR 202.2). -/
def colors (cost : ManaCost) : ColorSet :=
  cost.symbols.foldl (fun acc s => acc.union s.colorContribution) ColorSet.empty

/-- If `original` had a mana cost and `result` has no symbols, the payable cost
is `{0}` rather than an empty (unpayable) cost (CR 107.4d / 118.7 / 202.1b). -/
def afterReduction (original result : ManaCost) : ManaCost :=
  if !original.symbols.isEmpty && result.symbols.isEmpty then zero else result

/-- Total generic mana in this cost. -/
def genericCount (cost : ManaCost) : Nat :=
  cost.symbols.foldl (fun acc s => match s with | .generic n => acc + n | _ => acc) 0

/-- Reduce generic mana in this cost by `n`, dropping a `{0}` generic symbol
(CR 118.7a). Colored symbols are unchanged. -/
def reduceGeneric (cost : ManaCost) (n : Nat) : ManaCost :=
  let rec go (syms : List ManaSymbol) (left : Nat) : List ManaSymbol :=
    match syms with
    | [] => []
    | .generic g :: rest =>
      if left == 0 then .generic g :: go rest 0
      else if left ≥ g then go rest (left - g)
      else
        let g' := g - left
        (if g' == 0 then [] else [.generic g']) ++ go rest 0
    | s :: rest => s :: go rest left
  { symbols := (go cost.symbols.toList n).toArray }

/-- Remove up to `n` symbols of color `c`. Returns the leftover count. -/
def stripColored (cost : ManaCost) (c : Color) (n : Nat) : ManaCost × Nat :=
  let (out, left) := cost.symbols.foldl (fun (acc : Array ManaSymbol × Nat) s =>
    match s with
    | .colored d =>
      if d == c && acc.2 > 0 then (acc.1, acc.2 - 1)
      else (acc.1.push s, acc.2)
    | _ => (acc.1.push s, acc.2)) (#[], n)
  ({ symbols := out }, left)

/-- Remove up to `n` `{C}` symbols. Returns the leftover count. -/
def stripColorless (cost : ManaCost) (n : Nat) : ManaCost × Nat :=
  let (out, left) := cost.symbols.foldl (fun (acc : Array ManaSymbol × Nat) s =>
    match s with
    | .colorless =>
      if acc.2 > 0 then (acc.1, acc.2 - 1)
      else (acc.1.push s, acc.2)
    | _ => (acc.1.push s, acc.2)) (#[], n)
  ({ symbols := out }, left)

/-- Reduce `cost` by `byCost` as a power-up discount (CR 702.193b). Generic
mana in `byCost` reduces generic mana. Colored and colorless mana reduce the
same type; leftover amounts reduce generic. -/
def reduceByCost (cost byCost : ManaCost) : ManaCost :=
  let original := cost
  let rec stripColors (cost : ManaCost) (cs : List Color) (extra : Nat) : ManaCost × Nat :=
    match cs with
    | [] => (cost, extra)
    | c :: rest =>
      let n := byCost.coloredCount c
      let (cost, leftover) := cost.stripColored c n
      stripColors cost rest (extra + leftover)
  let (cost, extraColored) := stripColors cost Color.all 0
  let colorlessN :=
    byCost.symbols.foldl (fun acc s =>
      match s with
      | .colorless => acc + 1
      | _ => acc) 0
  let (cost, extraColorless) := cost.stripColorless colorlessN
  let generic :=
    byCost.symbols.foldl (fun acc s =>
      match s with
      | .generic n => acc + n
      | .hybrid _ _ | .hybridPhyrexian _ _ => acc + 1
      | .colorlessHybrid _ => acc + 1
      | .twobrid _ => acc + 2
      | .phyrexian _ => acc + 1
      | _ => acc) 0
  afterReduction original (cost.reduceGeneric (generic + extraColored + extraColorless))

/-- Backtracking helper for `reduceColoredOnly`: consume remaining per-color
reduction credits `(w, u, b, r, g)` across colored-payable flexible symbols
(`.hybrid`, `.colorlessHybrid`, `.twobrid`, `.phyrexian`) so that the player
achieves the maximum colored reduction without reducing generic mana
(applied at CR 601.2f as a card-text exception to CR 118.7b–c, e.g. Morophon,
the Boundless). -/
private def stripFlexibleColored (syms : List ManaSymbol)
    (w u b r g : Nat) : List ManaSymbol × Nat :=
  let getC : Color → Nat
    | .white => w | .blue => u | .black => b | .red => r | .green => g
  let decC (c : Color) : Nat × Nat × Nat × Nat × Nat :=
    match c with
    | .white => (w - 1, u, b, r, g)
    | .blue => (w, u - 1, b, r, g)
    | .black => (w, u, b - 1, r, g)
    | .red => (w, u, b, r - 1, g)
    | .green => (w, u, b, r, g - 1)
  match syms with
  | [] => ([], 0)
  | s :: rest =>
    match s with
    | .phyrexian c | .colorlessHybrid c | .twobrid c =>
      if getC c > 0 then
        let (w', u', b', r', g') := decC c
        let (rem, n) := stripFlexibleColored rest w' u' b' r' g'
        (rem, n + 1)
      else
        let (rem, n) := stripFlexibleColored rest w u b r g
        (s :: rem, n)
    | .hybrid a b' | .hybridPhyrexian a b' =>
      let hasA := getC a > 0
      let hasB := a != b' && getC b' > 0
      if hasA && hasB then
        let (wa, ua, ba, ra, ga) := decC a
        let (remA, nA) := stripFlexibleColored rest wa ua ba ra ga
        let (wb, ub, bb, rb, gb) := decC b'
        let (remB, nB) := stripFlexibleColored rest wb ub bb rb gb
        if nA ≥ nB then (remA, nA + 1) else (remB, nB + 1)
      else if hasA then
        let (wa, ua, ba, ra, ga) := decC a
        let (remA, nA) := stripFlexibleColored rest wa ua ba ra ga
        (remA, nA + 1)
      else if hasB then
        let (wb, ub, bb, rb, gb) := decC b'
        let (remB, nB) := stripFlexibleColored rest wb ub bb rb gb
        (remB, nB + 1)
      else
        let (rem, n) := stripFlexibleColored rest w u b r g
        (s :: rem, n)
    | _ =>
      let (rem, n) := stripFlexibleColored rest w u b r g
      (s :: rem, n)

/-- Reduce `cost` by the colored mana symbols in `byCost` ONLY, without ever
reducing generic or colorless mana (applied at CR 601.2f as a card-text
exception to CR 118.7b–c, e.g. Morophon, the Boundless).
Strips exact colored symbols first, then applies remaining color credits to
colored halves of hybrid (`{A/B}`), colorless-hybrid (`{C/B}`), twobrid
(`{2/C}`), and Phyrexian (`{C/P}`) symbols. -/
def reduceColoredOnly (cost byCost : ManaCost) : ManaCost :=
  let original := cost
  let (c1, remW) := cost.stripColored .white (byCost.coloredCount .white)
  let (c2, remU) := c1.stripColored .blue (byCost.coloredCount .blue)
  let (c3, remB) := c2.stripColored .black (byCost.coloredCount .black)
  let (c4, remR) := c3.stripColored .red (byCost.coloredCount .red)
  let (c5, remG) := c4.stripColored .green (byCost.coloredCount .green)
  let (syms', _) :=
    if remW + remU + remB + remR + remG == 0 then (c5.symbols.toList, 0)
    else stripFlexibleColored c5.symbols.toList remW remU remB remR remG
  afterReduction original { symbols := syms'.toArray }

/-- Concatenate two mana costs (additional costs such as kicker, CR 601.2f). -/
def addCost (a b : ManaCost) : ManaCost :=
  { symbols := a.symbols ++ b.symbols }

/-- Add `n` generic mana to this cost (CR 601.2b / 601.2f). -/
def addGeneric (cost : ManaCost) (n : Nat) : ManaCost :=
  if n == 0 then cost
  else
    match h : cost.symbols.findIdx? (fun s => match s with | .generic _ => true | _ => false) with
    | some i =>
      have hi : i < cost.symbols.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
      match cost.symbols[i]'hi with
      | .generic g => { symbols := cost.symbols.set i (.generic (g + n)) hi }
      | _ => cost
    | none => { symbols := #[.generic n] ++ cost.symbols }

/-- Number of `{D}` land-drop symbols in `cost` (MB2 playtest *Boulder Jockey*). -/
def landDropCount (cost : ManaCost) : Nat :=
  cost.symbols.foldl (fun n s => match s with | .landDrop => n + 1 | _ => n) 0

/-- Whether this cost contains any Phyrexian mana symbol `{C/P}` or `{A/B/P}` (CR 107.4f). -/
def hasPhyrexian (cost : ManaCost) : Bool :=
  cost.symbols.any (fun | .phyrexian _ | .hybridPhyrexian _ _ | .phyrexianColorless => true | _ => false)

/-- First Phyrexian mana symbol's color in `cost`, if any (CR 107.4f). -/
def firstPhyrexian? (cost : ManaCost) : Option Color :=
  cost.symbols.findSome? (fun | .phyrexian c => some c | _ => none)

/-- First Phyrexian mana symbol in `cost` (`some (some c)` for `{c/P}`, `some none` for `{C/P}`). -/
def firstPhyrexianSymbol? (cost : ManaCost) : Option (Option Color) :=
  cost.symbols.findSome? (fun | .phyrexian c => some (some c) | .phyrexianColorless => some none | _ => none)

/-- First Phyrexian mana symbol in `cost` (`{c/P}`, `{a/b/P}`, or `{C/P}`; CR 107.4f). -/
def firstPhyrexianSym? (cost : ManaCost) : Option ManaSymbol :=
  cost.symbols.findSome? (fun
    | .phyrexian c => some (.phyrexian c)
    | .hybridPhyrexian a b => some (.hybridPhyrexian a b)
    | .phyrexianColorless => some .phyrexianColorless
    | _ => none)

/-- Number of Phyrexian mana symbols (`{C/P}`, `{A/B/P}`) in `cost` (CR 107.4f). -/
def phyrexianCount (cost : ManaCost) : Nat :=
  cost.symbols.foldl (fun n s => match s with | .phyrexian _ | .hybridPhyrexian _ _ | .phyrexianColorless => n + 1 | _ => n) 0

/-- Resolve the first Phyrexian mana symbol in `cost` (CR 107.4f / 601.2b):
if `payLife` is true, drop that symbol (paid with 2 life, preserving `{0}` if
all symbols are dropped); otherwise convert it to `.colored c`, `.hybrid a b`,
or `.colorless` for `{C/P}`. -/
def resolveFirstPhyrexian (cost : ManaCost) (payLife : Bool) : ManaCost :=
  let (out, _) := cost.symbols.foldl (fun (acc : Array ManaSymbol × Bool) s =>
    if !acc.2 then
      match s with
      | .phyrexian c =>
        (if !payLife then acc.1.push (.colored c) else acc.1, true)
      | .hybridPhyrexian a b =>
        (if !payLife then acc.1.push (.hybrid a b) else acc.1, true)
      | .phyrexianColorless =>
        (if !payLife then acc.1.push .colorless else acc.1, true)
      | _ => (acc.1.push s, false)
    else
      (acc.1.push s, true)) (#[], false)
  afterReduction cost { symbols := out }

/-- Convert every `.phyrexian c` to `.colored c`, `.hybridPhyrexian a b` to `.hybrid a b`,
and `.phyrexianColorless` to `.colorless` (CR 107.4f). -/
def phyrexianAsColored (cost : ManaCost) : ManaCost :=
  { symbols := cost.symbols.map (fun
      | .phyrexian c => .colored c
      | .hybridPhyrexian a b => .hybrid a b
      | .phyrexianColorless => .colorless
      | s => s) }

/-- All distinct mana costs obtainable by paying between `0` and `maxLifeSymbols`
Phyrexian symbols with 2 life each and paying the rest with colored/hybrid/colorless mana (CR 107.4f). -/
def phyrexianVariants (cost : ManaCost) (maxLifeSymbols : Nat) : Array ManaCost :=
  let rec go (syms : List ManaSymbol) (lifeRem : Nat) (acc : Array ManaSymbol)
      (out : Array ManaCost) : Array ManaCost :=
    match syms with
    | [] =>
      let mc := afterReduction cost { symbols := acc }
      if out.contains mc then out else out.push mc
    | .phyrexian c :: rest =>
      let out :=
        if lifeRem > 0 then go rest (lifeRem - 1) acc out else out
      go rest lifeRem (acc.push (.colored c)) out
    | .hybridPhyrexian a b :: rest =>
      let out :=
        if lifeRem > 0 then go rest (lifeRem - 1) acc out else out
      go rest lifeRem (acc.push (.hybrid a b)) out
    | .phyrexianColorless :: rest =>
      let out :=
        if lifeRem > 0 then go rest (lifeRem - 1) acc out else out
      go rest lifeRem (acc.push .colorless) out
    | s :: rest =>
      go rest lifeRem (acc.push s) out
  if !cost.hasPhyrexian then #[cost]
  else go cost.symbols.toList maxLifeSymbols #[] #[]

/-- Remove one symbol a convoking creature of `colors` can pay: a colored,
hybrid, twobrid, or Phyrexian symbol of one of its colors, else one generic mana
(CR 702.51a / ruling 865). -/
def convokePayOne (cost : ManaCost) (colors : ColorSet) : Option ManaCost :=
  let syms := cost.symbols
  let without (i : Nat) : Array ManaSymbol := syms.extract 0 i ++ syms.extract (i + 1) syms.size
  let colored := syms.findIdx? (fun s =>
    match s with
    | .colored c => colors.contains c
    | .hybrid a b | .hybridPhyrexian a b => colors.contains a || colors.contains b
    | .colorlessHybrid c => colors.contains c
    | .twobrid c => colors.contains c
    | .phyrexian c => colors.contains c
    | _ => false)
  match colored with
  | some i => some { symbols := without i }
  | none =>
    match h : syms.findIdx? (fun s => match s with | .generic n => n > 0 | _ => false) with
    | some i =>
      have hi : i < syms.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
      match syms[i]'hi with
      | .generic n =>
        if n == 1 then some { symbols := without i }
        else some { symbols := syms.set i (.generic (n - 1)) hi }
      | _ => none
    | none => none

/-- Copy of `cost` with all `{S}` and `{L}` symbols removed (CR 107.4h). -/
def withoutSnowAndLegendary (cost : ManaCost) : ManaCost :=
  { symbols := cost.symbols.filter fun | .snow | .legendary => false | _ => true }

/-- Printed mana symbols (CR 202.1). An empty cost is not `{0}`: lands and
other cards with no mana cost have no symbols, and that cost cannot be paid
(CR 202.1b / 118.6). `{0}` is the generic zero symbol (CR 107.4d). -/
def toNotation (cost : ManaCost) : String :=
  String.join (cost.symbols.toList.map ManaSymbol.toNotation)

instance : ToString ManaCost where
  toString := toNotation

end ManaCost

/-- One unit of mana in a mana pool or mana event, with its type, producing
source, spending restriction, Treasure provenance, and spell riders
(CR 106.1 / 106.6). -/
structure ManaUnit where
  mana : ManaType
  source : Option ObjectId := none
  restriction : Option ManaSpendRestriction := none
  fromTreasure : Bool := false
  fromArtifact : Bool := false
  /-- True when this mana was produced by a creature source (e.g. Inga and Esika). -/
  fromCreature : Bool := false
  /-- True when this mana was produced by a snow source (CR 107.4h `{S}`). -/
  fromSnow : Bool := false
  /-- True when this mana was produced by a legendary source (MB2 playtest `{L}`). -/
  fromLegendary : Bool := false
  /-- Subtypes of the source that produced this mana at the time it was produced (e.g. Desert for Cataclysmic Prospecting). -/
  sourceSubtypes : Array CardSubtype := #[]
  /-- True when this mana was produced by an ability that caused its controller to lose life (*Yawgmoth's Day Planner*). -/
  fromLifeLossAbility : Bool := false
  riders : Array SpellRiderSpec := #[]
  /-- True when this mana isn't lost as steps and phases end until end of turn (CR 106.4 / 500.4). -/
  keepUntilEndOfTurn : Bool := false
  /-- True when this mana isn't lost as steps end during combat until end of combat (CR 702.189a). -/
  keepUntilEndOfCombat : Bool := false
deriving DecidableEq, Inhabited, BEq

namespace ManaUnit

/-- All spell riders carried by `u`, combining explicit `riders` with any riders
attached to `u.restriction` (CR 106.6). -/
def allRiders (u : ManaUnit) : Array SpellRiderSpec :=
  let fromRestr :=
    match u.restriction with
    | some r => r.riders
    | none => #[]
  u.riders.foldl (fun acc r => if acc.contains r then acc else acc.push r) fromRestr

/-- Whether `u` carries spell rider `r` (either directly or on its restriction). -/
def hasRider (u : ManaUnit) (r : SpellRiderSpec) : Bool :=
  u.riders.contains r ||
    match u.restriction with
    | some restr => restr.riders.contains r
    | none => false

end ManaUnit

/-- Unspent mana a player currently has, stored as individual `ManaUnit`s
preserving source, spending-restriction, and rider provenance (CR 106.4 / 106.6). -/
structure ManaPool where
  units : Array ManaUnit := #[]
deriving BEq, DecidableEq, Inhabited

namespace ManaPool

def empty : ManaPool := {}

def isEmpty (p : ManaPool) : Bool :=
  p.units.isEmpty

/-- Enumerate all mana units currently in `p` (CR 106.4). -/
@[inline] def toUnits (p : ManaPool) : Array ManaUnit :=
  p.units

def total (p : ManaPool) : Nat :=
  p.units.size

def countWhere (p : ManaPool) (pred : ManaUnit → Bool) : Nat :=
  p.units.foldl (fun acc u => if pred u then acc + 1 else acc) 0

/-- Remove and return the first element of `xs` satisfying `pred`. -/
def eraseFirst? {α : Type} (xs : Array α) (pred : α → Bool) : Option (Array α × α) :=
  match h : xs.findIdx? pred with
  | some i =>
    have hi : i < xs.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
    some (xs.eraseIdx i hi, xs[i]'hi)
  | none => none

def get (p : ManaPool) (t : ManaType) : Nat :=
  p.countWhere (·.mana == t)

def white (p : ManaPool) : Nat := p.get (.colored .white)
def blue (p : ManaPool) : Nat := p.get (.colored .blue)
def black (p : ManaPool) : Nat := p.get (.colored .black)
def red (p : ManaPool) : Nat := p.get (.colored .red)
def green (p : ManaPool) : Nat := p.get (.colored .green)
def colorless (p : ManaPool) : Nat := p.get .colorless

def set (p : ManaPool) (t : ManaType) (n : Nat) : ManaPool :=
  { units := p.units.filter (·.mana != t) ++ Array.replicate n { mana := t } }

def countRestricted (p : ManaPool) (t : ManaType) (r : ManaSpendRestriction) : Nat :=
  p.countWhere (fun u => u.mana == t && u.restriction == some r)

/-- Restricted Elf-only amount of this type. -/
def getElf (p : ManaPool) (t : ManaType) : Nat := p.countRestricted t .elf
/-- Restricted instant-or-sorcery-only amount of this type. -/
def getInst (p : ManaPool) (t : ManaType) : Nat := p.countRestricted t .instantOrSorcery

/-- Restricted Hero-source amount of this type. -/
def getHero (p : ManaPool) (t : ManaType) : Nat := p.countRestricted t .hero
/-- Restricted Villain-source amount of this type. -/
def getVillain (p : ManaPool) (t : ManaType) : Nat := p.countRestricted t .villain
/-- Restricted creature-source activation amount of this type. -/
def getCreature (p : ManaPool) (t : ManaType) : Nat := p.countRestricted t .creatureSource
/-- Colorless mana that cannot be spent to cast a nonartifact spell (Vibranium tokens). -/
def cantNonartifact (p : ManaPool) : Nat := p.countRestricted .colorless .cantNonartifact

/-- Entries in `p` carrying a spending restriction (CR 106.6). -/
def restrictedEntries (p : ManaPool) : Array (ManaType × ManaSpendRestriction) :=
  p.units.filterMap fun u => u.restriction.map (u.mana, ·)

/-- Mana of this type with no spending restriction (CR 106.6). -/
def unrestricted (p : ManaPool) (t : ManaType) : Nat :=
  p.countWhere fun u => u.mana == t && u.restriction.isNone

/-- Amount of this type that may be spent in `spend` context (CR 106.6). -/
def usable (p : ManaPool) (t : ManaType) (spend : ManaSpend := {}) : Nat :=
  if !spend.allowsManaType t then 0
  else
    p.countWhere fun u =>
      u.mana == t &&
        match u.restriction with
        | none => true
        | some r => r.allows spend

/-- Add one `ManaUnit` to `p` (CR 106.4 / 106.6). -/
def addUnit (p : ManaPool) (u : ManaUnit) : ManaPool :=
  { units := p.units.push u }

/-- Add `units` to `p` in order (CR 106.4 / 106.6). -/
def addUnits (p : ManaPool) (units : Array ManaUnit) : ManaPool :=
  units.foldl addUnit p

/-- Remove one `ManaUnit` from `p` (CR 106.4 / 106.6). Matches `source` when
present; falls back to matching `mana`, `restriction`, and `riders` when
`u.source` is `none`. -/
def removeUnit (p : ManaPool) (u : ManaUnit) : ManaPool :=
  match eraseFirst? p.units (· == u) with
  | some (us, _) => { units := us }
  | none =>
    if u.source.isSome then
      match eraseFirst? p.units (fun u' =>
          u'.mana == u.mana && u'.source == u.source && u'.restriction == u.restriction &&
            u'.riders == u.riders) with
      | some (us, _) => { units := us }
      | none => p
    else
      match eraseFirst? p.units (fun u' =>
          u'.mana == u.mana && u'.restriction == u.restriction && u'.riders == u.riders) with
      | some (us, _) => { units := us }
      | none => p

/-- Remove `units` from `p` in order (CR 106.4 / 106.6). -/
def removeUnits (p : ManaPool) (units : Array ManaUnit) : ManaPool :=
  units.foldl removeUnit p

/-- Add `n` units of mana of type `t` with optional `restriction`, `source`,
Treasure provenance, and `riders` (CR 106.4 / 106.6). -/
def add (p : ManaPool) (t : ManaType) (n : Nat := 1)
    (restriction : Option ManaSpendRestriction := none)
    (source : Option ObjectId := none) (fromTreasure : Bool := false)
    (riders : Array SpellRiderSpec := #[]) (fromArtifact : Bool := false)
    (fromSnow : Bool := false) (fromLegendary : Bool := false)
    (fromCreature : Bool := false) : ManaPool :=
  p.addUnits (Array.replicate n { mana := t, source, restriction, fromTreasure, fromArtifact, fromCreature, fromSnow, fromLegendary, riders })

/-- Try to spend one mana of the given type, returning the updated pool and the
`ManaUnit` spent. Narrow positive restrictions are spent before broad negative
restrictions and unrestricted mana (CR 106.6). -/
def spendOneUnit? (p : ManaPool) (t : ManaType) (spend : ManaSpend := {}) :
    Option (ManaPool × ManaUnit) :=
  if !spend.allowsManaType t then none
  else
    let take (pred : ManaUnit → Bool) : Option (ManaPool × ManaUnit) :=
      (eraseFirst? p.units (fun u => u.mana == t && pred u)).map fun (us, u) => ({ units := us }, u)
    (take fun u => u.restriction == some .cantPayGeneric && !spend.forGeneric)
      <|> (take fun u => match u.restriction with | some r => r.isNarrow && r.allows spend | none => false)
      <|> (take fun u => match u.restriction with | some r => !r.isNarrow && r.allows spend | none => false)
      <|> (take fun u => u.restriction.isNone && (spend.spell || u.riders.contains .copySpellOrAbility) && !u.riders.isEmpty)
      <|> (take fun u => u.restriction.isNone && u.fromTreasure)
      <|> (take fun u => u.restriction.isNone && u.riders.isEmpty)
      <|> (take fun u => u.restriction.isNone)

/-- Try to spend one mana of the given type (CR 106.6). -/
def spendOne? (p : ManaPool) (t : ManaType) (spend : ManaSpend := {}) : Option ManaPool :=
  (p.spendOneUnit? t spend).map Prod.fst

/-- Spend one mana of any type, returning the updated pool and the `ManaUnit`
spent. Narrow restricted mana is spent first, then broad negative restrictions,
then unrestricted mana (preferring rider mana for spells and Treasure-provenance
mana); within each tier colorless precedes WUBRG (CR 106.6). -/
def spendAnyUnit? (p : ManaPool) (spend : ManaSpend := {}) :
    Option (ManaPool × ManaUnit) :=
  let colored : List ManaType :=
    [.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green]
  let order : List ManaType := [.colorless] ++ colored
  let takeFirst (pred : ManaUnit → Bool) : Option (ManaPool × ManaUnit) :=
    order.findSome? fun t =>
      if !spend.allowsManaType t then none
      else (eraseFirst? p.units (fun u => u.mana == t && pred u)).map fun (us, u) => ({ units := us }, u)
  (takeFirst fun u => u.restriction == some .cantPayGeneric && !spend.forGeneric)
    <|> (takeFirst fun u => match u.restriction with | some r => r.isNarrow && r.allows spend | none => false)
    <|> (takeFirst fun u => match u.restriction with | some r => !r.isNarrow && r.allows spend | none => false)
    <|> (takeFirst fun u => u.restriction.isNone && (spend.spell || u.riders.contains .copySpellOrAbility) && !u.riders.isEmpty)
    <|> (takeFirst fun u => u.restriction.isNone && u.fromTreasure)
    <|> (takeFirst fun u => u.restriction.isNone && u.riders.isEmpty)
    <|> (takeFirst fun u => u.restriction.isNone)

/-- Spend one mana unit satisfying `extra` (e.g. `fromSnow` for `{S}`, `fromLegendary` for `{L}`),
respecting `spend` priority tiers (CR 106.6 / 107.4h). -/
def spendOneWhereUnit? (p : ManaPool) (extra : ManaUnit → Bool) (spend : ManaSpend := {}) :
    Option (ManaPool × ManaUnit) :=
  let colored : List ManaType :=
    [.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green]
  let order : List ManaType := [.colorless] ++ colored
  let takeFirst (pred : ManaUnit → Bool) : Option (ManaPool × ManaUnit) :=
    order.findSome? fun t =>
      if !spend.allowsManaType t then none
      else (eraseFirst? p.units (fun u => u.mana == t && extra u && pred u)).map fun (us, u) => ({ units := us }, u)
  (takeFirst fun u => u.restriction == some .cantPayGeneric && !spend.forGeneric)
    <|> (takeFirst fun u => match u.restriction with | some r => r.isNarrow && r.allows spend | none => false)
    <|> (takeFirst fun u => match u.restriction with | some r => !r.isNarrow && r.allows spend | none => false)
    <|> (takeFirst fun u => u.restriction.isNone && (spend.spell || u.riders.contains .copySpellOrAbility) && !u.riders.isEmpty)
    <|> (takeFirst fun u => u.restriction.isNone && u.fromTreasure)
    <|> (takeFirst fun u => u.restriction.isNone && u.riders.isEmpty)
    <|> (takeFirst fun u => u.restriction.isNone)

/-- Spend one mana unit whose color belongs to `cs`, respecting `spend` priority tiers (CR 106.6 / 609.4b). -/
def spendOneOfColors? (p : ManaPool) (cs : ColorSet) (spend : ManaSpend := {}) :
    Option (ManaPool × ManaUnit) :=
  let order : List ManaType :=
    ([Color.white, .blue, .black, .red, .green].filter cs.contains).map ManaType.colored
  let takeFirst (pred : ManaUnit → Bool) : Option (ManaPool × ManaUnit) :=
    order.findSome? fun t =>
      if !spend.allowsManaType t then none
      else (eraseFirst? p.units (fun u => u.mana == t && pred u)).map fun (us, u) => ({ units := us }, u)
  (takeFirst fun u => u.restriction == some .cantPayGeneric && !spend.forGeneric)
    <|> (takeFirst fun u => match u.restriction with | some r => r.isNarrow && r.allows spend | none => false)
    <|> (takeFirst fun u => match u.restriction with | some r => !r.isNarrow && r.allows spend | none => false)
    <|> (takeFirst fun u => u.restriction.isNone && (spend.spell || u.riders.contains .copySpellOrAbility) && !u.riders.isEmpty)
    <|> (takeFirst fun u => u.restriction.isNone && u.fromTreasure)
    <|> (takeFirst fun u => u.restriction.isNone && u.riders.isEmpty)
    <|> (takeFirst fun u => u.restriction.isNone)

/-- Per-type available mana counts used by `coveredMana` and wild backtracking. -/
structure ColorCounts where
  w : Nat := 0
  u : Nat := 0
  b : Nat := 0
  r : Nat := 0
  g : Nat := 0
  c : Nat := 0

def ColorCounts.get (cc : ColorCounts) : Color → Nat
  | .white => cc.w
  | .blue => cc.u
  | .black => cc.b
  | .red => cc.r
  | .green => cc.g

def ColorCounts.getType (cc : ColorCounts) : ManaType → Nat
  | .colored c => cc.get c
  | .colorless => cc.c

def ColorCounts.sub (cc : ColorCounts) (c : Color) (n : Nat) : ColorCounts :=
  match c with
  | .white => { cc with w := cc.w - n }
  | .blue => { cc with u := cc.u - n }
  | .black => { cc with b := cc.b - n }
  | .red => { cc with r := cc.r - n }
  | .green => { cc with g := cc.g - n }

def ColorCounts.subType (cc : ColorCounts) (t : ManaType) (n : Nat) : ColorCounts :=
  match t with
  | .colored c => cc.sub c n
  | .colorless => { cc with c := cc.c - n }

private def usableColorCounts (p : ManaPool) (spend : ManaSpend) : ColorCounts × Nat :=
  let w := p.usable (.colored .white) spend
  let u := p.usable (.colored .blue) spend
  let b := p.usable (.colored .black) spend
  let r := p.usable (.colored .red) spend
  let g := p.usable (.colored .green) spend
  let c := p.usable .colorless spend
  ({ w, u, b, r, g, c }, w + u + b + r + g + c)

/-- Group `.twobrid`, non-degenerate `.hybrid` / `.colorlessHybrid`, and `.generic`
symbols of `cost` for flexible payment and coverage backtracking. -/
def groupFlexibleSymbols (cost : ManaCost) :
    Array (Color × Nat) × Array (ManaType × ManaType × Nat) × Nat :=
  let pushHybrid (hybrids : Array (ManaType × ManaType × Nat)) (a b : ManaType) :
      Array (ManaType × ManaType × Nat) :=
    match h : hybrids.findIdx? (fun (a', b', _) => a' == a && b' == b) with
    | some i =>
      have hi : i < hybrids.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
      let (_, _, k) := hybrids[i]'hi
      hybrids.set i (a, b, k + 1) hi
    | none => hybrids.push (a, b, 1)
  cost.symbols.foldl (fun (twobrids, hybrids, genericNeed) s =>
    match s with
    | .twobrid c =>
      match h : twobrids.findIdx? (fun (c', _) => c' == c) with
      | some i =>
        have hi : i < twobrids.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
        let (_, k) := twobrids[i]'hi
        (twobrids.set i (c, k + 1) hi, hybrids, genericNeed)
      | none => (twobrids.push (c, 1), hybrids, genericNeed)
    | .hybrid a b | .hybridPhyrexian a b =>
      if a != b then (twobrids, pushHybrid hybrids (.colored a) (.colored b), genericNeed)
      else (twobrids, hybrids, genericNeed)
    | .colorlessHybrid c =>
      (twobrids, pushHybrid hybrids .colorless (.colored c), genericNeed)
    | .generic n => (twobrids, hybrids, genericNeed + n)
    | _ => (twobrids, hybrids, genericNeed)) (#[], #[], 0)

/-- Spending priority tier of `u` for `spend` (`none` if forbidden by restriction;
lower tier number is spent first: narrow positive restriction, broad negative
restriction, spell rider, treasure, plain, non-spell rider). -/
def _root_.Mtg.Engine.ManaUnit.spendPriorityTier (u : ManaUnit) (spend : ManaSpend) : Option Nat :=
  if !spend.allowsManaType u.mana then none
  else match u.restriction with
  | some r =>
    if !r.allows spend then none
    else if r.isNarrow then some 0
    else some 1
  | none =>
    if (spend.spell || u.riders.contains .copySpellOrAbility) && !u.riders.isEmpty then some 2
    else if u.fromTreasure then some 3
    else if u.riders.isEmpty then some 4
    else some 5

private structure ColorTiers where
  w : Array (Nat × Bool) := #[]
  u : Array (Nat × Bool) := #[]
  b : Array (Nat × Bool) := #[]
  r : Array (Nat × Bool) := #[]
  g : Array (Nat × Bool) := #[]
  c : Array (Nat × Bool) := #[]

private def ColorTiers.get (ct : ColorTiers) : Color → Array (Nat × Bool)
  | .white => ct.w
  | .blue => ct.u
  | .black => ct.b
  | .red => ct.r
  | .green => ct.g

private def ColorTiers.getType (ct : ColorTiers) : ManaType → Array (Nat × Bool)
  | .colored c => ct.get c
  | .colorless => ct.c

private def ColorTiers.sub (ct : ColorTiers) (c : Color) (n : Nat) : ColorTiers :=
  let drop (arr : Array (Nat × Bool)) := arr.extract n arr.size
  match c with
  | .white => { ct with w := drop ct.w }
  | .blue => { ct with u := drop ct.u }
  | .black => { ct with b := drop ct.b }
  | .red => { ct with r := drop ct.r }
  | .green => { ct with g := drop ct.g }

private def ColorTiers.subType (ct : ColorTiers) (t : ManaType) (n : Nat) : ColorTiers :=
  match t with
  | .colored c => ct.sub c n
  | .colorless => { ct with c := ct.c.extract n ct.c.size }

private def ColorTiers.genericCap (ct : ColorTiers) : Nat := Id.run do
  let mut tot := 0
  for arr in #[ct.w, ct.u, ct.b, ct.r, ct.g, ct.c] do
    for (_, canGen) in arr do
      if canGen then tot := tot + 1
  return tot

private def usableColorTiers (p : ManaPool) (spend : ManaSpend) : ColorTiers × Nat := Id.run do
  let mut w : Array (Nat × Bool) := #[]
  let mut u : Array (Nat × Bool) := #[]
  let mut b : Array (Nat × Bool) := #[]
  let mut r : Array (Nat × Bool) := #[]
  let mut g : Array (Nat × Bool) := #[]
  let mut c : Array (Nat × Bool) := #[]
  let cmpEntry (a b : Nat × Bool) : Bool :=
    if a.1 != b.1 then a.1 < b.1
    else !a.2 && b.2
  for unit in p.units do
    if let some tier := unit.spendPriorityTier spend then
      let canGen := unit.restriction != some .cantPayGeneric
      let entry := (tier, canGen)
      match unit.mana with
      | .colored .white => w := w.push entry
      | .colored .blue => u := u.push entry
      | .colored .black => b := b.push entry
      | .colored .red => r := r.push entry
      | .colored .green => g := g.push entry
      | .colorless => c := c.push entry
  let ct : ColorTiers := {
    w := w.qsort cmpEntry
    u := u.qsort cmpEntry
    b := b.qsort cmpEntry
    r := r.qsort cmpEntry
    g := g.qsort cmpEntry
    c := c.qsort cmpEntry
  }
  return (ct, ct.w.size + ct.u.size + ct.b.size + ct.r.size + ct.g.size + ct.c.size)

private abbrev TierCounts := Nat × Nat × Nat × Nat × Nat

private def singleColorTierCounts (tiers : Array (Nat × Bool)) (k : Nat) (hk : k ≤ tiers.size) : TierCounts :=
  let rec go (i c0 c1 c2 c3 c4 : Nat) : TierCounts :=
    if h : i < k then
      have hi : i < tiers.size := Nat.lt_of_lt_of_le h hk
      match (tiers[i]'hi).1 with
      | 0 => go (i + 1) (c0 + 1) c1 c2 c3 c4
      | 1 => go (i + 1) c0 (c1 + 1) c2 c3 c4
      | 2 => go (i + 1) c0 c1 (c2 + 1) c3 c4
      | 3 => go (i + 1) c0 c1 c2 (c3 + 1) c4
      | 4 => go (i + 1) c0 c1 c2 c3 (c4 + 1)
      | _ => go (i + 1) c0 c1 c2 c3 c4
    else
      (c0, c1, c2, c3, c4)
  termination_by k - i
  go 0 0 0 0 0 0

private def addTierCounts (x y : TierCounts) : TierCounts :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2.1 + y.2.2.2.1, x.2.2.2.2 + y.2.2.2.2)

private def hybridTierCounts (tiersA tiersB : Array (Nat × Bool)) (ka kb : Nat)
    (hka : ka ≤ tiersA.size) (hkb : kb ≤ tiersB.size) : TierCounts :=
  addTierCounts (singleColorTierCounts tiersA ka hka) (singleColorTierCounts tiersB kb hkb)

private def genericTierCounts (ct : ColorTiers) (genNeed : Nat) : TierCounts := Id.run do
  if genNeed == 0 then return (0, 0, 0, 0, 0)
  let mut a0 := 0; let mut a1 := 0; let mut a2 := 0; let mut a3 := 0; let mut a4 := 0
  for arr in #[ct.w, ct.u, ct.b, ct.r, ct.g, ct.c] do
    for (t, canGen) in arr do
      if canGen then
        match t with
        | 0 => a0 := a0 + 1
        | 1 => a1 := a1 + 1
        | 2 => a2 := a2 + 1
        | 3 => a3 := a3 + 1
        | 4 => a4 := a4 + 1
        | _ => pure ()
  let mut rem := genNeed
  let g0 := Nat.min rem a0; rem := rem - g0
  let g1 := Nat.min rem a1; rem := rem - g1
  let g2 := Nat.min rem a2; rem := rem - g2
  let g3 := Nat.min rem a3; rem := rem - g3
  let g4 := Nat.min rem a4
  return (g0, g1, g2, g3, g4)

private def tierCountsGt (x y : TierCounts) : Bool :=
  let (x0, x1, x2, x3, x4) := x
  let (y0, y1, y2, y3, y4) := y
  if x0 != y0 then x0 > y0
  else if x1 != y1 then x1 > y1
  else if x2 != y2 then x2 > y2
  else if x3 != y3 then x3 > y3
  else x4 > y4

private structure FlexiblePayScore where
  tot : TierCounts
  sumJs : Nat
  flex : TierCounts

private def flexiblePayScoreGt (x y : FlexiblePayScore) : Bool :=
  let (xt0, xt1, xt2, xt3, xt4) := x.tot
  let (yt0, yt1, yt2, yt3, yt4) := y.tot
  if xt0 != yt0 then xt0 > yt0
  else if xt1 != yt1 then xt1 > yt1
  else if xt2 != yt2 then xt2 > yt2
  else if xt3 != yt3 then xt3 > yt3
  else if x.sumJs != y.sumJs then x.sumJs > y.sumJs
  else if xt4 != yt4 then xt4 > yt4
  else tierCountsGt x.flex y.flex

private def hybridTierScore (tiersA tiersB : Array (Nat × Bool)) (ka kb : Nat)
    (hka : ka ≤ tiersA.size) (hkb : kb ≤ tiersB.size) :
    Nat × Nat × Nat × Nat × Nat × Nat :=
  let (c0, c1, c2, c3, c4) := hybridTierCounts tiersA tiersB ka kb hka hkb
  (c0, c1, c2, c3, c4, ka)

private def hybridScoreGt (x y : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (x0, x1, x2, x3, x4, x5) := x
  let (y0, y1, y2, y3, y4, y5) := y
  if x0 != y0 then x0 > y0
  else if x1 != y1 then x1 > y1
  else if x2 != y2 then x2 > y2
  else if x3 != y3 then x3 > y3
  else if x4 != y4 then x4 > y4
  else x5 > y5

private def foldRange {α : Type} (n : Nat) (init : α) (f : (i : Nat) → i < n → α → α) : α :=
  let rec go (i : Nat) (acc : α) : α :=
    if h : i < n then go (i + 1) (f i h acc) else acc
  termination_by n - i
  go 0 init

private theorem foldRange_inv {α : Type} {P : α → Prop} (n : Nat) (init : α)
    (f : (i : Nat) → i < n → α → α)
    (hinit : P init) (hstep : ∀ i (hi : i < n) a, P a → P (f i hi a)) :
    P (foldRange n init f) := by
  let rec goInv (i : Nat) (acc : α) (hacc : P acc) : P (foldRange.go n f i acc) := by
    unfold foldRange.go
    split
    · next hi => exact goInv (i + 1) (f i hi acc) (hstep i hi acc hacc)
    · exact hacc
  termination_by n - i
  exact goInv 0 init hinit

private theorem array_foldl_inv {α β : Type} {P : β → Prop} (xs : Array α) (f : β → α → β)
    (init : β) (hinit : P init) (hstep : ∀ b a, P b → P (f b a)) :
    P (xs.foldl f init) := by
  rw [← Array.foldl_toList]
  have hgo : ∀ (l : List α) (acc : β), P acc → P (l.foldl f acc) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x rest ih =>
      intro acc h
      exact ih (f acc x) (hstep acc x h)
  exact hgo xs.toList init hinit

private def solveHybridsPayAux (hybrids : List (ManaType × ManaType × Nat))
    (ct : ColorTiers) (genericNeed : Nat) : Option (List Nat × TierCounts × TierCounts) :=
  match hybrids with
  | [] =>
    if ct.genericCap < genericNeed then none
    else some ([], genericTierCounts ct genericNeed, (0, 0, 0, 0, 0))
  | (a, b, k) :: rest =>
    let tiersA := ct.getType a
    let tiersB := ct.getType b
    let availA := tiersA.size
    let availB := tiersB.size
    if hlt : availA + availB < k then none
    else
      let maxA := Nat.min k availA
      let minA := k - Nat.min k availB
      let Cand := { ka : Nat // ka ≤ k ∧ ka ≤ tiersA.size ∧ k - ka ≤ tiersB.size }
      have hmax : maxA ≤ k ∧ maxA ≤ tiersA.size ∧ k - maxA ≤ tiersB.size := by
        refine ⟨Nat.min_le_left _ _, Nat.min_le_right _ _, ?_⟩
        simp only [maxA, availA, availB, Nat.min_def] at *
        split <;> omega
      letI : Inhabited Cand := ⟨⟨maxA, hmax⟩⟩
      let arr := foldRange (maxA - minA + 1) (#[] : Array Cand) fun off hoff acc =>
        let ka := maxA - off
        have hka : ka ≤ k ∧ ka ≤ tiersA.size ∧ k - ka ≤ tiersB.size := by
          have h1 : maxA ≤ k := Nat.min_le_left _ _
          have h2 : maxA ≤ tiersA.size := Nat.min_le_right _ _
          have h3 : k - minA ≤ tiersB.size := by
            simp only [minA, availB, Nat.min_def]
            split <;> omega
          have hminle : minA ≤ maxA := by
            simp only [minA, maxA, availA, availB, Nat.min_def] at *
            split <;> split <;> omega
          refine ⟨by omega, by omega, by omega⟩
        acc.push ⟨ka, hka⟩
      let candidates := arr.qsort fun c1 c2 =>
        hybridScoreGt
          (hybridTierScore tiersA tiersB c1.val (k - c1.val) c1.2.2.1 c1.2.2.2)
          (hybridTierScore tiersA tiersB c2.val (k - c2.val) c2.2.2.1 c2.2.2.2)
      candidates.foldl (fun best? cand =>
        let ka := cand.val
        let kb := k - ka
        let ct' := (ct.subType a ka).subType b kb
        match solveHybridsPayAux rest ct' genericNeed with
        | none => best?
        | some (restA, restTot, restFlex) =>
          let stepCounts := hybridTierCounts tiersA tiersB ka kb cand.2.2.1 cand.2.2.2
          let tot := addTierCounts stepCounts restTot
          let flex := addTierCounts stepCounts restFlex
          match best? with
          | none => some (ka :: restA, tot, flex)
          | some (_, bestTot, bestFlex) =>
            let curScore : FlexiblePayScore := { tot, sumJs := 0, flex }
            let bestScore : FlexiblePayScore := { tot := bestTot, sumJs := 0, flex := bestFlex }
            if flexiblePayScoreGt curScore bestScore then
              some (ka :: restA, tot, flex)
            else
              best?) none

private theorem solveHybridsPayAux_spec (hybrids : List (ManaType × ManaType × Nat))
    (ct : ColorTiers) (genericNeed : Nat)
    (hybAs : List Nat) (tot flex : TierCounts)
    (h : solveHybridsPayAux hybrids ct genericNeed = some (hybAs, tot, flex)) :
    ∃ (hlen : hybAs.length = hybrids.length),
      ∀ (i : Nat) (hi : i < hybrids.length), hybAs[i]'(hlen ▸ hi) ≤ hybrids[i].2.2 := by
  induction hybrids generalizing ct hybAs tot flex with
  | nil =>
    unfold solveHybridsPayAux at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _, _⟩
      exact ⟨rfl, fun _ hi => nomatch hi⟩
  | cons hd rest ih =>
    rcases hd with ⟨a, b, k⟩
    unfold solveHybridsPayAux at h
    dsimp only at h
    split at h
    · cases h
    · let P : Option (List Nat × TierCounts × TierCounts) → Prop := fun res =>
        ∀ hs t f, res = some (hs, t, f) →
          ∃ (hlen : hs.length = ((a, b, k) :: rest).length),
            ∀ (i : Nat) (hi : i < ((a, b, k) :: rest).length),
              hs[i]'(hlen ▸ hi) ≤ ((a, b, k) :: rest)[i].2.2
      suffices hP : P (some (hybAs, tot, flex)) from hP hybAs tot flex rfl
      rw [← h]
      apply array_foldl_inv (P := P)
      · intro _ _ _ hnone; cases hnone
      · intro best? cand hbest
        cases hrec : solveHybridsPayAux rest ((ct.subType a cand.val).subType b (k - cand.val)) genericNeed with
        | none => exact hbest
        | some r =>
          rcases r with ⟨restA, restTot, restFlex⟩
          rcases ih _ _ _ _ hrec with ⟨hlenRest, hleRest⟩
          have hcand : ∀ t' f', P (some (cand.val :: restA, t', f')) := by
            intro t' f' hs t f hEq
            cases hEq
            refine ⟨by simp [hlenRest], ?_⟩
            intro i hi
            cases i with
            | zero => exact cand.2.1
            | succ i' =>
              have hi' : i' < rest.length := by simp at hi; omega
              exact hleRest i' hi'
          cases best? with
          | none => exact hcand _ _
          | some prev =>
            rcases prev with ⟨_, bestTot, bestFlex⟩
            dsimp only
            split
            · exact hcand _ _
            · exact hbest

private def solveTwobridsPayAux (twobrids : List (Color × Nat))
    (hybrids : List (ManaType × ManaType × Nat)) (totalHybrids : Nat)
    (ct : ColorTiers) (totalRem : Nat) (genericNeed : Nat) :
    Option (List Nat × List Nat × Nat × FlexiblePayScore) :=
  match twobrids with
  | [] =>
    if totalRem < totalHybrids + genericNeed then none
    else
      (solveHybridsPayAux hybrids ct genericNeed).map fun (hybAs, tot, flex) =>
        ([], hybAs, genericNeed, { tot, sumJs := 0, flex })
  | (c, k) :: rest =>
    let restMinUnits := rest.foldl (fun acc (_, rk) => acc + rk) 0
    if totalRem < k + restMinUnits + totalHybrids + genericNeed then none
    else
      let tiersC := ct.get c
      let maxJ := Nat.min k tiersC.size
      let minTotalNeeded := 2 * k + restMinUnits + totalHybrids + genericNeed
      let minJ := if totalRem ≥ minTotalNeeded then 0 else minTotalNeeded - totalRem
      if minJ > maxJ then none
      else
        foldRange (maxJ - minJ + 1) none fun off _ best? =>
          let j := maxJ - off
          have hj : j ≤ tiersC.size := Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_right _ _)
          let genericAdded := 2 * (k - j)
          match solveTwobridsPayAux rest hybrids totalHybrids (ct.sub c j) (totalRem - j)
              (genericNeed + genericAdded) with
          | none => best?
          | some (restJs, hybAs, finalGen, restScore) =>
            let stepCounts := singleColorTierCounts tiersC j hj
            let score : FlexiblePayScore := {
              tot := addTierCounts stepCounts restScore.tot
              sumJs := j + restScore.sumJs
              flex := addTierCounts stepCounts restScore.flex
            }
            match best? with
            | none => some (j :: restJs, hybAs, finalGen, score)
            | some (_, _, _, bestScore) =>
              if flexiblePayScoreGt score bestScore then
                some (j :: restJs, hybAs, finalGen, score)
              else
                best?

private theorem solveTwobridsPayAux_spec (twobrids : List (Color × Nat))
    (hybrids : List (ManaType × ManaType × Nat)) (totalHybrids : Nat)
    (ct : ColorTiers) (totalRem genericNeed : Nat)
    (twobridJs hybridAs : List Nat) (finalGen : Nat) (score : FlexiblePayScore)
    (h : solveTwobridsPayAux twobrids hybrids totalHybrids ct totalRem genericNeed =
      some (twobridJs, hybridAs, finalGen, score)) :
    twobridJs.length = twobrids.length ∧
    ∃ (hlen : hybridAs.length = hybrids.length),
      ∀ (i : Nat) (hi : i < hybrids.length), hybridAs[i]'(hlen ▸ hi) ≤ hybrids[i].2.2 := by
  induction twobrids generalizing ct totalRem genericNeed twobridJs hybridAs finalGen score with
  | nil =>
    unfold solveTwobridsPayAux at h
    split at h
    · cases h
    · rw [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨hybAs', tot, flex⟩, hhyb, hEq⟩
      cases hEq
      have hspec := solveHybridsPayAux_spec hybrids ct genericNeed hybridAs tot flex hhyb
      exact ⟨rfl, hspec⟩
  | cons hd rest ih =>
    rcases hd with ⟨c, k⟩
    unfold solveTwobridsPayAux at h
    dsimp only at h
    by_cases hrem : totalRem < k + rest.foldl (fun acc (_, rk) => acc + rk) 0 + totalHybrids + genericNeed
    · simp only [hrem, ↓reduceIte] at h
      cases h
    · simp only [hrem, ↓reduceIte] at h
      by_cases hmin :
          (if totalRem ≥ 2 * k + rest.foldl (fun acc (_, rk) => acc + rk) 0 + totalHybrids + genericNeed
           then 0
           else 2 * k + rest.foldl (fun acc (_, rk) => acc + rk) 0 + totalHybrids + genericNeed - totalRem) >
          Nat.min k (ct.get c).size
      · simp only [hmin, ↓reduceIte] at h
        cases h
      · simp only [hmin, ↓reduceIte] at h
        let P : Option (List Nat × List Nat × Nat × FlexiblePayScore) → Prop := fun res =>
          ∀ js hs fg sc, res = some (js, hs, fg, sc) →
            js.length = ((c, k) :: rest).length ∧
            ∃ (hlen : hs.length = hybrids.length),
              ∀ (i : Nat) (hi : i < hybrids.length), hs[i]'(hlen ▸ hi) ≤ hybrids[i].2.2
        suffices hP : P (some (twobridJs, hybridAs, finalGen, score)) from
          hP twobridJs hybridAs finalGen score rfl
        rw [← h]
        apply foldRange_inv (P := P)
        · intro _ _ _ _ hnone; cases hnone
        · intro off _ best? hbest
          cases hrec : solveTwobridsPayAux rest hybrids totalHybrids
              (ct.sub c (Nat.min k (ct.get c).size - off))
              (totalRem - (Nat.min k (ct.get c).size - off))
              (genericNeed + 2 * (k - (Nat.min k (ct.get c).size - off))) with
          | none => exact hbest
          | some r =>
            rcases r with ⟨restJs, hybAs, fGen, restScore⟩
            rcases ih _ _ _ _ _ _ _ hrec with ⟨htbLen, hhybSpec⟩
            have hcand : ∀ sc, P (some ((Nat.min k (ct.get c).size - off) :: restJs, hybAs, fGen, sc)) := by
              intro sc js hs fg sc' hEq
              cases hEq
              exact ⟨by simp [htbLen], hhybSpec⟩
            cases best? with
            | none => exact hcand _
            | some prev =>
              rcases prev with ⟨_, _, _, bestScore⟩
              dsimp only
              split
              · exact hcand _
              · exact hbest

private def solveTwobridsPay (twobrids : List (Color × Nat))
    (hybrids : List (ManaType × ManaType × Nat)) (totalHybrids : Nat)
    (ct : ColorTiers) (totalRem : Nat) (genericNeed : Nat) :
    Option (List Nat × List Nat × Nat) :=
  (solveTwobridsPayAux twobrids hybrids totalHybrids ct totalRem genericNeed).map
    fun (js, hybAs, finalGen, _) => (js, hybAs, finalGen)

private theorem solveTwobridsPay_spec (twobrids : List (Color × Nat))
    (hybrids : List (ManaType × ManaType × Nat)) (totalHybrids : Nat)
    (ct : ColorTiers) (totalRem genericNeed : Nat)
    (twobridJs hybridAs : List Nat) (finalGen : Nat)
    (h : solveTwobridsPay twobrids hybrids totalHybrids ct totalRem genericNeed =
      some (twobridJs, hybridAs, finalGen)) :
    twobridJs.length = twobrids.length ∧
    ∃ (hlen : hybridAs.length = hybrids.length),
      ∀ (i : Nat) (hi : i < hybrids.length), hybridAs[i]'(hlen ▸ hi) ≤ hybrids[i].2.2 := by
  unfold solveTwobridsPay at h
  rw [Option.map_eq_some_iff] at h
  rcases h with ⟨⟨js, hs, fg, sc⟩, haux, hEq⟩
  cases hEq
  exact solveTwobridsPayAux_spec twobrids hybrids totalHybrids ct totalRem genericNeed
    twobridJs hybridAs finalGen sc haux

private theorem solveTwobridsPay_twobridJs_length (twobrids : List (Color × Nat))
    (hybrids : List (ManaType × ManaType × Nat)) (totalHybrids : Nat)
    (ct : ColorTiers) (totalRem genericNeed : Nat)
    (twobridJs hybridAs : List Nat) (finalGen : Nat)
    (h : solveTwobridsPay twobrids hybrids totalHybrids ct totalRem genericNeed =
      some (twobridJs, hybridAs, finalGen)) :
    twobridJs.length = twobrids.length :=
  (solveTwobridsPay_spec twobrids hybrids totalHybrids ct totalRem genericNeed
    twobridJs hybridAs finalGen h).1

private theorem solveTwobridsPay_hybridAs_length (twobrids : List (Color × Nat))
    (hybrids : List (ManaType × ManaType × Nat)) (totalHybrids : Nat)
    (ct : ColorTiers) (totalRem genericNeed : Nat)
    (twobridJs hybridAs : List Nat) (finalGen : Nat)
    (h : solveTwobridsPay twobrids hybrids totalHybrids ct totalRem genericNeed =
      some (twobridJs, hybridAs, finalGen)) :
    hybridAs.length = hybrids.length :=
  (solveTwobridsPay_spec twobrids hybrids totalHybrids ct totalRem genericNeed
    twobridJs hybridAs finalGen h).2.1

private theorem solveTwobridsPay_hybridAs_le (twobrids : List (Color × Nat))
    (hybrids : List (ManaType × ManaType × Nat)) (totalHybrids : Nat)
    (ct : ColorTiers) (totalRem genericNeed : Nat)
    (twobridJs hybridAs : List Nat) (finalGen : Nat)
    (h : solveTwobridsPay twobrids hybrids totalHybrids ct totalRem genericNeed =
      some (twobridJs, hybridAs, finalGen))
    (i : Nat) (hi : i < hybrids.length) :
    hybridAs[i]'(solveTwobridsPay_hybridAs_length twobrids hybrids totalHybrids ct
      totalRem genericNeed twobridJs hybridAs finalGen h ▸ hi) ≤ hybrids[i].2.2 :=
  (solveTwobridsPay_spec twobrids hybrids totalHybrids ct totalRem genericNeed
    twobridJs hybridAs finalGen h).2.2 i hi

/-- Early-exit offset loop for `solveHybridsCover`. -/
def solveHybridsCoverLoop (limit paidSoFar remCap maxA m : Nat) (a b : ManaType)
    (cc : ColorCounts) (step : ColorCounts → Nat → Nat)
    (off curBest : Nat) : Nat :=
  if off < limit then
    if paidSoFar + remCap ≤ curBest then curBest
    else
      let ka := maxA - off
      let kb := m - ka
      let cc' := (cc.subType a ka).subType b kb
      solveHybridsCoverLoop limit paidSoFar remCap maxA m a b cc step (off + 1) (step cc' curBest)
  else curBest
termination_by limit - off

/-- Backtracking hybrid mana coverage solver used by `coveredMana`. -/
def solveHybridsCover (hybrids : List (ManaType × ManaType × Nat))
    (cc : ColorCounts) (paidSoFar : Nat) (remCap : Nat) (best : Nat) : Nat :=
  if paidSoFar + remCap ≤ best then best
  else
    match hybrids with
    | [] => Nat.max best paidSoFar
    | (a, b, k) :: rest =>
      let availA := cc.getType a
      let availB := cc.getType b
      let m := Nat.min k (availA + availB)
      let restCap := remCap - k
      if m == 0 then
        solveHybridsCover rest cc paidSoFar restCap best
      else
        let maxA := Nat.min m availA
        let minA := m - Nat.min m availB
        solveHybridsCoverLoop (maxA - minA + 1) paidSoFar remCap maxA m a b cc
          (fun cc' curBest => solveHybridsCover rest cc' (paidSoFar + m) restCap curBest)
          0 best

/-- Early-exit offset loop for `solveTwobridsCover`. -/
def solveTwobridsCoverLoop (limit maxPossible maxJ : Nat)
    (step : Nat → Nat → Nat) (off curBest : Nat) : Nat :=
  if off < limit then
    if curBest ≥ maxPossible then curBest
    else
      let j := maxJ - off
      solveTwobridsCoverLoop limit maxPossible maxJ step (off + 1) (step j curBest)
  else curBest
termination_by limit - off

/-- Backtracking twobrid/hybrid mana coverage solver used by `coveredMana`. -/
def solveTwobridsCover (twobrids : List (Color × Nat))
    (hybrids : List (ManaType × ManaType × Nat)) (totalHybrids : Nat)
    (cc : ColorCounts) (totalRem : Nat) (paidSoFar : Nat) (genericNeed : Nat)
    (maxPossible : Nat) (best : Nat) : Nat :=
  if best ≥ maxPossible then best
  else
    match twobrids with
    | [] =>
      let maxH := solveHybridsCover hybrids cc 0 totalHybrids 0
      let extra := Nat.min totalRem (maxH + genericNeed)
      Nat.max best (paidSoFar + extra)
    | (c, k) :: rest =>
      let maxJ := Nat.min k (cc.get c)
      solveTwobridsCoverLoop (maxJ + 1) maxPossible maxJ
        (fun j curBest =>
          let genericAdded := 2 * (k - j)
          solveTwobridsCover rest hybrids totalHybrids (cc.sub c j) (totalRem - j)
            (paidSoFar + 2 * j) (genericNeed + genericAdded) maxPossible curBest)
        0 best

/-- Pass 1 of `payUnits?`: spend fixed colored, colorless, Phyrexian, and
degenerate `{c/c}` hybrid symbols. -/
def payFixedPass (syms : Array ManaSymbol) (idx : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) :=
  if hidx : idx < syms.size then
    match syms[idx]'hidx with
    | .colored c | .phyrexian c =>
      match pool.spendOneUnit? (.colored c) spend with
      | some (p', u) => payFixedPass syms (idx + 1) spend p' (units.push u)
      | none => none
    | .colorless | .phyrexianColorless =>
      match pool.spendOneUnit? .colorless spend with
      | some (p', u) => payFixedPass syms (idx + 1) spend p' (units.push u)
      | none => none
    | .hybrid a b | .hybridPhyrexian a b =>
      if a == b then
        match pool.spendOneUnit? (.colored a) spend with
        | some (p', u) => payFixedPass syms (idx + 1) spend p' (units.push u)
        | none => none
      else
        payFixedPass syms (idx + 1) spend pool units
    | .snow | .legendary | .colorlessHybrid _ | .twobrid _ | .generic _ | .landDrop | .x =>
      payFixedPass syms (idx + 1) spend pool units
  else
    some (pool, units)
termination_by syms.size - idx

/-- Pass 2 of `payUnits?`: spend the chosen mana units for `.twobrid`,
non-degenerate `.hybrid`, and `.colorlessHybrid` symbols using bounds-proven
remaining-count tables. -/
def payFlexiblePass (syms : Array ManaSymbol) (idx : Nat)
    (twobrids : Array (Color × Nat)) (hybrids : Array (ManaType × ManaType × Nat))
    (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (tbRem hybARem hybBRem : Array Nat)
    (htb : tbRem.size = twobrids.size)
    (hhybA : hybARem.size = hybrids.size)
    (hhybB : hybBRem.size = hybrids.size) : Option (ManaPool × Array ManaUnit) :=
  if hidx : idx < syms.size then
    let spendHybridPair (a b : ManaType) : Option (ManaPool × Array ManaUnit) :=
      match hf : hybrids.findIdx? (fun (a', b', _) => a' == a && b' == b) with
      | some i =>
        have hi : i < hybrids.size := (Array.findIdx?_eq_some_iff_getElem.mp hf).1
        have hai : i < hybARem.size := hhybA ▸ hi
        have hbi : i < hybBRem.size := hhybB ▸ hi
        if hybARem[i]'hai > 0 then
          let hybARem' := hybARem.set i ((hybARem[i]'hai) - 1) hai
          have hhybA' : hybARem'.size = hybrids.size := by simp [hybARem', hhybA]
          match pool.spendOneUnit? a spend with
          | some (p', u) =>
            payFlexiblePass syms (idx + 1) twobrids hybrids spend p' (units.push u)
              tbRem hybARem' hybBRem htb hhybA' hhybB
          | none => none
        else if hybBRem[i]'hbi > 0 then
          let hybBRem' := hybBRem.set i ((hybBRem[i]'hbi) - 1) hbi
          have hhybB' : hybBRem'.size = hybrids.size := by simp [hybBRem', hhybB]
          match pool.spendOneUnit? b spend with
          | some (p', u) =>
            payFlexiblePass syms (idx + 1) twobrids hybrids spend p' (units.push u)
              tbRem hybARem hybBRem' htb hhybA hhybB'
          | none => none
        else
          none
      | none =>
        payFlexiblePass syms (idx + 1) twobrids hybrids spend pool units
          tbRem hybARem hybBRem htb hhybA hhybB
    match syms[idx]'hidx with
    | .twobrid c =>
      match hf : twobrids.findIdx? (fun (c', _) => c' == c) with
      | some i =>
        have hi : i < twobrids.size := (Array.findIdx?_eq_some_iff_getElem.mp hf).1
        have hti : i < tbRem.size := htb ▸ hi
        if tbRem[i]'hti > 0 then
          let tbRem' := tbRem.set i ((tbRem[i]'hti) - 1) hti
          have htb' : tbRem'.size = twobrids.size := by simp [tbRem', htb]
          match pool.spendOneUnit? (.colored c) spend with
          | some (p', u) =>
            payFlexiblePass syms (idx + 1) twobrids hybrids spend p' (units.push u)
              tbRem' hybARem hybBRem htb' hhybA hhybB
          | none => none
        else
          payFlexiblePass syms (idx + 1) twobrids hybrids spend pool units
            tbRem hybARem hybBRem htb hhybA hhybB
      | none =>
        payFlexiblePass syms (idx + 1) twobrids hybrids spend pool units
          tbRem hybARem hybBRem htb hhybA hhybB
    | .hybrid a b | .hybridPhyrexian a b =>
      if a != b then
        spendHybridPair (.colored a) (.colored b)
      else
        payFlexiblePass syms (idx + 1) twobrids hybrids spend pool units
          tbRem hybARem hybBRem htb hhybA hhybB
    | .colorlessHybrid c =>
      spendHybridPair .colorless (.colored c)
    | _ =>
      payFlexiblePass syms (idx + 1) twobrids hybrids spend pool units
        tbRem hybARem hybBRem htb hhybA hhybB
  else
    some (pool, units)
termination_by syms.size - idx

/-- Pass 3 of `payUnits?`: spend `rem` units of any usable mana for generic costs
(excluding mana restricted with `.cantPayGeneric`, CR 106.6). -/
def payGenericPass (rem : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) :=
  match rem with
  | 0 => some (pool, units)
  | rem' + 1 =>
    match pool.spendAnyUnit? { spend with forGeneric := true } with
    | some (p', u) => payGenericPass rem' spend p' (units.push u)
    | none => none

/-- Spend `rem` units of any usable mana for non-generic symbols under `spendAsAnyColor`
(permits `.cantPayGeneric` mana on colored/hybrid/twobrid/Phyrexian pips, CR 106.6 / 609.4b). -/
def payAnyNonGenericPass (rem : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) :=
  match rem with
  | 0 => some (pool, units)
  | rem' + 1 =>
    match pool.spendAnyUnit? spend with
    | some (p', u) => payAnyNonGenericPass rem' spend p' (units.push u)
    | none => none

/-- Non-colorless, non-generic mana unit count needed when any mana may be spent as any color
(CR 609.4b / 107.4c: each colored, hybrid, twobrid, and Phyrexian symbol takes 1 mana of any type). -/
def anyColorNonGenericNonColorlessCount (cost : ManaCost) : Nat :=
  cost.symbols.foldl (fun acc s =>
    match s with
    | .colored _ | .hybrid _ _ | .hybridPhyrexian _ _ | .colorlessHybrid _ | .twobrid _ | .phyrexian _ => acc + 1
    | .generic _ | .colorless | .phyrexianColorless | .snow | .legendary | .landDrop | .x => acc) 0

/-- Non-colorless mana unit count needed when any mana may be spent as any color
(CR 609.4b / 107.4c: each colored, hybrid, colorless-hybrid, twobrid, and Phyrexian symbol takes 1
mana of any type, `{n}` takes `n`, `{C}`/`{S}`/`{L}` are paid separately, `{X}`/`{D}` are 0). -/
def anyColorNonColorlessCount (cost : ManaCost) : Nat :=
  cost.symbols.foldl (fun acc s =>
    match s with
    | .generic n => acc + n
    | .colored _ | .hybrid _ _ | .hybridPhyrexian _ _ | .colorlessHybrid _ | .twobrid _ | .phyrexian _ => acc + 1
    | .colorless | .phyrexianColorless | .snow | .legendary | .landDrop | .x => acc) 0

/-- Non-generic, non-snow, non-legendary mana unit count needed when mana of any type may
be spent (CR 106.1b / 118.14 / 609.4b: colored, colorless, hybrid, twobrid, and Phyrexian
pips each take 1 mana of any type without becoming generic). -/
def anyTypeNonGenericCount (cost : ManaCost) : Nat :=
  cost.symbols.foldl (fun acc s =>
    match s with
    | .colored _ | .colorless | .hybrid _ _ | .hybridPhyrexian _ _ | .colorlessHybrid _ | .twobrid _
    | .phyrexian _ | .phyrexianColorless => acc + 1
    | .generic _ | .snow | .legendary | .landDrop | .x => acc) 0

/-- Count `{S}` and `{L}` symbols in `syms` (CR 107.4h). -/
def snowAndLegendaryCounts (syms : Array ManaSymbol) : Nat × Nat :=
  syms.foldl (fun (s, l) sym =>
    match sym with
    | .snow => (s + 1, l)
    | .legendary => (s, l + 1)
    | _ => (s, l)) (0, 0)

/-- Count usable units in `pool` satisfying `pred` under `spend`. -/
def countUsableWhere (pool : ManaPool) (pred : ManaUnit → Bool) (spend : ManaSpend) : Nat :=
  pool.units.foldl (fun acc u =>
    if pred u && (u.spendPriorityTier spend).isSome then acc + 1 else acc) 0

/-- Spend `rem` units satisfying `pred` under `spend`. -/
def payWhereCountPass (pred : ManaUnit → Bool) (rem : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) :=
  match rem with
  | 0 => some (pool, units)
  | rem' + 1 =>
    match pool.spendOneWhereUnit? pred spend with
    | some (p', u) => payWhereCountPass pred rem' spend p' (units.push u)
    | none => none

/-- Spend up to `rem` units satisfying `pred` under `spend`, returning `(pool', units', spent)`. -/
def payWhereUpTo (pred : ManaUnit → Bool) (rem : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : ManaPool × Array ManaUnit × Nat :=
  match rem with
  | 0 => (pool, units, 0)
  | rem' + 1 =>
    match pool.spendOneWhereUnit? pred spend with
    | some (p', u) =>
      let (p'', u'', n) := payWhereUpTo pred rem' spend p' (units.push u)
      (p'', u'', n + 1)
    | none => (pool, units, 0)

/-- Spend up to `rem` units satisfying `pred`, preferring units that also satisfy `prefer`. -/
def payWhereUpToPrefer (prefer pred : ManaUnit → Bool) (rem : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : ManaPool × Array ManaUnit × Nat :=
  let (p1, u1, n1) := payWhereUpTo (fun u => pred u && prefer u) rem spend pool units
  let (p2, u2, n2) := payWhereUpTo pred (rem - n1) spend p1 u1
  (p2, u2, n1 + n2)

/-- Spend `rem` units satisfying `pred`, preferring units that also satisfy `prefer`. -/
def payWhereCountPassPrefer (prefer pred : ManaUnit → Bool) (rem : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) :=
  let (p1, u1, n1) := payWhereUpTo (fun u => pred u && prefer u) rem spend pool units
  payWhereCountPass pred (rem - n1) spend p1 u1

/-- Optimally pay `snowNeed` `{S}` and `legNeed` `{L}` symbols (CR 107.4h / 106.6),
allocating single-qualification units (`fromSnow && !fromLegendary` / `fromLegendary && !fromSnow`)
before dual-qualification (`fromSnow && fromLegendary`) units so symbol order never rejects a
payable pool, while still spending `.cantPayGeneric` mana first without starving either requirement.
When `prefer` is given, units matching `prefer` are chosen before non-matching units within each tier. -/
def paySnowAndLegendaryCounts (snowNeed legNeed : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit)
    (prefer : ManaUnit → Bool := fun _ => true) : Option (ManaPool × Array ManaUnit) :=
  if snowNeed == 0 && legNeed == 0 then
    some (pool, units)
  else if legNeed == 0 then
    payWhereCountPassPrefer prefer (·.fromSnow) snowNeed spend pool units
  else if snowNeed == 0 then
    payWhereCountPassPrefer prefer (·.fromLegendary) legNeed spend pool units
  else
    let isSnowOnly (u : ManaUnit) : Bool := u.fromSnow && !u.fromLegendary
    let isLegOnly (u : ManaUnit) : Bool := u.fromLegendary && !u.fromSnow
    let isBoth (u : ManaUnit) : Bool := u.fromSnow && u.fromLegendary
    let isNonGenOnly (u : ManaUnit) : Bool := u.restriction == some .cantPayGeneric && !spend.forGeneric
    let (p1, u1, csPaid) := payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isSnowOnly u) snowNeed spend pool units
    let s1 := snowNeed - csPaid
    let (p2, u2, clPaid) := payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isLegOnly u) legNeed spend p1 u1
    let l1 := legNeed - clPaid
    let uS := countUsableWhere p2 (fun u => !isNonGenOnly u && isSnowOnly u) spend
    let uL := countUsableWhere p2 (fun u => !isNonGenOnly u && isLegOnly u) spend
    let (p3a, u3a, cb1) := payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) (s1 - uS) spend p2 u2
    let s2 := s1 - cb1
    let (p3b, u3b, cb2) := payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) (l1 - uL) spend p3a u3a
    let l2 := l1 - cb2
    let (p3c, u3c, cb3) := payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) s2 spend p3b u3b
    let s3 := s2 - cb3
    let (p3d, u3d, cb4) := payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) l2 spend p3c u3c
    let l3 := l2 - cb4
    let (p4, u4, usPaid) := payWhereUpToPrefer prefer isSnowOnly s3 spend p3d u3d
    let sRem := s3 - usPaid
    let (p5, u5, ulPaid) := payWhereUpToPrefer prefer isLegOnly l3 spend p4 u4
    let lRem := l3 - ulPaid
    payWhereCountPassPrefer prefer isBoth (sRem + lRem) spend p5 u5

/-- Pay every `{S}` and `{L}` symbol in `syms` (CR 107.4h: snow and legendary mana are not
mana types, so any-type spending still requires snow/legendary sources, allocated optimally
across single-qualification and dual-qualification units). -/
def paySnowAndLegendaryPass (syms : Array ManaSymbol) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) :=
  let (snowNeed, legNeed) := snowAndLegendaryCounts syms
  paySnowAndLegendaryCounts snowNeed legNeed spend pool units

/-- Optimally cover up to `snowNeed` `{S}` and `legNeed` `{L}` symbols for `coveredMana`,
matching `paySnowAndLegendaryCounts`'s single-qualification-first allocation. -/
def coverSnowAndLegendaryCounts (snowNeed legNeed : Nat) (spend : ManaSpend)
    (pool : ManaPool) (prefer : ManaUnit → Bool := fun _ => true) : ManaPool × Nat :=
  if snowNeed == 0 && legNeed == 0 then
    (pool, 0)
  else if legNeed == 0 then
    let (p', _, n) := payWhereUpToPrefer prefer (·.fromSnow) snowNeed spend pool #[]
    (p', n)
  else if snowNeed == 0 then
    let (p', _, n) := payWhereUpToPrefer prefer (·.fromLegendary) legNeed spend pool #[]
    (p', n)
  else
    let isSnowOnly (u : ManaUnit) : Bool := u.fromSnow && !u.fromLegendary
    let isLegOnly (u : ManaUnit) : Bool := u.fromLegendary && !u.fromSnow
    let isBoth (u : ManaUnit) : Bool := u.fromSnow && u.fromLegendary
    let isNonGenOnly (u : ManaUnit) : Bool := u.restriction == some .cantPayGeneric && !spend.forGeneric
    let (p1, _, csPaid) := payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isSnowOnly u) snowNeed spend pool #[]
    let s1 := snowNeed - csPaid
    let (p2, _, clPaid) := payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isLegOnly u) legNeed spend p1 #[]
    let l1 := legNeed - clPaid
    let uS := countUsableWhere p2 (fun u => !isNonGenOnly u && isSnowOnly u) spend
    let uL := countUsableWhere p2 (fun u => !isNonGenOnly u && isLegOnly u) spend
    let (p3a, _, cb1) := payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) (s1 - uS) spend p2 #[]
    let s2 := s1 - cb1
    let (p3b, _, cb2) := payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) (l1 - uL) spend p3a #[]
    let l2 := l1 - cb2
    let (p3c, _, cb3) := payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) s2 spend p3b #[]
    let s3 := s2 - cb3
    let (p3d, _, cb4) := payWhereUpToPrefer prefer (fun u => isNonGenOnly u && isBoth u) l2 spend p3c #[]
    let l3 := l2 - cb4
    let (p4, _, usPaid) := payWhereUpToPrefer prefer isSnowOnly s3 spend p3d #[]
    let sRem := s3 - usPaid
    let (p5, _, ulPaid) := payWhereUpToPrefer prefer isLegOnly l3 spend p4 #[]
    let lRem := l3 - ulPaid
    let (p6, _, ubPaid) := payWhereUpToPrefer prefer isBoth (sRem + lRem) spend p5 #[]
    (p6, csPaid + clPaid + cb1 + cb2 + cb3 + cb4 + usPaid + ulPaid + ubPaid)

/-- Equivalence-class key for a usable snow/legendary mana unit with respect to
a snow/legendary-free residual cost `remCost` under `spend`:
`(fromSnow, fromLegendary, demandedManaType?, isCantPayGeneric)`. -/
abbrev SnowLegBucketKey := Bool × Bool × Option ManaType × Bool

/-- Whether a snow/legendary-free residual cost `remCost` distinguishes mana type `t`
under `spend` (so `{S}`/`{L}` payments prefer spending mana types not needed by `remCost`). -/
def remCostDemandsType (remCost : ManaCost) (spend : ManaSpend) (t : ManaType) : Bool :=
  if spend.spendAsAnyType then false
  else if spend.spendAsAnyColor then
    t == .colorless &&
      remCost.symbols.any fun
        | .colorless | .phyrexianColorless => true
        | _ => false
  else
    match t with
    | .colorless =>
      remCost.symbols.any fun
        | .colorless | .phyrexianColorless | .colorlessHybrid _ => true
        | _ => false
    | .colored c =>
      spend.spendColorAsAny.contains c ||
        remCost.symbols.any fun
          | .colored d | .phyrexian d | .twobrid d | .colorlessHybrid d => d == c
          | .hybrid a b | .hybridPhyrexian a b => a == c || b == c
          | _ => false

def snowLegBucketKey (remCost : ManaCost) (spend : ManaSpend) (u : ManaUnit) : SnowLegBucketKey :=
  let tKey : Option ManaType :=
    if remCostDemandsType remCost spend u.mana then some u.mana else none
  let isCantGen : Bool := u.restriction == some .cantPayGeneric && !spend.forGeneric
  (u.fromSnow, u.fromLegendary, tKey, isCantGen)

def matchesSnowLegBucket (remCost : ManaCost) (spend : ManaSpend)
    (key : SnowLegBucketKey) (u : ManaUnit) : Bool :=
  snowLegBucketKey remCost spend u == key

def collectSnowLegBuckets (pool : ManaPool) (remCost : ManaCost) (spend : ManaSpend) :
    Array (SnowLegBucketKey × Nat) :=
  pool.units.foldl (fun acc u =>
    if (u.fromSnow || u.fromLegendary) && (u.spendPriorityTier spend).isSome then
      let k := snowLegBucketKey remCost spend u
      match h : acc.findIdx? (fun (k', _) => k' == k) with
      | some i =>
        have hi : i < acc.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
        let (_, cnt) := acc[i]'hi
        acc.set i (k, cnt + 1) hi
      | none => acc.push (k, 1)
    else acc) #[]

private def suffixSumNat (n : Nat) (f : (i : Nat) → i < n → Nat) : Array Nat :=
  let rec go (i : Nat) (hi : i ≤ n) (arr : Array Nat) : Array Nat :=
    match i with
    | 0 => arr
    | i' + 1 =>
      have hlt : i' < n := by omega
      let prev := arr[i' + 1]?.getD 0
      let v := prev + f i' hlt
      let arr' := if hsz : i' < arr.size then arr.set i' v hsz else arr
      go i' (by omega) arr'
  go n (Nat.le_refl n) (Array.replicate (n + 1) 0)

def stepSnowLegBucketExact {α : Type}
    (pred : ManaUnit → Bool) (isS isL : Bool) (spend : ManaSpend)
    (maxRem : Nat) (curPool : ManaPool) (curUnits : Array ManaUnit)
    (remTot remS remL : Nat) (acc : α) (stop : α → Bool)
    (cont : ManaPool → Array ManaUnit → Nat → Nat → Nat → α → α) : α :=
  if stop acc then acc
  else
    let acc1 := cont curPool curUnits remTot remS remL acc
    if stop acc1 then acc1
    else
      match maxRem with
      | 0 => acc1
      | maxRem' + 1 =>
        if remTot == 0 then acc1
        else
          match curPool.spendOneWhereUnit? pred spend with
          | none => acc1
          | some (p', u) =>
            stepSnowLegBucketExact pred isS isL spend maxRem' p' (curUnits.push u)
              (remTot - 1) (if isS then remS - 1 else remS) (if isL then remL - 1 else remL)
              acc1 stop cont

def foldSnowLegExactGo {α : Type}
    (buckets : Array (SnowLegBucketKey × Nat)) (sufTot sufS sufL : Array Nat)
    (remCost : ManaCost) (spend : ManaSpend) (stop : α → Bool)
    (f : ManaPool → Array ManaUnit → α → α)
    (idx : Nat) (curPool : ManaPool) (curUnits : Array ManaUnit)
    (remTot remS remL : Nat) (acc : α) : α :=
  if stop acc then acc
  else if sufTot[idx]?.getD 0 < remTot || sufS[idx]?.getD 0 < remS || sufL[idx]?.getD 0 < remL then
    acc
  else if remTot == 0 then
    if remS == 0 && remL == 0 then f curPool curUnits acc else acc
  else if h : idx < buckets.size then
    let (key, avail) := buckets[idx]'h
    let pred := matchesSnowLegBucket remCost spend key
    let maxTake := Nat.min avail remTot
    stepSnowLegBucketExact pred key.1 key.2.1 spend maxTake curPool curUnits
      remTot remS remL acc stop
      fun p1 u1 rt1 rs1 rl1 acc' =>
        foldSnowLegExactGo buckets sufTot sufS sufL remCost spend stop f
          (idx + 1) p1 u1 rt1 rs1 rl1 acc'
  else acc
termination_by buckets.size - idx

/-- Enumerate every distinct residual `(poolAfterSL, spentUnits)` state obtainable by paying
`snowNeed` `{S}` and `legNeed` `{L}` symbols from `pool` (modulo `SnowLegBucketKey` equivalence
for `remCost`), threading accumulator `acc` with early-exit predicate `stop`. -/
def foldSnowLegExactPayments {α : Type} (snowNeed legNeed : Nat) (remCost : ManaCost)
    (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (init : α) (stop : α → Bool) (f : ManaPool → Array ManaUnit → α → α) : α :=
  if snowNeed == 0 && legNeed == 0 then
    f pool units init
  else
    let buckets := collectSnowLegBuckets pool remCost spend
    let sufTot := suffixSumNat buckets.size fun i hi => (buckets[i]'hi).2
    let sufS := suffixSumNat buckets.size fun i hi => if (buckets[i]'hi).1.1 then (buckets[i]'hi).2 else 0
    let sufL := suffixSumNat buckets.size fun i hi => if (buckets[i]'hi).1.2.1 then (buckets[i]'hi).2 else 0
    foldSnowLegExactGo buckets sufTot sufS sufL remCost spend stop f
      0 pool units (snowNeed + legNeed) snowNeed legNeed init

/-- Find a valid payment of `snowNeed` `{S}` + `legNeed` `{L}` from `(pool, units)` whose
residual pool satisfies `k`, trying the fast single-qualification-first heuristic first and
falling back to exact `SnowLegBucketKey` enumeration if the heuristic allocation fails. -/
def findSnowLegExactPayment? {α : Type} (snowNeed legNeed : Nat) (remCost : ManaCost)
    (spend : ManaSpend) (pool : ManaPool) (units : Array ManaUnit)
    (k : ManaPool → Array ManaUnit → Option α) : Option α :=
  let fast? :=
    match paySnowAndLegendaryCounts snowNeed legNeed spend pool units
        (prefer := fun u => !remCostDemandsType remCost spend u.mana) with
    | some (pFast, uFast) => k pFast uFast
    | none => none
  match fast? with
  | some res => some res
  | none =>
    foldSnowLegExactPayments snowNeed legNeed remCost spend pool units none Option.isSome
      fun pSL uSL acc =>
        match acc with
        | some _ => acc
        | none => k pSL uSL

def stepSnowLegBucketCover
    (pred : ManaUnit → Bool) (isS isL : Bool) (spend : ManaSpend) (fullMV : Nat)
    (maxRem : Nat) (curPool : ManaPool) (picked capS capL capTot best : Nat)
    (cont : ManaPool → Nat → Nat → Nat → Nat → Nat → Nat) : Nat :=
  if best ≥ fullMV then best
  else
    let best1 := cont curPool picked capS capL capTot best
    if best1 ≥ fullMV then best1
    else
      match maxRem with
      | 0 => best1
      | maxRem' + 1 =>
        if capTot == 0 then best1
        else if isS && !isL then
          if capS == 0 then best1
          else
            match curPool.spendOneWhereUnit? pred spend with
            | none => best1
            | some (p', _) =>
              stepSnowLegBucketCover pred isS isL spend fullMV maxRem' p'
                (picked + 1) (capS - 1) capL (capTot - 1) best1 cont
        else if !isS && isL then
          if capL == 0 then best1
          else
            match curPool.spendOneWhereUnit? pred spend with
            | none => best1
            | some (p', _) =>
              stepSnowLegBucketCover pred isS isL spend fullMV maxRem' p'
                (picked + 1) capS (capL - 1) (capTot - 1) best1 cont
        else if isS && isL then
          match curPool.spendOneWhereUnit? pred spend with
          | none => best1
          | some (p', _) =>
            stepSnowLegBucketCover pred isS isL spend fullMV maxRem' p'
              (picked + 1) capS capL (capTot - 1) best1 cont
        else best1

def coverSnowLegMaxGo
    (buckets : Array (SnowLegBucketKey × Nat)) (remCost : ManaCost) (spend : ManaSpend)
    (fullMV : Nat) (coverRem : ManaPool → Nat)
    (idx : Nat) (curPool : ManaPool) (picked capS capL capTot best : Nat) : Nat :=
  if best ≥ fullMV then best
  else if capTot == 0 then
    Nat.max best (picked + coverRem curPool)
  else if h : idx < buckets.size then
    let (key, avail) := buckets[idx]'h
    let pred := matchesSnowLegBucket remCost spend key
    let capLim :=
      if key.1 && !key.2.1 then Nat.min capS capTot
      else if !key.1 && key.2.1 then Nat.min capL capTot
      else if key.1 && key.2.1 then capTot
      else 0
    let maxTake := Nat.min avail capLim
    stepSnowLegBucketCover pred key.1 key.2.1 spend fullMV maxTake curPool
      picked capS capL capTot best
      fun p1 pk1 cs1 cl1 ct1 b1 =>
        coverSnowLegMaxGo buckets remCost spend fullMV coverRem
          (idx + 1) p1 pk1 cs1 cl1 ct1 b1
  else
    Nat.max best (picked + coverRem curPool)
termination_by buckets.size - idx

/-- Exact maximum mana value coverable across `snowNeed` `{S}` + `legNeed` `{L}` plus
`coverRem` on the residual pool (fast single-pass heuristic first, falling back to exact
`SnowLegBucketKey` maximization whenever `fastCov < fullMV`). -/
def coverSnowLegMax (snowNeed legNeed : Nat) (remCost : ManaCost) (fullMV : Nat)
    (spend : ManaSpend) (pool : ManaPool) (coverRem : ManaPool → Nat) : Nat :=
  let (pFast, slFast) := coverSnowAndLegendaryCounts snowNeed legNeed spend pool
    (prefer := fun u => !remCostDemandsType remCost spend u.mana)
  let fastCov := slFast + coverRem pFast
  if fastCov ≥ fullMV then fastCov
  else
    let buckets := collectSnowLegBuckets pool remCost spend
    coverSnowLegMaxGo buckets remCost spend fullMV coverRem
      0 pool 0 snowNeed legNeed (snowNeed + legNeed) fastCov

/-- Pay every `{C}` and `{C/P}` symbol in `syms` (CR 107.4c). -/
def payColorlessPass (syms : Array ManaSymbol) (idx : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) :=
  if hidx : idx < syms.size then
    match syms[idx]'hidx with
    | .colorless | .phyrexianColorless =>
      match pool.spendOneUnit? .colorless spend with
      | some (p', u) => payColorlessPass syms (idx + 1) spend p' (units.push u)
      | none => none
    | _ => payColorlessPass syms (idx + 1) spend pool units
  else
    some (pool, units)
termination_by syms.size - idx

/-- Spend `rem` units of mana type `t` under `spend`. -/
def payManaTypeCountPass (t : ManaType) (rem : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) :=
  match rem with
  | 0 => some (pool, units)
  | rem' + 1 =>
    match pool.spendOneUnit? t spend with
    | some (p', u) => payManaTypeCountPass t rem' spend p' (units.push u)
    | none => none

/-- Spend each `(t, cnt)` entry in `counts` under `spend`. -/
def payManaTypeCountsPass (counts : List (ManaType × Nat)) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) :=
  match counts with
  | [] => some (pool, units)
  | (t, cnt) :: rest =>
    match payManaTypeCountPass t cnt spend pool units with
    | some (p', u') => payManaTypeCountsPass rest spend p' u'
    | none => none

/-- Spend `rem` units of color `c` under `spend`. -/
def payColorCountPass (c : Color) (rem : Nat) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) :=
  payManaTypeCountPass (.colored c) rem spend pool units

/-- Spend each `(c, cnt)` entry in `counts` under `spend`. -/
def payColorCountsPass (counts : List (Color × Nat)) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) :=
  payManaTypeCountsPass (counts.map fun (c, n) => (.colored c, n)) spend pool units

/-- Spend `rem` units whose color belongs to `wild` under `spend` (CR 609.4b). -/
def payWildPass (rem : Nat) (wild : ColorSet) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) :=
  match rem with
  | 0 => some (pool, units)
  | rem' + 1 =>
    match pool.spendOneOfColors? wild spend with
    | some (p', u) => payWildPass rem' wild spend p' (units.push u)
    | none => none

/-- Pass 1 of `payUnitsWithWild?`: pay `{C}` with colorless mana, pay fixed
non-wild colored/Phyrexian/degenerate-hybrid symbols with natural color first
(recording shortfalls into `wildNeed`), and record wild-colored fixed symbols
into `wildNeed` (CR 107.4c / 609.4b). -/
def payWildFixedPass (syms : Array ManaSymbol) (idx : Nat) (wild : ColorSet) (spend : ManaSpend)
    (pool : ManaPool) (units : Array ManaUnit) (wildNeed : Nat) :
    Option (ManaPool × Array ManaUnit × Nat) :=
  if hidx : idx < syms.size then
    match syms[idx]'hidx with
    | .colorless | .phyrexianColorless =>
      match pool.spendOneUnit? .colorless spend with
      | some (p', u) => payWildFixedPass syms (idx + 1) wild spend p' (units.push u) wildNeed
      | none => none
    | .colored d | .phyrexian d =>
      if wild.contains d then
        payWildFixedPass syms (idx + 1) wild spend pool units (wildNeed + 1)
      else
        match pool.spendOneUnit? (.colored d) spend with
        | some (p', u) => payWildFixedPass syms (idx + 1) wild spend p' (units.push u) wildNeed
        | none => payWildFixedPass syms (idx + 1) wild spend pool units (wildNeed + 1)
    | .hybrid a b | .hybridPhyrexian a b =>
      if a == b then
        if wild.contains a then
          payWildFixedPass syms (idx + 1) wild spend pool units (wildNeed + 1)
        else
          match pool.spendOneUnit? (.colored a) spend with
          | some (p', u) => payWildFixedPass syms (idx + 1) wild spend p' (units.push u) wildNeed
          | none => payWildFixedPass syms (idx + 1) wild spend pool units (wildNeed + 1)
      else
        payWildFixedPass syms (idx + 1) wild spend pool units wildNeed
    | .snow | .legendary | .colorlessHybrid _ | .twobrid _ | .generic _ | .landDrop | .x =>
      payWildFixedPass syms (idx + 1) wild spend pool units wildNeed
  else
    some (pool, units, wildNeed)
termination_by syms.size - idx

/-- Exact backtracking solver for non-degenerate `{A/B}` / `{C/B}` hybrids when `wildAvail`
wildcard-color mana units can substitute for any color (CR 107.4e / 609.4b). -/
private def solveWildHybrids (hybrids : List (ManaType × ManaType × Nat))
    (cc : ColorCounts) (wildAvail totalRem genNeed spentNonGen : Nat)
    (natAcc : List (ManaType × Nat)) (wildAcc : Nat) :
    Option (List (ManaType × Nat) × Nat × Nat) :=
  match hybrids with
  | [] =>
    if spentNonGen + genNeed ≤ totalRem then some (natAcc, wildAcc, genNeed) else none
  | (a, b, k) :: rest =>
    let maxA := Nat.min k (cc.getType a)
    Id.run do
      for offsetA in [0 : maxA + 1] do
        let ka := maxA - offsetA
        let rem1 := k - ka
        let cc1 := cc.subType a ka
        let maxB := Nat.min rem1 (cc1.getType b)
        for offsetB in [0 : maxB + 1] do
          let kb := maxB - offsetB
          let kw := rem1 - kb
          if kw ≤ wildAvail then
            let cc2 := cc1.subType b kb
            let nat1 := if ka > 0 then (a, ka) :: natAcc else natAcc
            let nat2 := if kb > 0 then (b, kb) :: nat1 else nat1
            if let some sol := solveWildHybrids rest cc2 (wildAvail - kw) totalRem genNeed
                (spentNonGen + k) nat2 (wildAcc + kw) then
              return some sol
      return none

/-- Exact backtracking solver for `{2/C}` twobrids and `{A/B}` / `{C/B}` hybrids when
`wildAvail` wildcard-color mana units can substitute for any color (CR 107.4e / 609.4b). -/
private def solveWildTwobrids (twobrids : List (Color × Nat))
    (hybrids : List (ManaType × ManaType × Nat)) (totalHybrids : Nat)
    (cc : ColorCounts) (wildAvail totalRem genNeed spentNonGen : Nat)
    (natAcc : List (ManaType × Nat)) (wildAcc : Nat) :
    Option (List (ManaType × Nat) × Nat × Nat) :=
  match twobrids with
  | [] =>
    solveWildHybrids hybrids cc wildAvail totalRem genNeed spentNonGen natAcc wildAcc
  | (c, k) :: rest =>
    let availC := cc.get c
    let maxColored := Nat.min k (availC + wildAvail)
    Id.run do
      for offsetTot in [0 : maxColored + 1] do
        let jTotal := maxColored - offsetTot
        let jg := k - jTotal
        let nextGen := genNeed + 2 * jg
        if spentNonGen + jTotal + totalHybrids + nextGen ≤ totalRem then
          let maxNat := Nat.min jTotal availC
          let minNat := jTotal - Nat.min jTotal wildAvail
          for offsetNat in [0 : maxNat - minNat + 1] do
            let jc := maxNat - offsetNat
            let jw := jTotal - jc
            let cc' := cc.sub c jc
            let nat' := if jc > 0 then (.colored c, jc) :: natAcc else natAcc
            if let some sol := solveWildTwobrids rest hybrids totalHybrids cc'
                (wildAvail - jw) totalRem nextGen (spentNonGen + jTotal) nat' (wildAcc + jw) then
              return some sol
      return none

/-- Pay `cost` when `spend.spendAsAnyType` is true (CR 106.1b / 118.14 / 609.4b,
e.g. Ian Malcolm, Chaotician): `{S}`/`{L}` still require snow/legendary sources, every
colored/colorless/hybrid/twobrid/Phyrexian pip is paid as a non-generic cost via
`payAnyNonGenericPass` (so `.cantPayGeneric` mana can pay `{U}`/`{C}`), and only actual
`.generic` symbols go through `payGenericPass` (rejecting `.cantPayGeneric`). -/
def payUnitsWithAnyType? (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) :
    Option (ManaPool × Array ManaUnit) := do
  let (pool, units) ← paySnowAndLegendaryPass cost.symbols spend p #[]
  let (pool, units) ← payAnyNonGenericPass (anyTypeNonGenericCount cost) spend pool units
  payGenericPass cost.genericCount spend pool units

/-- Pay a snow/legendary-free `cost` under `spend.spendAsAnyColor` starting from `(p, units)`. -/
def payUnitsWithAnyColorNoSL? (p : ManaPool) (cost : ManaCost) (spend : ManaSpend)
    (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) := do
  let (pool, units) ← payColorlessPass cost.symbols 0 spend p units
  let (pool, units) ← payAnyNonGenericPass (anyColorNonGenericNonColorlessCount cost) spend pool units
  payGenericPass cost.genericCount spend pool units

/-- Pay `cost` when `spend.spendAsAnyColor` is true (Chromatic Orrery, CR 609.4b):
`{C}` requires actual colorless mana (CR 107.4c), `{S}`/`{L}` require snow/legendary
sources (CR 107.4h), while every other symbol may be paid with 1 mana of any type
(including `{2/C}`'s colored half). -/
def payUnitsWithAnyColor? (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) :
    Option (ManaPool × Array ManaUnit) :=
  let (snowNeed, legNeed) := snowAndLegendaryCounts cost.symbols
  if snowNeed == 0 && legNeed == 0 then
    payUnitsWithAnyColorNoSL? p cost spend #[]
  else
    let remCost := cost.withoutSnowAndLegendary
    findSnowLegExactPayment? snowNeed legNeed remCost spend p #[] fun pSL uSL =>
      payUnitsWithAnyColorNoSL? pSL remCost spend uSL

/-- Pay a snow/legendary-free `cost` under `spend.spendColorAsAny` starting from `(p, units)`. -/
def payUnitsWithWildNoSL? (p : ManaPool) (cost : ManaCost) (spend : ManaSpend)
    (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) := do
  let wild := spend.spendColorAsAny
  let (pool, units, wildNeed) ← payWildFixedPass cost.symbols 0 wild spend p units 0
  let (pool, units) ← payWildPass wildNeed wild spend pool units
  let (twobrids, hybrids, baseGeneric) := groupFlexibleSymbols cost
  if twobrids.isEmpty && hybrids.isEmpty then
    payGenericPass baseGeneric spend pool units
  else
    let (rawCc, totalRem) := usableColorCounts pool spend
    let wildAvail :=
      (if wild.contains .white then rawCc.w else 0) +
      (if wild.contains .blue then rawCc.u else 0) +
      (if wild.contains .black then rawCc.b else 0) +
      (if wild.contains .red then rawCc.r else 0) +
      (if wild.contains .green then rawCc.g else 0)
    let natCc : ColorCounts := {
      w := if wild.contains .white then 0 else rawCc.w
      u := if wild.contains .blue then 0 else rawCc.u
      b := if wild.contains .black then 0 else rawCc.b
      r := if wild.contains .red then 0 else rawCc.r
      g := if wild.contains .green then 0 else rawCc.g
      c := rawCc.c
    }
    let totalHybrids := hybrids.foldl (fun acc (_, _, k) => acc + k) 0
    match solveWildTwobrids twobrids.toList hybrids.toList totalHybrids
        natCc wildAvail totalRem baseGeneric 0 [] 0 with
    | none => none
    | some (natCounts, wildFlex, genNeed) =>
      let (pool, units) ← payManaTypeCountsPass natCounts spend pool units
      let (pool, units) ← payWildPass wildFlex wild spend pool units
      payGenericPass genNeed spend pool units

/-- Pay `cost` when `spend.spendColorAsAny` is non-empty (Quicksilver Elemental, CR 609.4b):
`{C}` requires actual colorless mana (CR 107.4c), `{S}`/`{L}` require snow/legendary sources
(CR 107.4h), while any mana of a color in `spend.spendColorAsAny` may pay any colored,
hybrid (`{A/B}`), colorless-hybrid (`{C/B}` colored half), twobrid (`{2/C}` colored half),
or Phyrexian symbol. -/
def payUnitsWithWild? (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) :
    Option (ManaPool × Array ManaUnit) :=
  let (snowNeed, legNeed) := snowAndLegendaryCounts cost.symbols
  if snowNeed == 0 && legNeed == 0 then
    payUnitsWithWildNoSL? p cost spend #[]
  else
    let remCost := cost.withoutSnowAndLegendary
    findSnowLegExactPayment? snowNeed legNeed remCost spend p #[] fun pSL uSL =>
      payUnitsWithWildNoSL? pSL remCost spend uSL

/-- Pay a snow/legendary-free `cost` in normal mode starting from `(p, units)`. -/
def payUnitsNormalNoSL? (p : ManaPool) (cost : ManaCost) (spend : ManaSpend)
    (units : Array ManaUnit) : Option (ManaPool × Array ManaUnit) := do
  -- Pass 1: fixed colored/colorless/Phyrexian symbols (including degenerate `{c/c}` hybrids).
  let (pool, units) ← payFixedPass cost.symbols 0 spend p units
  -- Pass 2: backtrack over `.twobrid` and `.hybrid` symbols before `.generic`.
  let (twobrids, hybrids, baseGeneric) := groupFlexibleSymbols cost
  let (pool, units, finalGeneric) ←
    if twobrids.isEmpty && hybrids.isEmpty then
      some (pool, units, baseGeneric)
    else
      let (ct, totalRem) := usableColorTiers pool spend
      let totalHybrids := hybrids.foldl (fun acc (_, _, k) => acc + k) 0
      match hsol : solveTwobridsPay twobrids.toList hybrids.toList totalHybrids ct totalRem baseGeneric with
      | none => none
      | some (twobridJs, hybridAs, genNeed) =>
        have htbLen : twobridJs.length = twobrids.size := by
          simpa using solveTwobridsPay_twobridJs_length twobrids.toList hybrids.toList
            totalHybrids ct totalRem baseGeneric twobridJs hybridAs genNeed hsol
        have hhybLen : hybridAs.length = hybrids.size := by
          simpa using solveTwobridsPay_hybridAs_length twobrids.toList hybrids.toList
            totalHybrids ct totalRem baseGeneric twobridJs hybridAs genNeed hsol
        let tbRem := twobridJs.toArray
        let hybARem := hybridAs.toArray
        let hybBRem :=
          (List.zip hybrids.toList hybridAs).toArray.map fun ((_, _, k), ka) => k - ka
        have htb : tbRem.size = twobrids.size := by
          simp [tbRem, htbLen]
        have hhybA : hybARem.size = hybrids.size := by
          simp [hybARem, hhybLen]
        have hhybB : hybBRem.size = hybrids.size := by
          simp [hybBRem, List.length_zip, hhybLen]
        match payFlexiblePass cost.symbols 0 twobrids hybrids spend pool units
            tbRem hybARem hybBRem htb hhybA hhybB with
        | none => none
        | some (pool', units') => some (pool', units', genNeed)
  -- Pass 3: generic mana (including twobrid `{2}` payments).
  payGenericPass finalGeneric spend pool units

/-- Pay a mana cost, paying fixed colored/colorless symbols, `{S}`/`{L}` source-qualified
symbols (CR 107.4h), hybrid/twobrid symbols, and generic mana (CR 107.4e / 202),
honoring CR 609.4b any-color mana spending on `spend`, returning the updated pool and
the `ManaUnit`s spent. -/
def payUnits? (p : ManaPool) (cost : ManaCost) (spend : ManaSpend := {}) :
    Option (ManaPool × Array ManaUnit) :=
  if spend.spendAsAnyType then
    payUnitsWithAnyType? p cost spend
  else if spend.spendAsAnyColor then
    payUnitsWithAnyColor? p cost spend
  else if !spend.spendColorAsAny.isColorless then
    payUnitsWithWild? p cost spend
  else
    let (snowNeed, legNeed) := snowAndLegendaryCounts cost.symbols
    if snowNeed == 0 && legNeed == 0 then
      payUnitsNormalNoSL? p cost spend #[]
    else
      let remCost := cost.withoutSnowAndLegendary
      findSnowLegExactPayment? snowNeed legNeed remCost spend p #[] fun pSL uSL =>
        payUnitsNormalNoSL? pSL remCost spend uSL

/-- Pay a mana cost, requiring colored/colorless symbols first, then hybrid/twobrid,
then generic (CR 107.4e / 202 / 106.6). -/
def pay? (p : ManaPool) (cost : ManaCost) (spend : ManaSpend := {}) : Option ManaPool :=
  (p.payUnits? cost spend).map Prod.fst

def canPay (p : ManaPool) (cost : ManaCost) (spend : ManaSpend := {}) : Bool :=
  (p.pay? cost spend).isSome

/-- Pass 1 of `coveredMana`: greedily cover fixed colored, colorless, Phyrexian,
and degenerate `{c/c}` hybrid symbols. -/
def coverFixedPass (syms : Array ManaSymbol) (idx : Nat) (spend : ManaSpend)
    (pool : ManaPool) (fixedPaid : Nat) : ManaPool × Nat :=
  if hidx : idx < syms.size then
    match syms[idx]'hidx with
    | .colored c | .phyrexian c =>
      match pool.spendOne? (.colored c) spend with
      | some p' => coverFixedPass syms (idx + 1) spend p' (fixedPaid + 1)
      | none => coverFixedPass syms (idx + 1) spend pool fixedPaid
    | .colorless | .phyrexianColorless =>
      match pool.spendOne? .colorless spend with
      | some p' => coverFixedPass syms (idx + 1) spend p' (fixedPaid + 1)
      | none => coverFixedPass syms (idx + 1) spend pool fixedPaid
    | .hybrid a b | .hybridPhyrexian a b =>
      if a == b then
        match pool.spendOne? (.colored a) spend with
        | some p' => coverFixedPass syms (idx + 1) spend p' (fixedPaid + 1)
        | none => coverFixedPass syms (idx + 1) spend pool fixedPaid
      else
        coverFixedPass syms (idx + 1) spend pool fixedPaid
    | .snow | .legendary | .colorlessHybrid _ | .twobrid _ | .generic _ | .landDrop | .x =>
      coverFixedPass syms (idx + 1) spend pool fixedPaid
  else
    (pool, fixedPaid)
termination_by syms.size - idx

/-- Coverage helper for `spend.spendAsAnyType` on a snow/legendary-free cost. -/
private def coveredManaAnyTypeNoSL (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) : Nat := Id.run do
  let mut twobridCnt : Nat := 0
  let mut nonGenCnt : Nat := 0
  let mut genCnt : Nat := 0
  for s in cost.symbols do
    match s with
    | .snow | .legendary => pure ()
    | .twobrid _ => twobridCnt := twobridCnt + 1
    | .colored _ | .colorless | .hybrid _ _ | .hybridPhyrexian _ _ | .colorlessHybrid _ | .phyrexian _ | .phyrexianColorless =>
      nonGenCnt := nonGenCnt + 1
    | .generic n => genCnt := genCnt + n
    | .landDrop | .x => pure ()
  let (_, totalRem) := usableColorCounts p spend
  let (_, genRem) := usableColorCounts p { spend with forGeneric := true }
  let nonGenOnly := totalRem - genRem
  let tbPaid := Nat.min twobridCnt totalRem
  let usedNonGen1 := Nat.min tbPaid nonGenOnly
  let remGen1 := genRem - (tbPaid - usedNonGen1)
  let remNonGenOnly1 := nonGenOnly - usedNonGen1
  let nonGenPaid := Nat.min nonGenCnt (remGen1 + remNonGenOnly1)
  let usedNonGen2 := Nat.min nonGenPaid remNonGenOnly1
  let remGen2 := remGen1 - (nonGenPaid - usedNonGen2)
  let genPaid := Nat.min genCnt remGen2
  return 2 * tbPaid + nonGenPaid + genPaid

/-- Coverage helper for `spend.spendAsAnyType`: maximizes `{S}`/`{L}` coverage together
with twobrid (+2 MV per mana), non-generic colored/colorless/hybrid/Phyrexian (permitting
`.cantPayGeneric`), and generic (excluding `.cantPayGeneric`) coverage. -/
private def coveredManaAnyType (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) : Nat :=
  let (snowNeed, legNeed) := snowAndLegendaryCounts cost.symbols
  if snowNeed == 0 && legNeed == 0 then
    coveredManaAnyTypeNoSL p cost spend
  else
    let remCost := cost.withoutSnowAndLegendary
    coverSnowLegMax snowNeed legNeed remCost cost.manaValue spend p fun pRem =>
      coveredManaAnyTypeNoSL pRem remCost spend

/-- Coverage helper for `spend.spendAsAnyColor` on a snow/legendary-free cost. -/
private def coveredManaAnyColorNoSL (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) : Nat := Id.run do
  let mut pool := p
  let mut paid : Nat := 0
  let mut twobridCnt : Nat := 0
  let mut nonGenCnt : Nat := 0
  let mut genCnt : Nat := 0
  for s in cost.symbols do
    match s with
    | .colorless | .phyrexianColorless =>
      if let some p' := pool.spendOne? .colorless spend then
        pool := p'
        paid := paid + 1
    | .snow | .legendary => pure ()
    | .twobrid _ => twobridCnt := twobridCnt + 1
    | .colored _ | .hybrid _ _ | .hybridPhyrexian _ _ | .colorlessHybrid _ | .phyrexian _ => nonGenCnt := nonGenCnt + 1
    | .generic n => genCnt := genCnt + n
    | .landDrop | .x => pure ()
  let (_, totalRem) := usableColorCounts pool spend
  let (_, genRem) := usableColorCounts pool { spend with forGeneric := true }
  let nonGenOnly := totalRem - genRem
  let tbPaid := Nat.min twobridCnt totalRem
  let usedNonGen1 := Nat.min tbPaid nonGenOnly
  let remGen1 := genRem - (tbPaid - usedNonGen1)
  let remNonGenOnly1 := nonGenOnly - usedNonGen1
  let nonGenPaid := Nat.min nonGenCnt (remGen1 + remNonGenOnly1)
  let usedNonGen2 := Nat.min nonGenPaid remNonGenOnly1
  let remGen2 := remGen1 - (nonGenPaid - usedNonGen2)
  let genPaid := Nat.min genCnt remGen2
  return paid + 2 * tbPaid + nonGenPaid + genPaid

/-- Coverage helper for `spend.spendAsAnyColor`: covers `{C}` with actual colorless mana,
optimally maximizes `{S}`/`{L}` + remaining coverage, then covers twobrid symbols (+2 MV per mana)
and remaining symbols (+1 MV per mana). -/
private def coveredManaAnyColor (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) : Nat :=
  let (snowNeed, legNeed) := snowAndLegendaryCounts cost.symbols
  if snowNeed == 0 && legNeed == 0 then
    coveredManaAnyColorNoSL p cost spend
  else
    let remCost := cost.withoutSnowAndLegendary
    coverSnowLegMax snowNeed legNeed remCost cost.manaValue spend p fun pRem =>
      coveredManaAnyColorNoSL pRem remCost spend

/-- Coverage helper for non-empty `spend.spendColorAsAny` on a snow/legendary-free cost. -/
private def coveredManaWildNoSL (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) : Nat := Id.run do
  let wild := spend.spendColorAsAny
  let mut pool := p
  let mut paid : Nat := 0
  let mut wildNeed : Nat := 0
  for s in cost.symbols do
    match s with
    | .colorless | .phyrexianColorless =>
      if let some p' := pool.spendOne? .colorless spend then
        pool := p'; paid := paid + 1
    | .snow | .legendary => pure ()
    | .colored d | .phyrexian d =>
      if wild.contains d then wildNeed := wildNeed + 1
      else if let some p' := pool.spendOne? (.colored d) spend then
        pool := p'; paid := paid + 1
      else wildNeed := wildNeed + 1
    | .hybrid a b | .hybridPhyrexian a b =>
      if a == b then
        if wild.contains a then wildNeed := wildNeed + 1
        else if let some p' := pool.spendOne? (.colored a) spend then
          pool := p'; paid := paid + 1
        else wildNeed := wildNeed + 1
    | .colorlessHybrid _ | .twobrid _ | .generic _ | .landDrop | .x => pure ()
  for _ in [0 : wildNeed] do
    if let some (p', _) := pool.spendOneOfColors? wild spend then
      pool := p'; paid := paid + 1
    else break
  let (twobrids, hybrids, baseGeneric) := groupFlexibleSymbols cost
  let (rawCc, totalRem) := usableColorCounts pool spend
  let mut wildAvail :=
    (if wild.contains .white then rawCc.w else 0) +
    (if wild.contains .blue then rawCc.u else 0) +
    (if wild.contains .black then rawCc.b else 0) +
    (if wild.contains .red then rawCc.r else 0) +
    (if wild.contains .green then rawCc.g else 0)
  let mut natCc : ColorCounts := {
    w := if wild.contains .white then 0 else rawCc.w
    u := if wild.contains .blue then 0 else rawCc.u
    b := if wild.contains .black then 0 else rawCc.b
    r := if wild.contains .red then 0 else rawCc.r
    g := if wild.contains .green then 0 else rawCc.g
    c := rawCc.c
  }
  let mut remTotal := totalRem
  let mut remGen := baseGeneric
  for (c, k) in twobrids do
    let useNat := Nat.min k (natCc.get c)
    natCc := natCc.sub c useNat
    let useWild := Nat.min (k - useNat) wildAvail
    wildAvail := wildAvail - useWild
    let cov := useNat + useWild
    remTotal := remTotal - cov
    paid := paid + 2 * cov
    remGen := remGen + 2 * (k - cov)
  for (a, b, k) in hybrids do
    let useA := Nat.min k (natCc.getType a)
    natCc := natCc.subType a useA
    let useB := Nat.min (k - useA) (natCc.getType b)
    natCc := natCc.subType b useB
    let useWild := Nat.min (k - useA - useB) wildAvail
    wildAvail := wildAvail - useWild
    let cov := useA + useB + useWild
    remTotal := remTotal - cov
    paid := paid + cov
  return paid + Nat.min remTotal remGen

/-- Coverage helper for non-empty `spend.spendColorAsAny`, maximizing `{S}`/`{L}` + remaining
coverage when `cost` contains snow/legendary symbols. -/
private def coveredManaWild (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) : Nat :=
  let (snowNeed, legNeed) := snowAndLegendaryCounts cost.symbols
  if snowNeed == 0 && legNeed == 0 then
    coveredManaWildNoSL p cost spend
  else
    let remCost := cost.withoutSnowAndLegendary
    coverSnowLegMax snowNeed legNeed remCost cost.manaValue spend p fun pRem =>
      coveredManaWildNoSL pRem remCost spend

/-- Normal-mode coverage helper on a snow/legendary-free `cost`. -/
def coveredManaNormalNoSL (p : ManaPool) (cost : ManaCost) (spend : ManaSpend) : Nat :=
  -- Pass 1: cover fixed colored/colorless/Phyrexian symbols.
  let (pool, fixedPaid) := coverFixedPass cost.symbols 0 spend p 0
  -- Pass 2: backtrack over `.twobrid` and `.hybrid` symbols before `.generic`.
  let (twobrids, hybrids, baseGeneric) := groupFlexibleSymbols cost
  let (cc, totalRem) := usableColorCounts pool spend
  let (_, genRem) := usableColorCounts pool { spend with forGeneric := true }
  if twobrids.isEmpty && hybrids.isEmpty then
    fixedPaid + Nat.min genRem baseGeneric
  else if genRem == totalRem then
    let totalHybrids := hybrids.foldl (fun acc (_, _, k) => acc + k) 0
    solveTwobridsCover twobrids.toList hybrids.toList totalHybrids
      cc totalRem fixedPaid baseGeneric cost.manaValue fixedPaid
  else
    -- Pool contains `.cantPayGeneric` units: cap generic coverage by `genRem`.
    let totalHybrids := hybrids.foldl (fun acc (_, _, k) => acc + k) 0
    let raw := solveTwobridsCover twobrids.toList hybrids.toList totalHybrids
      cc totalRem fixedPaid baseGeneric cost.manaValue fixedPaid
    let nonGenCap := fixedPaid + 2 * (twobrids.foldl (fun a (_, k) => a + k) 0) + totalHybrids
    Nat.min raw (nonGenCap + genRem)

/-- How much of `cost` this pool can cover, in mana (CR 202.3). Fixed
colored/colorless symbols, `{S}`/`{L}` source-qualified symbols, and
hybrid/twobrid symbols are matched optimally before generic slots, honoring
CR 609.4b any-color mana spending on `spend`. -/
def coveredMana (p : ManaPool) (cost : ManaCost) (spend : ManaSpend := {}) : Nat :=
  if spend.spendAsAnyType then
    Nat.min (coveredManaAnyType p cost spend) cost.manaValue
  else if spend.spendAsAnyColor then
    Nat.min (coveredManaAnyColor p cost spend) cost.manaValue
  else if !spend.spendColorAsAny.isColorless then
    Nat.min (coveredManaWild p cost spend) cost.manaValue
  else
    let (snowNeed, legNeed) := snowAndLegendaryCounts cost.symbols
    if snowNeed == 0 && legNeed == 0 then
      coveredManaNormalNoSL p cost spend
    else
      let remCost := cost.withoutSnowAndLegendary
      coverSnowLegMax snowNeed legNeed remCost cost.manaValue spend p fun pRem =>
        coveredManaNormalNoSL pRem remCost spend

/-- One `{C}×n` fragment, plus optional restriction labels. -/
def poolPart (letter : String) (free elf inst : Nat) (hero := 0) (villain := 0)
    (cantNonartifact := 0) (creature := 0) : List String :=
  (if free > 0 then [s!"\{{letter}}×{free}"] else []) ++
  (if elf > 0 then [s!"\{{letter}}×{elf} (Elf)"] else []) ++
  (if inst > 0 then [s!"\{{letter}}×{inst} (instant/sorcery)"] else []) ++
  (if hero > 0 then [s!"\{{letter}}×{hero} (Hero)"] else []) ++
  (if villain > 0 then [s!"\{{letter}}×{villain} (Villain)"] else []) ++
  (if creature > 0 then [s!"\{{letter}}×{creature} (creature source)"] else []) ++
  (if cantNonartifact > 0 then [s!"\{{letter}}×{cantNonartifact} (not nonartifact spell)"] else [])

private def isCompactPoolRestriction (r : ManaSpendRestriction) : Bool :=
  r == .elf || r == .instantOrSorcery || r == .hero || r == .villain ||
    r == .creatureSource || r == .cantNonartifact

def toNotation (p : ManaPool) : String :=
  if p.isEmpty then "{}"
  else
    let types : List (String × ManaType) :=
      [("W", .colored .white), ("U", .colored .blue), ("B", .colored .black),
       ("R", .colored .red), ("G", .colored .green), ("C", .colorless)]
    let otherRestricted :=
      p.units.toList.filterMap fun u =>
        match u.restriction with
        | some r => if isCompactPoolRestriction r then none else some s!"\{{u.mana.letter}} ({r.label})"
        | none => none
    let parts :=
      (types.map fun (letter, t) =>
        poolPart letter (p.unrestricted t) (p.getElf t) (p.getInst t)
          (p.getHero t) (p.getVillain t) (p.countRestricted t .cantNonartifact)
          (p.getCreature t)).flatten ++
      otherRestricted
    String.intercalate " " parts

instance : ToString ManaPool where
  toString := toNotation

theorem empty_isEmpty : ManaPool.empty.isEmpty = true := rfl

end ManaPool

end Mtg.Engine
