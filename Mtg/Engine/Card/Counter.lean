import Mtg.Engine.Card.Text

/-!
# Counters (CR 122)

The counter kinds a permanent can carry (CR 122); `Status` stores each kind in
its own field.
-/

namespace Mtg.Engine

/-- A kind of counter a permanent or player can have (CR 122.1 / 122.1b).
Includes all 15 CR 122.1b keyword counters (`flying`, `firstStrike`,
`doubleStrike`, `deathtouch`, `decayed`, `exalted`, `haste`, `hexproof`,
`indestructible`, `lifelink`, `menace`, `reach`, `shadow`, `trample`,
`vigilance`), mapped to `KeywordAbility` by `CounterKind.grantedKeyword?`. -/
inductive CounterKind where
  | plusOnePlusOne
  | minusOneMinusOne
  | loyalty
  | hope
  | charge
  | stun
  | shield
  | finality
  | plan
  | burden
  | quest
  | invasion
  | influence
  | trample
  | indestructible
  | lifelink
  | hone
  | shadow
  | lore
  | story
  | time
  | haste
  | vigilance
  | flying
  | menace
  | reach
  | deathtouch
  | firstStrike
  | doubleStrike
  | decayed
  | exalted
  | hexproof
  | poison
  | peace
  | promotion
  | vow
  | contract
  | odor
  | tide
  | acorn
  | tower
  | page
  | saurian
  | void
  | incarnation
  | growth
  | study
  | pressure
  | defense
  | dream
  | hoofprint
  | fire
  | conqueror
  | experience
  | ice
  | age
  | film
  | ingenuity
  | fuse
  | fade
  | hatchling
  | luck
  | blight
  | soul
  | cell
  | point
  | minusZeroMinusOne
  | rally
  | gold
  | energy
  | corpse
  | hour
  | omen
  | invitation
  | feeding
  | bait
  | divinity
  | fellowship
  | incubation
  | revival
  | stash
  | wish
  | minusTwoMinusOne
  | level
  | soot
  | primeval
  | basePowerFour
  | baseToughnessFour
  | milk
  | release
  | possession
  | rev
  | nest
  | slumber
  | coin
  | flood
  | supply
  | ingredient
  | memory
  | bounty
  | fate
  | everything
  | oil
  | collection
  | loot
  | hit
  | rad
  | brain
  | muster
  | impostor
  | bloodstain
  | unlock
  | duty
  | net
  | bore
  | dread
  | chorus
  | landmark
  | verse
  | unity
  | ribbon
  | exposure
  | eruption
  | takeover
  | skewer
  | blessing
  | storage
  | suspect
  | rejection
  | night
  | slime
  | mining
  | javelin
  | petal
  | brick
  | reprieve
  | intel
deriving Inhabited, BEq, DecidableEq

namespace CounterKind

/-- Oracle name of this counter, without the word `counter` (`+1/+1`, `stun`,
`first strike`). -/
def oracleName : CounterKind → String
  | .plusOnePlusOne => "+1/+1"
  | .minusOneMinusOne => "-1/-1"
  | .loyalty => "loyalty"
  | .hope => "hope"
  | .charge => "charge"
  | .stun => "stun"
  | .shield => "shield"
  | .finality => "finality"
  | .plan => "plan"
  | .burden => "burden"
  | .quest => "quest"
  | .invasion => "invasion"
  | .influence => "influence"
  | .trample => "trample"
  | .indestructible => "indestructible"
  | .lifelink => "lifelink"
  | .hone => "hone"
  | .shadow => "shadow"
  | .lore => "lore"
  | .story => "story"
  | .time => "time"
  | .haste => "haste"
  | .vigilance => "vigilance"
  | .flying => "flying"
  | .menace => "menace"
  | .reach => "reach"
  | .deathtouch => "deathtouch"
  | .firstStrike => "first strike"
  | .doubleStrike => "double strike"
  | .decayed => "decayed"
  | .exalted => "exalted"
  | .hexproof => "hexproof"
  | .poison => "poison"
  | .peace => "peace"
  | .promotion => "promotion"
  | .vow => "vow"
  | .contract => "contract"
  | .odor => "odor"
  | .tide => "tide"
  | .acorn => "acorn"
  | .tower => "tower"
  | .page => "page"
  | .saurian => "saurian"
  | .void => "void"
  | .incarnation => "incarnation"
  | .growth => "growth"
  | .study => "study"
  | .pressure => "pressure"
  | .defense => "defense"
  | .dream => "dream"
  | .hoofprint => "hoofprint"
  | .fire => "fire"
  | .conqueror => "conqueror"
  | .experience => "experience"
  | .ice => "ice"
  | .age => "age"
  | .film => "film"
  | .ingenuity => "ingenuity"
  | .fuse => "fuse"
  | .fade => "fade"
  | .hatchling => "hatchling"
  | .luck => "luck"
  | .blight => "blight"
  | .soul => "soul"
  | .cell => "cell"
  | .point => "point"
  | .minusZeroMinusOne => "-0/-1"
  | .rally => "rally"
  | .gold => "gold"
  | .energy => "energy"
  | .corpse => "corpse"
  | .hour => "hour"
  | .omen => "omen"
  | .invitation => "invitation"
  | .feeding => "feeding"
  | .bait => "bait"
  | .divinity => "divinity"
  | .fellowship => "fellowship"
  | .incubation => "incubation"
  | .revival => "revival"
  | .stash => "stash"
  | .wish => "wish"
  | .minusTwoMinusOne => "-2/-1"
  | .level => "level"
  | .soot => "soot"
  | .primeval => "primeval"
  | .basePowerFour => "base power 4"
  | .baseToughnessFour => "base toughness 4"
  | .milk => "milk"
  | .release => "release"
  | .possession => "possession"
  | .rev => "rev"
  | .nest => "nest"
  | .slumber => "slumber"
  | .coin => "coin"
  | .flood => "flood"
  | .supply => "supply"
  | .ingredient => "ingredient"
  | .memory => "memory"
  | .bounty => "bounty"
  | .fate => "fate"
  | .everything => "everything"
  | .oil => "oil"
  | .collection => "collection"
  | .loot => "loot"
  | .hit => "hit"
  | .rad => "rad"
  | .brain => "brain"
  | .muster => "muster"
  | .impostor => "impostor"
  | .bloodstain => "bloodstain"
  | .unlock => "unlock"
  | .duty => "duty"
  | .net => "net"
  | .bore => "bore"
  | .dread => "dread"
  | .chorus => "chorus"
  | .landmark => "landmark"
  | .verse => "verse"
  | .unity => "unity"
  | .ribbon => "ribbon"
  | .exposure => "exposure"
  | .eruption => "eruption"
  | .takeover => "takeover"
  | .skewer => "skewer"
  | .blessing => "blessing"
  | .storage => "storage"
  | .suspect => "suspect"
  | .rejection => "rejection"
  | .night => "night"
  | .slime => "slime"
  | .mining => "mining"
  | .javelin => "javelin"
  | .petal => "petal"
  | .brick => "brick"
  | .reprieve => "reprieve"
  | .intel => "intel"

/-- Every counter kind, in constructor order. -/
def all : List CounterKind := [
  .plusOnePlusOne, .minusOneMinusOne, .loyalty, .hope, .charge, .stun, .shield,
  .finality, .plan, .burden, .quest, .invasion, .influence, .trample,
  .indestructible, .lifelink, .hone, .shadow, .lore, .story, .time, .haste,
  .vigilance, .flying, .menace, .reach, .deathtouch, .firstStrike, .doubleStrike,
  .decayed, .exalted, .hexproof, .poison, .peace, .promotion, .vow,
  .contract, .odor, .tide, .acorn, .tower, .page, .saurian, .void, .incarnation, .growth, .study, .pressure, .defense, .dream, .hoofprint, .fire, .conqueror, .experience, .ice, .age, .film, .ingenuity, .fuse, .fade, .hatchling, .luck, .blight, .soul, .cell, .point, .minusZeroMinusOne, .rally, .gold, .energy, .corpse, .hour, .omen, .invitation, .feeding, .bait, .divinity, .fellowship, .incubation, .revival, .stash, .wish, .minusTwoMinusOne, .level, .soot, .primeval, .basePowerFour, .baseToughnessFour, .milk, .release, .possession, .rev, .nest, .slumber, .coin, .flood, .supply, .ingredient, .memory, .bounty, .fate, .everything, .oil, .collection, .loot, .hit, .rad, .brain, .muster, .impostor, .bloodstain, .unlock, .duty, .net, .bore, .dread, .chorus, .landmark, .verse, .unity, .ribbon, .exposure, .eruption, .takeover, .skewer, .blessing, .storage, .suspect, .rejection, .night, .slime, .mining, .javelin, .petal, .brick, .reprieve, .intel
]

private def words (s : String) : List String :=
  s.splitOn " " |>.filter (· != "")

/-- English for putting `n` counters of this kind (`a stun counter`,
`two` is printed as a digit: `2 shield counters`). -/
def countersPhrase (kind : CounterKind) (n : Nat) : String :=
  let name := kind.oracleName
  if n == 1 then s!"{indefinite name} {name} counter" else s!"{n} {name} counters"

/-- Longest kind name at the front of `toks`. -/
def ofPrefix (toks : List String) : Option (CounterKind × Nat) :=
  all.foldl (fun best k =>
    let name := words k.oracleName
    if name.isPrefixOf toks then
      match best with
      | none => some (k, name.length)
      | some (_, n) => if name.length > n then some (k, name.length) else best
    else best) none

/-- `a`/`an`/`N` plus a counter name plus `counter` or `counters`.
The third component is how many tokens were consumed. -/
def matchPhrase (toks : List String) : Option (Nat × CounterKind × Nat) :=
  match toks with
  | article :: rest =>
    let counted : Option (Nat × List String) :=
      if article == "a" || article == "an" then some (1, rest)
      else if !article.isEmpty && article.all Char.isDigit then
        article.toNat?.map (·, rest)
      else none
    match counted with
    | none => none
    | some (n, afterCount) =>
      match ofPrefix afterCount with
      | none => none
      | some (k, nameLen) =>
        match afterCount.drop nameLen with
        | word :: _ =>
          if word == "counter" || word == "counters" then
            some (n, k, 1 + nameLen + 1)
          else none
        | [] => none
  | [] => none

end CounterKind

/-- Multiset of counters carried by an object or placed as it enters (CR 122.1). -/
abbrev CounterBag := Array (CounterKind × Nat)

namespace CounterBag

/-- Total count of `k` in `bag`. -/
def count (bag : CounterBag) (k : CounterKind) : Nat :=
  (bag.filter (·.1 == k)).foldl (fun acc (_, n) => acc + n) 0

/-- Canonicalize `bag` by summing counts per kind in `CounterKind.all` order
and omitting kinds with count `0` (CR 122.1). -/
def canonical (bag : CounterBag) : CounterBag :=
  CounterKind.all.foldl (fun acc k =>
    let n := bag.count k
    if n > 0 then acc.push (k, n) else acc) #[]

/-- A `CounterBag` is canonical when its counter kinds form a sublist of
`CounterKind.all` (hence ordered by `CounterKind.all` with no duplicates) and
every entry carries a positive count. -/
def Canonical (bag : CounterBag) : Prop :=
  (bag.toList.map Prod.fst).Sublist CounterKind.all ∧
  ∀ p ∈ bag.toList, 0 < p.2

/-- Add `n` counters of kind `k` to `bag` (no-op when `n == 0`). -/
def add (bag : CounterBag) (k : CounterKind) (n : Nat) : CounterBag :=
  if n == 0 then canonical bag
  else
    let next : CounterBag :=
      match bag.findIdx? (·.1 == k) with
      | some idx => bag.modify idx (fun (_, m) => (k, m + n))
      | none => bag.push (k, n)
    canonical next

/-- Remove up to `n` counters of kind `k` from `bag` (CR 122.1). -/
def sub (bag : CounterBag) (k : CounterKind) (n : Nat) : CounterBag :=
  if n == 0 then canonical bag
  else
    let cur := bag.count k
    let without := bag.filter (·.1 != k)
    let next : CounterBag := if cur > n then without.push (k, cur - n) else without
    canonical next

/-- Set the count of `k` in `bag` to `n` (removing `k` when `n == 0`). -/
def set (bag : CounterBag) (k : CounterKind) (n : Nat) : CounterBag :=
  let without := bag.filter (·.1 != k)
  let next : CounterBag := if n == 0 then without else without.push (k, n)
  canonical next

/-- Merge two counter bags by summing counts for each kind. -/
def merge (a b : CounterBag) : CounterBag :=
  canonical (b.foldl (fun acc (k, n) => acc.add k n) a)

private theorem canonicalFold_toList (bag : CounterBag) (ks : List CounterKind)
    (acc : CounterBag) :
    (ks.foldl (fun acc k =>
      let n := bag.count k
      if n > 0 then acc.push (k, n) else acc) acc).toList =
    acc.toList ++ ks.filterMap (fun k =>
      if bag.count k > 0 then some (k, bag.count k) else none) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.filterMap_cons]
    by_cases hpos : bag.count k > 0
    · simp only [hpos, ↓reduceIte]
      rw [ih]
      simp [Array.toList_push, List.append_assoc]
    · simp only [hpos, ↓reduceIte]
      rw [ih]

theorem canonical_toList (bag : CounterBag) :
    bag.canonical.toList =
      CounterKind.all.filterMap (fun k =>
        if bag.count k > 0 then some (k, bag.count k) else none) := by
  simpa [canonical] using canonicalFold_toList bag CounterKind.all #[]

private theorem map_fst_filterMap_sublist (bag : CounterBag) (ks : List CounterKind) :
    ((ks.filterMap (fun k =>
        if bag.count k > 0 then some (k, bag.count k) else none)).map Prod.fst).Sublist ks := by
  induction ks with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filterMap_cons]
    by_cases hpos : bag.count k > 0
    · simp only [hpos, ↓reduceIte, List.map_cons]
      exact List.Sublist.cons_cons k ih
    · simp only [hpos, ↓reduceIte]
      exact List.Sublist.cons k ih

theorem canonical_isCanonical (bag : CounterBag) : bag.canonical.Canonical := by
  refine ⟨?_, ?_⟩
  · rw [canonical_toList]
    exact map_fst_filterMap_sublist bag CounterKind.all
  · intro p hp
    rw [canonical_toList, List.mem_filterMap] at hp
    rcases hp with ⟨k, _, hk⟩
    by_cases hpos : bag.count k > 0
    · simp only [hpos, ↓reduceIte, Option.some.injEq] at hk
      rw [← hk]
      exact hpos
    · simp [hpos] at hk

theorem add_isCanonical (bag : CounterBag) (k : CounterKind) (n : Nat) :
    (bag.add k n).Canonical := by
  unfold add
  split
  · exact canonical_isCanonical bag
  · exact canonical_isCanonical _

theorem sub_isCanonical (bag : CounterBag) (k : CounterKind) (n : Nat) :
    (bag.sub k n).Canonical := by
  unfold sub
  split
  · exact canonical_isCanonical bag
  · exact canonical_isCanonical _

theorem set_isCanonical (bag : CounterBag) (k : CounterKind) (n : Nat) :
    (bag.set k n).Canonical := by
  unfold set
  exact canonical_isCanonical _

theorem merge_isCanonical (a b : CounterBag) : (a.merge b).Canonical := by
  unfold merge
  exact canonical_isCanonical _

end CounterBag

end Mtg.Engine
