import Mtg.Engine.Card.Primitives
import Mtg.Engine.Card.TextChangeDerive

/-!
# Runtime Mana Types and Spending Restrictions (Layer 0 — CR 106, 605)

Layer-0 evaluated mana types (`ManaType`, `ManaOutput`) and pure compositional
mana spending restrictions (`ManaObjectPred`, `ManaAbilityPred`,
`SpellRiderSpec`, `ManaSpend`, `ManaSpendRestriction`), anchored to the
6 November 2026 Comprehensive Rules (CR 106.1, 106.6, 106.12, 605).

Kept below `Mtg.Engine.Mana` (and below `Mtg.Engine.Card.Expr`) so `ManaPool`
cost payment (`canPay` / `pay?`) stays pure, `Game`-free, and strictly acyclic
while `Mtg.Engine.Card.ManaSpec` generalizes `ManaSpec` / `ManaPoolPalette`
over `ValueExpr`, `ObjectExpr`, and `PlayerExpr`.
-/

namespace Mtg.Engine

/-- A type of mana that can exist in a mana pool (CR 106.1b). -/
inductive ManaType where
  | colored (color : Color)
  | colorless
deriving DecidableEq, Inhabited, BEq

namespace ManaType

def letter : ManaType → String
  | .colored c => c.letter
  | .colorless => "C"

instance : ToString ManaType where
  toString
    | .colored c => toString c
    | .colorless => "colorless"

end ManaType

/-- One mana of each of the five colors (CR 105.1 / 106.1a). -/
def anyColorMana : Array ManaType :=
  (Color.all.map ManaType.colored).toArray

/-- Oracle mana symbols for these types, e.g. `{G}{U}` or `{G} or {U}`. -/
def manaSymbolsText (types : Array ManaType) (sep : String := "") : String :=
  String.intercalate sep (types.toList.map (fun t => s!"\{{t.letter}}"))

/-- The evaluated mana a mana ability can add (CR 106.1). -/
inductive ManaOutput where
  /-- Exactly these mana. -/
  | fixed (mana : Array ManaType)
  /-- `amount` mana of one type chosen from `types`. -/
  | oneOf (types : Array ManaType) (amount : Nat)
  /-- `amount` mana in any combination of `types`. -/
  | combination (types : Array ManaType) (amount : Nat)
  /-- One mana of a color (or type when `includeColorless` is true, e.g.
  Reflecting Pool, CR 106.7) among `allowed`; naming an absent type adds no
  mana (CR 106.1, e.g. Mox Amber, Arcane Signet, Exotic Orchard). -/
  | colorAmong (allowed : Array ManaType) (includeColorless : Bool := false)
  /-- `amount` mana of different colors chosen from `types` (e.g. Firemind Vessel, Interplanar Beacon). -/
  | distinctColors (types : Array ManaType) (amount : Nat)
deriving DecidableEq, Inhabited, BEq

namespace ManaOutput

private def filterAmong (allowed : Array ManaType) (includeColorless : Bool) : Array ManaType :=
  if includeColorless then allowed
  else allowed.filter (fun | .colored _ => true | .colorless => false)

/-- Mana types this output can include. -/
def types : ManaOutput → Array ManaType
  | .fixed m => m.foldl (fun acc t => if acc.contains t then acc else acc.push t) #[]
  | .oneOf ts n | .combination ts n => if n == 0 then #[] else ts
  | .distinctColors ts n => if n == 0 || ts.size < n then #[] else ts
  | .colorAmong _ includeColorless =>
    if includeColorless then anyColorMana.push .colorless else anyColorMana

/-- Mana types this output can actually produce a positive amount of (CR 106.7).
Unlike `types`, `.colorAmong allowed` only includes types present in `allowed`. -/
def producibleTypes : ManaOutput → Array ManaType
  | .fixed m => m.foldl (fun acc t => if acc.contains t then acc else acc.push t) #[]
  | .oneOf ts n | .combination ts n => if n == 0 then #[] else ts
  | .distinctColors ts n => if n == 0 || ts.size < n then #[] else ts
  | .colorAmong allowed includeColorless =>
    (filterAmong allowed includeColorless).foldl
      (fun acc t => if acc.contains t then acc else acc.push t) #[]

/-- The mana added when the player names `t`: all of it `t` where the
ability allows a choice. -/
def withType (out : ManaOutput) (t : ManaType) : Option (Array ManaType) :=
  match out with
  | .fixed m => if m.contains t then some m else none
  | .oneOf ts n | .combination ts n =>
    if ts.contains t then some (Array.replicate n t) else none
  | .colorAmong allowed includeColorless =>
    match t with
    | .colored _ => some (if allowed.contains t then #[t] else #[])
    | .colorless =>
      if includeColorless then some (if allowed.contains .colorless then #[.colorless] else #[])
      else none
  | .distinctColors ts n =>
    if n == 1 && ts.contains t then some #[t] else none

/-- Index-bounded loop helper for `multisetChoicesGo`. -/
def multisetChoicesLoop (ts : Array ManaType) (acc : Array ManaType)
    (go : Nat → Array ManaType → Array (Array ManaType))
    (idx : Nat) (out : Array (Array ManaType)) : Array (Array ManaType) :=
  if hidx : idx < ts.size then
    multisetChoicesLoop ts acc go (idx + 1) (out ++ go idx (acc.push (ts[idx]'hidx)))
  else
    out
termination_by ts.size - idx

/-- Recursive accumulator helper for `multisetChoices`. -/
def multisetChoicesGo (ts : Array ManaType) :
    Nat → Nat → Array ManaType → Array (Array ManaType)
  | _, 0, acc => #[acc]
  | startIdx, rem' + 1, acc =>
    multisetChoicesLoop ts acc (fun idx acc' => multisetChoicesGo ts idx rem' acc') startIdx #[]

/-- Distinct multisets of `n` mana types chosen from `ts` in `ts` index order. -/
def multisetChoices (ts : Array ManaType) (n : Nat) : Array (Array ManaType) :=
  if n == 0 then #[#[]]
  else if ts.isEmpty then #[]
  else multisetChoicesGo ts 0 n #[]

/-- Index-bounded loop helper for `distinctChoicesGo` (skips types already in `acc` so every
emitted tuple has pairwise-distinct elements even if `ts` contains duplicates). -/
def distinctChoicesLoop (ts : Array ManaType) (acc : Array ManaType)
    (go : Nat → Array ManaType → Array (Array ManaType))
    (idx : Nat) (out : Array (Array ManaType)) : Array (Array ManaType) :=
  if hidx : idx < ts.size then
    let t := ts[idx]'hidx
    let nextOut := if acc.contains t then out else out ++ go (idx + 1) (acc.push t)
    distinctChoicesLoop ts acc go (idx + 1) nextOut
  else
    out
termination_by ts.size - idx

/-- Recursive accumulator helper for `distinctChoices` (strictly increasing indices, distinct values). -/
def distinctChoicesGo (ts : Array ManaType) :
    Nat → Nat → Array ManaType → Array (Array ManaType)
  | _, 0, acc => #[acc]
  | startIdx, rem' + 1, acc =>
    distinctChoicesLoop ts acc (fun idx acc' => distinctChoicesGo ts idx rem' acc') startIdx #[]

/-- Distinct subsets of `n` different mana types chosen from `ts` in `ts` index order. -/
def distinctChoices (ts : Array ManaType) (n : Nat) : Array (Array ManaType) :=
  if n == 0 then #[#[]]
  else if ts.size < n then #[]
  else distinctChoicesGo ts 0 n #[]

/-- All distinct non-empty mana tuples this output can add (including mixed-color
tuples for `.combination ts n`, CR 106.1). -/
def allChoices (out : ManaOutput)
    (dedupTypes : Array ManaType → Array ManaType := id) : Array (Array ManaType) :=
  match out with
  | .fixed m => if m.isEmpty then #[] else #[m]
  | .oneOf ts n =>
    if n == 0 then #[]
    else (dedupTypes ts).map (fun t => Array.replicate n t)
  | .combination ts n =>
    if n == 0 then #[]
    else multisetChoices (dedupTypes ts) n
  | .distinctColors ts n =>
    if n == 0 then #[]
    else distinctChoices (dedupTypes ts) n
  | .colorAmong allowed includeColorless =>
    (dedupTypes (filterAmong allowed includeColorless)).map (fun t => #[t])

/-- Whether the ability can add exactly `mana`. -/
def allows (out : ManaOutput) (mana : Array ManaType) : Bool :=
  let count (a : Array ManaType) (t : ManaType) := (a.filter (· == t)).size
  match out with
  | .fixed m => m.size == mana.size && m.all (fun t => count m t == count mana t)
  | .oneOf ts n =>
    mana.size == n &&
      (match mana[0]? with
       | some t => ts.contains t && mana.all (· == t)
       | none => true)
  | .combination ts n => mana.size == n && mana.all ts.contains
  | .distinctColors ts n =>
    mana.size == n && mana.all ts.contains && mana.all (fun t => count mana t == 1)
  | .colorAmong allowed includeColorless =>
    let ok := filterAmong allowed includeColorless
    mana.isEmpty || (mana.size == 1 && mana.all ok.contains)

/-- How much mana this output adds. -/
def amount : ManaOutput → Nat
  | .fixed m => m.size
  | .oneOf ts n | .combination ts n => if ts.isEmpty then 0 else n
  | .distinctColors ts n => if ts.size < n then 0 else n
  | .colorAmong allowed includeColorless =>
    if (filterAmong allowed includeColorless).isEmpty then 0 else 1

end ManaOutput

/-- Mana symbols `{W}`/`{G}`/`{C}` are not color words and are unchanged by Layer 3
text-changing effects (CR 107.4 / 612.2). -/
instance : HasTextChange ManaOutput where
  applyTextChanges _ out := out

/-- Boolean predicate over an object's types, supertypes, and subtypes for
compositional mana spending restrictions (CR 106.6). -/
inductive ManaObjectPred where
  | any
  | hasType (cardType : CardType)
  | hasSupertype (supertype : Supertype)
  | hasSubtype (subtype : CardSubtype)
  | hasChosenSubtype
  | isCommander
  | isColorless
  | isMulticolored
  /-- Monocolored spell of `color` (exact color set `{color}`, CR 105.2a; e.g. Throne of Eldraine). -/
  | isMonocoloredOfColor (color : Color)
  /-- Monocolored spell of the color chosen on the mana-producing source (resolved on mana production). -/
  | isMonocoloredOfChosenColor
  | manaValueAtLeast (n : Nat)
  | manaValueAtMost (n : Nat)
  | isOutlaw
  | notOwnedByCaster
  | hasXInManaCost
  | hasFreerunning
  | hasDevoid
  | faceDown
  | not (pred : ManaObjectPred)
  | and (lhs rhs : ManaObjectPred)
  | or (lhs rhs : ManaObjectPred)
deriving DecidableEq, Inhabited, BEq, HasTextChange

/-- Bonus effect rider granted to a spell cast using mana carrying this restriction
or rider (CR 106.6 / 106.12). -/
inductive SpellRiderSpec where
  /-- "and that spell can't be countered" (CR 106.6 / 101.2). -/
  | cantBeCountered
  /-- "if that mana is spent on a [pred] spell, that spell can't be countered" (CR 106.6 / 101.2, e.g. Boseiju, Who Shelters All). -/
  | cantBeCounteredIf (pred : ManaObjectPred)
  /-- "if that mana is spent on a creature spell, it gains haste" (CR 106.6). -/
  | gainsHaste
  /-- "if that mana is spent on a [pred] spell, it gains haste until end of turn" (CR 106.6, e.g. Carnelian Orb of Dragonkind). -/
  | gainsHasteIf (pred : ManaObjectPred)
  /-- "that creature enters with `n` additional +1/+1 counter(s) on it" (CR 106.6 / 614.1c). -/
  | entersWithPlusOneCounters (n : Nat := 1)
  /-- "if that mana is spent to cast a [pred] spell, that creature enters with `n` additional
  +1/+1 counter(s) on it" (CR 106.6 / 614.1c, e.g. Animal Attendant). -/
  | entersWithPlusOneCountersIf (pred : ManaObjectPred) (n : Nat := 1)
  /-- "If you spend this mana to cast your commander, it enters with a number of additional
  +1/+1 counters on it equal to the number of times it's been cast from the command zone this game" (Opal Palace). -/
  | commanderCastCountPlusOneCounters
  /-- "When you spend this mana to cast your commander, scry X, where X is the number of times
  it's been cast from the command zone this game" (Study Hall, CR 603.7). -/
  | onCommanderCastScryCount
  /-- "When you spend this mana to cast a spell or activate an ability, copy that spell or
  ability. You may choose new targets for the copy." (Sunken Palace, CR 603.7 / 707.10). -/
  | copySpellOrAbility
  /-- "When you spend this mana to cast a [pred] spell, you may exile that spell instead of
  putting it into its owner's graveyard as it resolves" (linked to the mana's producing source;
  CR 603.7 / 614.1a, e.g. Forger's Foundry). -/
  | onCastMayExileLinkedToSource (pred : ManaObjectPred)
deriving DecidableEq, Inhabited, BEq, HasTextChange

namespace ManaObjectPred

/-- Conjunction of predicates (empty array = `.any`). -/
def allOf (ps : Array ManaObjectPred) : ManaObjectPred :=
  match ps.toList with
  | [] => .any
  | [p] => p
  | p :: rest => rest.foldl .and p

/-- Right-associated disjunction of predicates (empty array = `.not .any`). -/
def anyOf (ps : Array ManaObjectPred) : ManaObjectPred :=
  let rec go : List ManaObjectPred → ManaObjectPred
    | [] => .not .any
    | [p] => p
    | p :: rest => .or p (go rest)
  go ps.toList

/-- Resolve `.hasChosenSubtype` against a concrete chosen subtype (or `.not .any`
when no subtype was chosen, making the mana unspendable per Secluded Courtyard's ruling). -/
def resolveChosenSubtype (chosen? : Option CardSubtype) : ManaObjectPred → ManaObjectPred
  | .hasChosenSubtype =>
    match chosen? with
    | some sub => .hasSubtype sub
    | none => .not .any
  | .not p => .not (p.resolveChosenSubtype chosen?)
  | .and a b => .and (a.resolveChosenSubtype chosen?) (b.resolveChosenSubtype chosen?)
  | .or a b => .or (a.resolveChosenSubtype chosen?) (b.resolveChosenSubtype chosen?)
  | other => other

/-- Resolve `.isMonocoloredOfChosenColor` against a concrete chosen color (or `.not .any`
when no color was chosen, making the mana unspendable). -/
def resolveChosenColor (chosen? : Option Color) : ManaObjectPred → ManaObjectPred
  | .isMonocoloredOfChosenColor =>
    match chosen? with
    | some c => .isMonocoloredOfColor c
    | none => .not .any
  | .not p => .not (p.resolveChosenColor chosen?)
  | .and a b => .and (a.resolveChosenColor chosen?) (b.resolveChosenColor chosen?)
  | .or a b => .or (a.resolveChosenColor chosen?) (b.resolveChosenColor chosen?)
  | other => other

/-- Evaluate `pred` against an object's `(types, supertypes, subtypes, isCommander, manaValue, hasXInManaCost, isColorless, hasFreerunning, hasDevoid, notOwnedByCaster, isFaceDown, isMulticolored, colors)`. -/
def satisfies (pred : ManaObjectPred) (types : Array CardType)
    (supertypes : Array Supertype) (subtypes : Array CardSubtype)
    (isCommander : Bool := false) (manaValue : Nat := 0)
    (hasXInManaCost : Bool := false) (isColorless : Bool := false)
    (hasFreerunning : Bool := false) (hasDevoid : Bool := false)
    (notOwnedByCaster : Bool := false) (isFaceDown : Bool := false)
    (isMulticolored : Bool := false) (colors : ColorSet := ColorSet.empty) : Bool :=
  match pred with
  | .any => true
  | .hasType t => types.contains t
  | .hasSupertype s => supertypes.contains s
  | .hasSubtype s => subtypes.contains s
  | .hasChosenSubtype => false
  | .isCommander => isCommander
  | .isColorless => isColorless
  | .isMulticolored => isMulticolored
  | .isMonocoloredOfColor c => !isColorless && !isMulticolored && colors == ColorSet.singleton c
  | .isMonocoloredOfChosenColor => false
  | .manaValueAtLeast n => manaValue ≥ n
  | .manaValueAtMost n => manaValue ≤ n
  | .isOutlaw =>
    subtypes.any fun s =>
      s == .assassin || s == .mercenary || s == .pirate || s == .rogue || s == .warlock
  | .notOwnedByCaster => notOwnedByCaster
  | .hasXInManaCost => hasXInManaCost
  | .hasFreerunning => hasFreerunning
  | .hasDevoid => hasDevoid
  | .faceDown => isFaceDown
  | .not p => !p.satisfies types supertypes subtypes isCommander manaValue hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown isMulticolored colors
  | .and a b =>
    a.satisfies types supertypes subtypes isCommander manaValue hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown isMulticolored colors &&
      b.satisfies types supertypes subtypes isCommander manaValue hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown isMulticolored colors
  | .or a b =>
    a.satisfies types supertypes subtypes isCommander manaValue hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown isMulticolored colors ||
      b.satisfies types supertypes subtypes isCommander manaValue hasXInManaCost isColorless hasFreerunning hasDevoid notOwnedByCaster isFaceDown isMulticolored colors

/-- Short English modifier phrase for `pred` (used in `ManaSpendRestriction.label`). -/
def label : ManaObjectPred → String
  | .any => "any"
  | .hasType t => t.oracleWord
  | .hasSupertype s => s.oracleWord
  | .hasSubtype s => toString s
  | .hasChosenSubtype => "of the chosen type"
  | .isCommander => "commander"
  | .isColorless => "colorless"
  | .isMulticolored => "multicolored"
  | .isMonocoloredOfColor c => s!"monocolored {c.englishName}"
  | .isMonocoloredOfChosenColor => "monocolored of the chosen color"
  | .manaValueAtLeast n => s!"with mana value {n} or greater"
  | .manaValueAtMost n => s!"with mana value {n} or less"
  | .isOutlaw => "outlaw"
  | .notOwnedByCaster => "you don't own"
  | .hasXInManaCost => "with {X} in their mana costs"
  | .hasFreerunning => "with freerunning"
  | .hasDevoid => "with devoid"
  | .faceDown => "face-down"
  | .not (.hasType t) => s!"non{t.oracleWord}"
  | .not (.hasSupertype s) => s!"non{s.oracleWord}"
  | .not (.hasSubtype s) => s!"non-{s}"
  | .not p => s!"non-({p.label})"
  | .and a b => s!"{a.label} {b.label}"
  | .or a (.or b c) => s!"{a.label}, {b.label}, and {c.label}"
  | .or a b => s!"{a.label} or {b.label}"

/-- Plural English noun phrase for `pred` (used for battlefield-only ability-source restrictions, CR 109.2). -/
def pluralLabel : ManaObjectPred → String
  | .hasSubtype s =>
    let nm := toString s
    if nm == "Eldrazi" || nm == "Merfolk" || nm == "Samurai" || nm == "Ninja" then nm
    else if nm == "Elf" then "Elves"
    else s!"{nm}s"
  | .and a b => s!"{a.label} {b.pluralLabel}"
  | p => s!"{p.label}s"

end ManaObjectPred

namespace SpellRiderSpec

/-- Resolve any `.hasChosenSubtype` inside `r` against a concrete chosen subtype. -/
def resolveChosenSubtype (chosen? : Option CardSubtype) : SpellRiderSpec → SpellRiderSpec
  | .cantBeCounteredIf pred =>
    .cantBeCounteredIf (pred.resolveChosenSubtype chosen?)
  | .entersWithPlusOneCountersIf pred n =>
    .entersWithPlusOneCountersIf (pred.resolveChosenSubtype chosen?) n
  | .gainsHasteIf pred =>
    .gainsHasteIf (pred.resolveChosenSubtype chosen?)
  | .onCastMayExileLinkedToSource pred =>
    .onCastMayExileLinkedToSource (pred.resolveChosenSubtype chosen?)
  | other => other

/-- Resolve any `.isMonocoloredOfChosenColor` inside `r` against a concrete chosen color. -/
def resolveChosenColor (chosen? : Option Color) : SpellRiderSpec → SpellRiderSpec
  | .cantBeCounteredIf pred => .cantBeCounteredIf (pred.resolveChosenColor chosen?)
  | .entersWithPlusOneCountersIf pred n => .entersWithPlusOneCountersIf (pred.resolveChosenColor chosen?) n
  | .gainsHasteIf pred => .gainsHasteIf (pred.resolveChosenColor chosen?)
  | .onCastMayExileLinkedToSource pred => .onCastMayExileLinkedToSource (pred.resolveChosenColor chosen?)
  | other => other

end SpellRiderSpec

/-- What a payment is for, as far as `ManaSpendRestriction` checks care (CR 106.6).
The default is a non-spell payment (such as an activated ability or tax). -/
structure ManaSpend where
  spell : Bool := false
  fromHand : Bool := false
  /-- Zone the spell is being cast from, when known (CR 106.6). -/
  castFromZone : Option ZoneKind := none
  /-- Supertypes of the spell being cast. -/
  supertypes : Array Supertype := #[]
  /-- Card types of the spell being cast. -/
  types : Array CardType := #[]
  /-- Subtypes of the spell being cast. -/
  subtypes : Array CardSubtype := #[]
  /-- True when the spell being cast is your commander (CR 903.3). -/
  isCommander : Bool := false
  /-- Mana value of the spell being cast (CR 202.3). -/
  manaValue : Nat := 0
  /-- True when the spell being cast is colorless (CR 105.2c / 702.114a, e.g. Eldrazi Temple). -/
  spellIsColorless : Bool := false
  /-- True when the spell being cast is multicolored (two or more colors; CR 105.2b, e.g. Pillar of the Paruns). -/
  spellIsMulticolored : Bool := false
  /-- Exact colors of the spell being cast (CR 105.2; e.g. Throne of Eldraine monocolored color check). -/
  spellColors : ColorSet := ColorSet.empty
  /-- True when the spell's mana cost contains `{X}` (CR 107.3). -/
  hasXInManaCost : Bool := false
  /-- True when the spell being cast has the freerunning keyword (CR 702.173a, e.g. Brotherhood Headquarters). -/
  spellHasFreerunning : Bool := false
  /-- True when the spell being cast has the devoid keyword (CR 702.114a, e.g. Corrupted Crossroads). -/
  spellHasDevoid : Bool := false
  /-- True when the spell being cast is not owned by the player casting it (e.g. Thieving Varmint). -/
  spellNotOwnedByCaster : Bool := false
  /-- True when the spell being cast is face down (Morph / Disguise, CR 708.2; e.g. Tin Street Gossip). -/
  spellIsFaceDown : Bool := false
  /-- True when the cost being paid (spell or ability) contains `{X}` (Elementalist's Palette). -/
  costContainsX : Bool := false
  /-- Card types of the source of an activated ability being paid for. -/
  abilitySourceTypes : Array CardType := #[]
  /-- Supertypes of the source of an activated ability being paid for. -/
  abilitySourceSupertypes : Array Supertype := #[]
  /-- Subtypes of the source of an activated ability being paid for. -/
  abilitySourceSubtypes : Array CardSubtype := #[]
  /-- True when the source of the activated ability being paid for is colorless (CR 105.2c / 702.114a). -/
  abilitySourceIsColorless : Bool := false
  /-- True when the source of the activated ability being paid for is a permanent on the
  battlefield (false for hand/graveyard/exile abilities, e.g. Primal Beyond / Smokebraider). -/
  abilitySourceOnBattlefield : Bool := true
  /-- Activating an equip ability. -/
  equip : Bool := false
  /-- Activating a power-up ability (CR 702.193). -/
  powerUp : Bool := false
  /-- Unlocking a locked Room door (CR 116.2m / 709.5e). -/
  unlockDoor : Bool := false
  /-- Turning a face-down permanent face up (CR 116.2b / 702.37e / 701.40b). -/
  turnFaceUp : Bool := false
  /-- True when the face-down permanent being turned face up is currently a creature (e.g. Tin Street Gossip). -/
  turnFaceUpIsCreature : Bool := false
  /-- True while paying a generic mana cost (`{1}`, `{2}`, `{X}`, or the `{2}` half of `{2/C}`;
  CR 106.6, e.g. Jegantha, the Wellspring). -/
  forGeneric : Bool := false
  /-- Whether any mana (colored or colorless) may be spent as though it were mana of
  any color (CR 609.4b, e.g. Chromatic Orrery; `{C}` still requires `{C}`, CR 107.4c). -/
  spendAsAnyColor : Bool := false
  /-- Whether mana of any type (colored or colorless) may be spent as though it were mana of
  any type (CR 106.1b / 118.14 / 609.4b, e.g. Ian Malcolm, Chaotician; `{S}` snow and `{L}`
  legendary still require snow/legendary sources, while generic `{n}` costs stay generic so
  `.cantPayGeneric` mana can pay `{U}`/`{C}` pips without paying `{1}`). -/
  spendAsAnyType : Bool := false
  /-- Colors of mana that may be spent as though they were mana of any color
  (CR 609.4b, e.g. Quicksilver Elemental's `{U}` for its activated abilities). -/
  spendColorAsAny : ColorSet := ColorSet.empty
  /-- When `some (some c)`, only mana of color `c` may be spent to pay this cost (e.g. Throne of
  Eldraine: "Spend only mana of the chosen color to activate this ability."). When `some none`,
  no mana may be spent (e.g. no color was chosen on the source). -/
  onlyManaColor? : Option (Option Color) := none
deriving DecidableEq, Inhabited, BEq

namespace ManaSpend

/-- Whether mana of type `t` satisfies `s.onlyManaColor?` (CR 106.6). -/
def allowsManaType (s : ManaSpend) (t : ManaType) : Bool :=
  match s.onlyManaColor? with
  | none => true
  | some (some c) => t == .colored c
  | some none => false

/-- Mana payment context for casting a spell (CR 106.6). -/
def forSpell (types : Array CardType := #[]) (supertypes : Array Supertype := #[])
    (subtypes : Array CardSubtype := #[]) (fromHand : Bool := false)
    (castFromZone : Option ZoneKind := none) (isCommander : Bool := false)
    (manaValue : Nat := 0) (hasXInManaCost : Bool := false)
    (costContainsX : Bool := false) (isColorless : Bool := false)
    (hasFreerunning : Bool := false) (hasDevoid : Bool := false)
    (notOwnedByCaster : Bool := false) (isFaceDown : Bool := false)
    (isMulticolored : Bool := false) (colors : ColorSet := ColorSet.empty) : ManaSpend :=
  { spell := true
    fromHand := fromHand || castFromZone == some .hand
    castFromZone := castFromZone.orElse (fun _ => if fromHand then some .hand else none)
    supertypes, types, subtypes, isCommander, manaValue, spellIsColorless := isColorless,
    spellIsMulticolored := isMulticolored, spellColors := colors, hasXInManaCost
    spellHasFreerunning := hasFreerunning
    spellHasDevoid := hasDevoid
    spellNotOwnedByCaster := notOwnedByCaster
    spellIsFaceDown := isFaceDown
    costContainsX := costContainsX || hasXInManaCost }

/-- Mana payment context for activating an ability (CR 106.6). -/
def forAbility (sourceTypes : Array CardType := #[])
    (sourceSupertypes : Array Supertype := #[])
    (sourceSubtypes : Array CardSubtype := #[])
    (equip : Bool := false)
    (powerUp : Bool := false)
    (costContainsX : Bool := false)
    (sourceOnBattlefield : Bool := true)
    (sourceIsColorless : Bool := false)
    (onlyManaColor? : Option (Option Color) := none) : ManaSpend :=
  { abilitySourceTypes := sourceTypes
    abilitySourceSupertypes := sourceSupertypes
    abilitySourceSubtypes := sourceSubtypes
    abilitySourceIsColorless := sourceIsColorless
    abilitySourceOnBattlefield := sourceOnBattlefield
    equip
    powerUp
    costContainsX
    onlyManaColor? }

/-- Mana payment context for unlocking a locked Room door (CR 106.6 / 116.2m / 709.5e). -/
def forUnlockDoor : ManaSpend :=
  { unlockDoor := true }

/-- Mana payment context for turning a face-down permanent face up (CR 106.6 / 116.2b). -/
def forTurnFaceUp (isCreature : Bool := true) : ManaSpend :=
  { turnFaceUp := true, turnFaceUpIsCreature := isCreature }

def hasSupertype (s : ManaSpend) (sup : Supertype) : Bool :=
  s.supertypes.any (· == sup)

def legendary (s : ManaSpend) : Bool :=
  s.hasSupertype .legendary

def hasType (s : ManaSpend) (t : CardType) : Bool :=
  s.types.any (· == t)

def planeswalker (s : ManaSpend) : Bool :=
  s.hasType .planeswalker

def noncreature (s : ManaSpend) : Bool :=
  !s.hasType .creature

def artifact (s : ManaSpend) : Bool :=
  s.hasType .artifact

end ManaSpend

/-- Predicate over an activated ability or special action being paid for with restricted mana (CR 106.6). -/
inductive ManaAbilityPred where
  | equip
  | powerUp
  | unlockDoor
  | turnFaceUp (creaturesOnly : Bool := false)
  | sourceMatches (pred : ManaObjectPred) (battlefieldOnly : Bool := false)
  | or (lhs rhs : ManaAbilityPred)
deriving DecidableEq, Inhabited, BEq, HasTextChange

namespace ManaAbilityPred

def satisfies (p : ManaAbilityPred) (s : ManaSpend) : Bool :=
  match p with
  | .equip => s.equip
  | .powerUp => s.powerUp
  | .unlockDoor => s.unlockDoor
  | .turnFaceUp creaturesOnly => s.turnFaceUp && (!creaturesOnly || s.turnFaceUpIsCreature)
  | .sourceMatches pred battlefieldOnly =>
    !s.spell && !s.unlockDoor && !s.turnFaceUp &&
      (!battlefieldOnly || s.abilitySourceOnBattlefield) &&
      pred.satisfies s.abilitySourceTypes s.abilitySourceSupertypes s.abilitySourceSubtypes
        (isColorless := s.abilitySourceIsColorless)
  | .or a b => a.satisfies s || b.satisfies s

def label : ManaAbilityPred → String
  | .equip => "equip abilities"
  | .powerUp => "power-up abilities"
  | .unlockDoor => "unlock a door"
  | .turnFaceUp true => "turn creatures face up"
  | .turnFaceUp false => "turn permanents face up"
  | .sourceMatches pred true => s!"abilities of {pred.pluralLabel}"
  | .sourceMatches pred false => s!"abilities of {pred.label} sources"
  | .or a b => s!"{a.label}, or {b.label}"

/-- Resolve `.hasChosenSubtype` inside a `ManaAbilityPred` (CR 106.6). -/
def resolveChosenSubtype (chosen? : Option CardSubtype) : ManaAbilityPred → ManaAbilityPred
  | .sourceMatches pred bfOnly => .sourceMatches (pred.resolveChosenSubtype chosen?) bfOnly
  | .or a b => .or (a.resolveChosenSubtype chosen?) (b.resolveChosenSubtype chosen?)
  | other => other

/-- Resolve `.isMonocoloredOfChosenColor` inside a `ManaAbilityPred` (CR 106.6). -/
def resolveChosenColor (chosen? : Option Color) : ManaAbilityPred → ManaAbilityPred
  | .sourceMatches pred bfOnly => .sourceMatches (pred.resolveChosenColor chosen?) bfOnly
  | .or a b => .or (a.resolveChosenColor chosen?) (b.resolveChosenColor chosen?)
  | other => other

end ManaAbilityPred

/-- Compositional mana spending restriction and optional spell rider (CR 106.6).
Unrestricted mana is represented as `Option.none : Option ManaSpendRestriction`. -/
inductive ManaSpendRestriction where
  /-- Spend only to cast spells matching `pred`, optionally granting `riders` (CR 106.6). -/
  | onlyForSpells (pred : ManaObjectPred) (riders : Array SpellRiderSpec := #[])
  /-- Spend only to activate abilities matching `pred` (CR 106.6). -/
  | onlyForAbilities (pred : ManaAbilityPred)
  /-- Spend only to cast spells matching `spellPred` or activate abilities matching `abilityPred`. -/
  | onlyForSpellsOrAbilities (spellPred : ManaObjectPred) (abilityPred : ManaAbilityPred)
      (riders : Array SpellRiderSpec := #[])
  /-- Cannot be spent to cast spells matching `pred` (CR 106.6, e.g. nonartifact spells). -/
  | cantSpendOnSpells (pred : ManaObjectPred)
  /-- Cannot be spent to cast spells from `zone` (CR 106.6, e.g. from hand). -/
  | notFromZone (zone : ZoneKind)
  /-- Spend only to cast spells from `zone` matching `pred` (CR 106.6, e.g. Interdimensional Web Watch: spells from exile). -/
  | onlyForSpellsFromZone (zone : ZoneKind) (pred : ManaObjectPred := .any)
  /-- Spend only to cast spells from anywhere other than `zone` matching `pred` (CR 106.6, e.g. Mm'menon, the Right Hand). -/
  | onlyForSpellsNotFromZone (zone : ZoneKind) (pred : ManaObjectPred := .any)
  /-- Spend only on costs (spell or ability) that contain `{X}` (CR 106.6, e.g. Elementalist's Palette). -/
  | onlyForCostsWithX
  /-- Cannot be spent to pay generic mana costs (CR 106.6, e.g. Jegantha, the Wellspring). -/
  | cantPayGeneric
deriving DecidableEq, Inhabited, BEq, HasTextChange

namespace ManaSpendRestriction

/-- Spend only to cast spells of `subtype` or activate abilities of `subtype` sources (CR 106.6). -/
def subtypeSpellOrSource (subtype : CardSubtype) : ManaSpendRestriction :=
  .onlyForSpellsOrAbilities (.hasSubtype subtype) (.sourceMatches (.hasSubtype subtype))

/-- Spend only on Elf spells and abilities (CR 106.6). -/
def elf : ManaSpendRestriction := subtypeSpellOrSource .elf

/-- Spend only on Hero spells and abilities (CR 106.6). -/
def hero : ManaSpendRestriction := subtypeSpellOrSource .hero

/-- Spend only on Villain spells and abilities (CR 106.6). -/
def villain : ManaSpendRestriction := subtypeSpellOrSource .villain

/-- Spend only to cast instant or sorcery spells (CR 106.6). -/
def instantOrSorcery : ManaSpendRestriction :=
  .onlyForSpells (.or (.hasType .instant) (.hasType .sorcery))

/-- Cannot be spent to cast a nonartifact spell (CR 106.6). -/
def cantNonartifact : ManaSpendRestriction :=
  .cantSpendOnSpells (.not (.hasType .artifact))

/-- Spend only to activate abilities of creature sources (CR 106.6). -/
def creatureSource : ManaSpendRestriction :=
  .onlyForAbilities (.sourceMatches (.hasType .creature))

/-- Cannot be spent to cast spells from your hand (CR 106.6). -/
def notSpellsFromHand : ManaSpendRestriction :=
  .notFromZone .hand

/-- Resolve any `.hasChosenSubtype` inside `r` against a concrete chosen subtype
(or unmatchable `.not .any` when `chosen?` is `none`, CR 106.6). -/
def resolveChosenSubtype (chosen? : Option CardSubtype) : ManaSpendRestriction → ManaSpendRestriction
  | .onlyForSpells pred rs =>
    .onlyForSpells (pred.resolveChosenSubtype chosen?) (rs.map (·.resolveChosenSubtype chosen?))
  | .onlyForAbilities ab => .onlyForAbilities (ab.resolveChosenSubtype chosen?)
  | .onlyForSpellsOrAbilities sp ab rs =>
    .onlyForSpellsOrAbilities (sp.resolveChosenSubtype chosen?)
      (ab.resolveChosenSubtype chosen?)
      (rs.map (·.resolveChosenSubtype chosen?))
  | .cantSpendOnSpells pred => .cantSpendOnSpells (pred.resolveChosenSubtype chosen?)
  | .notFromZone z => .notFromZone z
  | .onlyForSpellsFromZone z pred => .onlyForSpellsFromZone z (pred.resolveChosenSubtype chosen?)
  | .onlyForSpellsNotFromZone z pred => .onlyForSpellsNotFromZone z (pred.resolveChosenSubtype chosen?)
  | .onlyForCostsWithX => .onlyForCostsWithX
  | .cantPayGeneric => .cantPayGeneric

/-- Resolve any `.isMonocoloredOfChosenColor` inside `r` against a concrete chosen color
(or unmatchable `.not .any` when `chosen?` is `none`, CR 106.6). -/
def resolveChosenColor (chosen? : Option Color) : ManaSpendRestriction → ManaSpendRestriction
  | .onlyForSpells pred rs =>
    .onlyForSpells (pred.resolveChosenColor chosen?) (rs.map (·.resolveChosenColor chosen?))
  | .onlyForAbilities ab => .onlyForAbilities (ab.resolveChosenColor chosen?)
  | .onlyForSpellsOrAbilities sp ab rs =>
    .onlyForSpellsOrAbilities (sp.resolveChosenColor chosen?)
      (ab.resolveChosenColor chosen?)
      (rs.map (·.resolveChosenColor chosen?))
  | .cantSpendOnSpells pred => .cantSpendOnSpells (pred.resolveChosenColor chosen?)
  | .notFromZone z => .notFromZone z
  | .onlyForSpellsFromZone z pred => .onlyForSpellsFromZone z (pred.resolveChosenColor chosen?)
  | .onlyForSpellsNotFromZone z pred => .onlyForSpellsNotFromZone z (pred.resolveChosenColor chosen?)
  | .onlyForCostsWithX => .onlyForCostsWithX
  | .cantPayGeneric => .cantPayGeneric

/-- Spell riders carried by this spending restriction (CR 106.6 / 106.12). -/
def riders : ManaSpendRestriction → Array SpellRiderSpec
  | .onlyForSpells _ rs | .onlyForSpellsOrAbilities _ _ rs => rs
  | .onlyForAbilities _ | .cantSpendOnSpells _ | .notFromZone _ | .onlyForSpellsFromZone _ _ | .onlyForSpellsNotFromZone _ _ | .onlyForCostsWithX | .cantPayGeneric => #[]

/-- Whether this restriction grants `rider` to spells cast with this mana (CR 106.6). -/
def grantsRider (r : ManaSpendRestriction) (rider : SpellRiderSpec) : Bool :=
  r.riders.contains rider

/-- Whether `r` is a narrow positive restriction (spent before broad negative
restrictions and unrestricted mana, CR 106.6). -/
def isNarrow : ManaSpendRestriction → Bool
  | .onlyForSpells _ _ | .onlyForAbilities _ | .onlyForSpellsOrAbilities _ _ _
  | .onlyForSpellsFromZone _ _ | .onlyForSpellsNotFromZone _ _ | .onlyForCostsWithX | .cantPayGeneric => true
  | .cantSpendOnSpells _ | .notFromZone _ => false

/-- Pure evaluation of whether mana restricted by `r` may pay for `s` (CR 106.6). -/
def allows (r : ManaSpendRestriction) (s : ManaSpend) : Bool :=
  match r with
  | .onlyForSpells pred _ =>
    s.spell && pred.satisfies s.types s.supertypes s.subtypes s.isCommander s.manaValue s.hasXInManaCost s.spellIsColorless s.spellHasFreerunning s.spellHasDevoid s.spellNotOwnedByCaster s.spellIsFaceDown s.spellIsMulticolored s.spellColors
  | .onlyForAbilities pred =>
    pred.satisfies s
  | .onlyForSpellsOrAbilities spellPred abPred _ =>
    (s.spell && spellPred.satisfies s.types s.supertypes s.subtypes s.isCommander s.manaValue s.hasXInManaCost s.spellIsColorless s.spellHasFreerunning s.spellHasDevoid s.spellNotOwnedByCaster s.spellIsFaceDown s.spellIsMulticolored s.spellColors) ||
      abPred.satisfies s
  | .cantSpendOnSpells pred =>
    !(s.spell && pred.satisfies s.types s.supertypes s.subtypes s.isCommander s.manaValue s.hasXInManaCost s.spellIsColorless s.spellHasFreerunning s.spellHasDevoid s.spellNotOwnedByCaster s.spellIsFaceDown s.spellIsMulticolored s.spellColors)
  | .notFromZone z =>
    if !s.spell then true
    else
      match z with
      | .hand => !(s.fromHand || s.castFromZone == some .hand)
      | other => s.castFromZone != some other
  | .onlyForSpellsFromZone z pred =>
    s.spell &&
      (match z with
       | .hand => s.fromHand || s.castFromZone == some .hand
       | other => s.castFromZone == some other) &&
      pred.satisfies s.types s.supertypes s.subtypes s.isCommander s.manaValue s.hasXInManaCost s.spellIsColorless s.spellHasFreerunning s.spellHasDevoid s.spellNotOwnedByCaster s.spellIsFaceDown s.spellIsMulticolored s.spellColors
  | .onlyForSpellsNotFromZone z pred =>
    s.spell &&
      (match z with
       | .hand => !(s.fromHand || s.castFromZone == some .hand)
       | other => s.castFromZone != some other) &&
      pred.satisfies s.types s.supertypes s.subtypes s.isCommander s.manaValue s.hasXInManaCost s.spellIsColorless s.spellHasFreerunning s.spellHasDevoid s.spellNotOwnedByCaster s.spellIsFaceDown s.spellIsMulticolored s.spellColors
  | .onlyForCostsWithX => s.costContainsX
  | .cantPayGeneric => !s.forGeneric

/-- Short human-readable label for a spending restriction (used in logs and pool notation). -/
def label : ManaSpendRestriction → String
  | .onlyForSpells .isCommander _ => "your commander"
  | .onlyForSpells .notOwnedByCaster _ => "spells you don't own"
  | .onlyForSpells pred _ => s!"{pred.label} spells"
  | .onlyForAbilities pred => pred.label
  | .onlyForSpellsOrAbilities (.hasSubtype s1) (.sourceMatches (.hasSubtype s2) _) _ =>
    if s1 == s2 then s!"{s1} spells and abilities"
    else s!"{s1} spells and abilities of {s2} sources"
  | .onlyForSpellsOrAbilities (.hasSubtype s) .equip _ =>
    if s == .equipment then "Equipment spells and equip abilities"
    else s!"{s} spells and equip abilities"
  | .onlyForSpellsOrAbilities sp ab _ => s!"{sp.label} spells and {ab.label}"
  | .cantSpendOnSpells (.not (.hasType .artifact)) => "not a nonartifact spell"
  | .cantSpendOnSpells pred => s!"not {pred.label} spells"
  | .notFromZone .hand => "not spells from hand"
  | .notFromZone z => s!"not spells from {z}"
  | .onlyForSpellsFromZone z .any => s!"spells from {z}"
  | .onlyForSpellsFromZone z pred => s!"{pred.label} spells from {z}"
  | .onlyForSpellsNotFromZone .hand .any => "spells from anywhere other than your hand"
  | .onlyForSpellsNotFromZone z .any => s!"spells from anywhere other than {z}"
  | .onlyForSpellsNotFromZone z pred => s!"{pred.label} spells from anywhere other than {z}"
  | .onlyForCostsWithX => "costs that contain {X}"
  | .cantPayGeneric => "not generic mana costs"

/-- Parenthesized log note for an optional mana spending restriction. -/
def note : Option ManaSpendRestriction → String
  | none => ""
  | some r => s!" ({r.label})"

end ManaSpendRestriction

end Mtg.Engine
