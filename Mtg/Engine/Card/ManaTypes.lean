import Mtg.Engine.Card.Primitives
import Mtg.Engine.Card.Text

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
deriving DecidableEq, Repr, Inhabited, BEq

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
deriving DecidableEq, Repr, Inhabited, BEq

namespace ManaOutput

private def filterAmong (allowed : Array ManaType) (includeColorless : Bool) : Array ManaType :=
  if includeColorless then allowed
  else allowed.filter (fun | .colored _ => true | .colorless => false)

/-- Mana types this output can include. -/
def types : ManaOutput → Array ManaType
  | .fixed m => m.foldl (fun acc t => if acc.contains t then acc else acc.push t) #[]
  | .oneOf ts n | .combination ts n => if n == 0 then #[] else ts
  | .colorAmong _ includeColorless =>
    if includeColorless then anyColorMana.push .colorless else anyColorMana

/-- Mana types this output can actually produce a positive amount of (CR 106.7).
Unlike `types`, `.colorAmong allowed` only includes types present in `allowed`. -/
def producibleTypes : ManaOutput → Array ManaType
  | .fixed m => m.foldl (fun acc t => if acc.contains t then acc else acc.push t) #[]
  | .oneOf ts n | .combination ts n => if n == 0 then #[] else ts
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

/-- Distinct multisets of `n` mana types chosen from `ts` in `ts` index order. -/
def multisetChoices (ts : Array ManaType) (n : Nat) : Array (Array ManaType) :=
  let rec go (startIdx rem : Nat) (acc : Array ManaType) : Array (Array ManaType) :=
    match rem with
    | 0 => #[acc]
    | rem' + 1 => Id.run do
      let mut out : Array (Array ManaType) := #[]
      for idx in [startIdx : ts.size] do
        out := out ++ go idx rem' (acc.push ts[idx]!)
      return out
  if n == 0 then #[#[]]
  else if ts.isEmpty then #[]
  else go 0 n #[]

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
  | .colorAmong allowed includeColorless =>
    let ok := filterAmong allowed includeColorless
    mana.isEmpty || (mana.size == 1 && mana.all ok.contains)

/-- How much mana this output adds. -/
def amount : ManaOutput → Nat
  | .fixed m => m.size
  | .oneOf ts n | .combination ts n => if ts.isEmpty then 0 else n
  | .colorAmong allowed includeColorless =>
    if (filterAmong allowed includeColorless).isEmpty then 0 else 1

end ManaOutput

/-- Mana symbols `{W}`/`{G}`/`{C}` are not color words and are unchanged by Layer 3
text-changing effects (CR 107.4 / 612.2). -/
instance : HasTextChange ManaOutput where
  applyTextChanges _ out := out

/-- Bonus effect rider granted to a spell cast using mana carrying this restriction
or rider (CR 106.6 / 106.12). -/
inductive SpellRiderSpec where
  /-- "and that spell can't be countered" (CR 106.6 / 101.2). -/
  | cantBeCountered
  /-- "if that mana is spent on a creature spell, it gains haste" (CR 106.6). -/
  | gainsHaste
  /-- "that creature enters with `n` additional +1/+1 counter(s) on it" (CR 106.6 / 614.1c). -/
  | entersWithPlusOneCounters (n : Nat := 1)
deriving DecidableEq, Repr, Inhabited, BEq

namespace SpellRiderSpec

/-- Trailing clause appended inside a `Spend this mana only to cast ...` sentence. -/
def toClause : SpellRiderSpec → String
  | .cantBeCountered => ", and that spell can't be countered"
  | .gainsHaste => ", and that creature gains haste"
  | .entersWithPlusOneCounters 1 =>
    ", and that creature enters with an additional +1/+1 counter on it"
  | .entersWithPlusOneCounters n =>
    s!", and that creature enters with {n} additional +1/+1 counters on it"

/-- Standalone sentence for an unrestricted mana rider (CR 106.6). -/
def toStandaloneSentence : SpellRiderSpec → String
  | .cantBeCountered => "If that mana is spent on a spell, that spell can't be countered."
  | .gainsHaste => "If that mana is spent on a creature spell, it gains haste."
  | .entersWithPlusOneCounters 1 =>
    "If that mana is spent to cast a creature spell, that creature enters with an additional +1/+1 counter on it."
  | .entersWithPlusOneCounters n =>
    s!"If that mana is spent to cast a creature spell, that creature enters with {n} additional +1/+1 counters on it."

end SpellRiderSpec

/-- Boolean predicate over an object's types, supertypes, and subtypes for
compositional mana spending restrictions (CR 106.6). -/
inductive ManaObjectPred where
  | any
  | hasType (cardType : CardType)
  | hasSupertype (supertype : Supertype)
  | hasSubtype (subtype : CardSubtype)
  | isCommander
  | not (pred : ManaObjectPred)
  | and (lhs rhs : ManaObjectPred)
  | or (lhs rhs : ManaObjectPred)
deriving DecidableEq, Repr, Inhabited, BEq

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

/-- Evaluate `pred` against an object's `(types, supertypes, subtypes, isCommander)`. -/
def satisfies (pred : ManaObjectPred) (types : Array CardType)
    (supertypes : Array Supertype) (subtypes : Array CardSubtype)
    (isCommander : Bool := false) : Bool :=
  match pred with
  | .any => true
  | .hasType t => types.contains t
  | .hasSupertype s => supertypes.contains s
  | .hasSubtype s => subtypes.contains s
  | .isCommander => isCommander
  | .not p => !p.satisfies types supertypes subtypes isCommander
  | .and a b => a.satisfies types supertypes subtypes isCommander && b.satisfies types supertypes subtypes isCommander
  | .or a b => a.satisfies types supertypes subtypes isCommander || b.satisfies types supertypes subtypes isCommander

/-- Short English modifier phrase for `pred` (used in `ManaSpendRestriction.label`). -/
def label : ManaObjectPred → String
  | .any => "any"
  | .hasType t => t.oracleWord
  | .hasSupertype s => s.oracleWord
  | .hasSubtype s => toString s
  | .isCommander => "commander"
  | .not (.hasType t) => s!"non{t.oracleWord}"
  | .not (.hasSupertype s) => s!"non{s.oracleWord}"
  | .not (.hasSubtype s) => s!"non-{s}"
  | .not p => s!"non-({p.label})"
  | .and a b => s!"{a.label} {b.label}"
  | .or a (.or b c) => s!"{a.label}, {b.label}, and {c.label}"
  | .or a b => s!"{a.label} or {b.label}"

end ManaObjectPred

instance : HasTextChange ManaObjectPred where
  applyTextChanges tcs p :=
    if tcs.isEmpty then p
    else
      let rec go : ManaObjectPred → ManaObjectPred
        | .hasSubtype s => .hasSubtype (HasTextChange.applyTextChanges tcs s)
        | .not inner => .not (go inner)
        | .and a b => .and (go a) (go b)
        | .or a b => .or (go a) (go b)
        | other => other
      go p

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
  /-- Card types of the source of an activated ability being paid for. -/
  abilitySourceTypes : Array CardType := #[]
  /-- Supertypes of the source of an activated ability being paid for. -/
  abilitySourceSupertypes : Array Supertype := #[]
  /-- Subtypes of the source of an activated ability being paid for. -/
  abilitySourceSubtypes : Array CardSubtype := #[]
  /-- Activating an equip ability. -/
  equip : Bool := false
deriving DecidableEq, Repr, Inhabited, BEq

namespace ManaSpend

/-- Mana payment context for casting a spell (CR 106.6). -/
def forSpell (types : Array CardType := #[]) (supertypes : Array Supertype := #[])
    (subtypes : Array CardSubtype := #[]) (fromHand : Bool := false)
    (castFromZone : Option ZoneKind := none) (isCommander : Bool := false) : ManaSpend :=
  { spell := true
    fromHand := fromHand || castFromZone == some .hand
    castFromZone := castFromZone.orElse (fun _ => if fromHand then some .hand else none)
    supertypes, types, subtypes, isCommander }

/-- Mana payment context for activating an ability (CR 106.6). -/
def forAbility (sourceTypes : Array CardType := #[])
    (sourceSupertypes : Array Supertype := #[])
    (sourceSubtypes : Array CardSubtype := #[])
    (equip : Bool := false) : ManaSpend :=
  { abilitySourceTypes := sourceTypes
    abilitySourceSupertypes := sourceSupertypes
    abilitySourceSubtypes := sourceSubtypes
    equip }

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

/-- Predicate over an activated ability being paid for with restricted mana (CR 106.6). -/
inductive ManaAbilityPred where
  | equip
  | sourceMatches (pred : ManaObjectPred)
deriving DecidableEq, Repr, Inhabited, BEq

namespace ManaAbilityPred

def satisfies (p : ManaAbilityPred) (s : ManaSpend) : Bool :=
  match p with
  | .equip => s.equip
  | .sourceMatches pred =>
    !s.spell && pred.satisfies s.abilitySourceTypes s.abilitySourceSupertypes s.abilitySourceSubtypes

def label : ManaAbilityPred → String
  | .equip => "equip abilities"
  | .sourceMatches pred => s!"abilities of {pred.label} sources"

end ManaAbilityPred

instance : HasTextChange ManaAbilityPred where
  applyTextChanges tcs p :=
    if tcs.isEmpty then p
    else
      match p with
      | .equip => .equip
      | .sourceMatches pred => .sourceMatches (HasTextChange.applyTextChanges tcs pred)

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
deriving DecidableEq, Repr, Inhabited, BEq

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

/-- Spell riders carried by this spending restriction (CR 106.6 / 106.12). -/
def riders : ManaSpendRestriction → Array SpellRiderSpec
  | .onlyForSpells _ rs | .onlyForSpellsOrAbilities _ _ rs => rs
  | .onlyForAbilities _ | .cantSpendOnSpells _ | .notFromZone _ => #[]

/-- Whether this restriction grants `rider` to spells cast with this mana (CR 106.6). -/
def grantsRider (r : ManaSpendRestriction) (rider : SpellRiderSpec) : Bool :=
  r.riders.contains rider

/-- Whether `r` is a narrow positive restriction (spent before broad negative
restrictions and unrestricted mana, CR 106.6). -/
def isNarrow : ManaSpendRestriction → Bool
  | .onlyForSpells _ _ | .onlyForAbilities _ | .onlyForSpellsOrAbilities _ _ _ => true
  | .cantSpendOnSpells _ | .notFromZone _ => false

/-- Pure evaluation of whether mana restricted by `r` may pay for `s` (CR 106.6). -/
def allows (r : ManaSpendRestriction) (s : ManaSpend) : Bool :=
  match r with
  | .onlyForSpells pred _ =>
    s.spell && pred.satisfies s.types s.supertypes s.subtypes s.isCommander
  | .onlyForAbilities pred =>
    pred.satisfies s
  | .onlyForSpellsOrAbilities spellPred abPred _ =>
    (s.spell && spellPred.satisfies s.types s.supertypes s.subtypes s.isCommander) || abPred.satisfies s
  | .cantSpendOnSpells pred =>
    !(s.spell && pred.satisfies s.types s.supertypes s.subtypes s.isCommander)
  | .notFromZone z =>
    if !s.spell then true
    else
      match z with
      | .hand => !(s.fromHand || s.castFromZone == some .hand)
      | other => s.castFromZone != some other

/-- Short human-readable label for a spending restriction (used in logs and pool notation). -/
def label : ManaSpendRestriction → String
  | .onlyForSpells .isCommander _ => "your commander"
  | .onlyForSpells pred _ => s!"{pred.label} spells"
  | .onlyForAbilities pred => pred.label
  | .onlyForSpellsOrAbilities (.hasSubtype s1) (.sourceMatches (.hasSubtype s2)) _ =>
    if s1 == s2 then s!"{s1} spells and abilities"
    else s!"{s1} spells and abilities of {s2} sources"
  | .onlyForSpellsOrAbilities (.hasSubtype .equipment) .equip _ =>
    "Equipment spells and equip abilities"
  | .onlyForSpellsOrAbilities sp ab _ => s!"{sp.label} spells and {ab.label}"
  | .cantSpendOnSpells (.not (.hasType .artifact)) => "not a nonartifact spell"
  | .cantSpendOnSpells pred => s!"not {pred.label} spells"
  | .notFromZone .hand => "not spells from hand"
  | .notFromZone z => s!"not spells from {z}"

/-- Parenthesized log note for an optional mana spending restriction. -/
def note : Option ManaSpendRestriction → String
  | none => ""
  | some r => s!" ({r.label})"

/-- Canonical Oracle sentence for `r` (round-trips with `parseOracle?`, CR 106.6). -/
def toOracleSentence (r : ManaSpendRestriction) : String :=
  let riderText (rs : Array SpellRiderSpec) : String :=
    String.join (rs.toList.map SpellRiderSpec.toClause)
  match r with
  | .onlyForSpells .isCommander rs =>
    s!"Spend this mana only to cast your commander{riderText rs}."
  | .onlyForSpells pred rs =>
    let objPhrase :=
      match pred with
      | .or _ (.or _ _) => s!"{pred.label} spells"
      | .hasSubtype _ =>
        if rs.isEmpty then s!"{pred.label} spells"
        else s!"{indefinite pred.label} {pred.label} spell"
      | _ =>
        s!"{indefinite pred.label} {pred.label} spell"
    s!"Spend this mana only to cast {objPhrase}{riderText rs}."
  | .onlyForAbilities pred =>
    s!"Spend this mana only to activate {pred.label}."
  | .onlyForSpellsOrAbilities sp ab rs =>
    let abClause :=
      match ab with
      | .equip => "or activate equip abilities"
      | .sourceMatches ap => s!"and activate abilities of {ap.label} sources"
    s!"Spend this mana only to cast {sp.label} spells {abClause}{riderText rs}."
  | .cantSpendOnSpells (.not (.hasType .artifact)) =>
    "This mana can't be spent to cast a nonartifact spell."
  | .cantSpendOnSpells pred =>
    s!"This mana can't be spent to cast {indefinite pred.label} {pred.label} spell."
  | .notFromZone .hand =>
    "This mana can't be spent to cast spells from your hand."
  | .notFromZone z =>
    s!"This mana can't be spent to cast spells from your {z}."
end ManaSpendRestriction

instance : HasTextChange ManaSpendRestriction where
  applyTextChanges tcs r :=
    if tcs.isEmpty then r
    else
      match r with
      | .onlyForSpells pred riders =>
        .onlyForSpells (HasTextChange.applyTextChanges tcs pred) riders
      | .onlyForAbilities pred =>
        .onlyForAbilities (HasTextChange.applyTextChanges tcs pred)
      | .onlyForSpellsOrAbilities sp ab riders =>
        .onlyForSpellsOrAbilities (HasTextChange.applyTextChanges tcs sp)
          (HasTextChange.applyTextChanges tcs ab) riders
      | .cantSpendOnSpells pred =>
        .cantSpendOnSpells (HasTextChange.applyTextChanges tcs pred)
      | .notFromZone z => .notFromZone z

end Mtg.Engine
