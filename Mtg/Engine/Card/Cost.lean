import Mtg.Engine.Card.Expr

/-!
# Compositional Cost Specifications (Layer 2 — CR 118, 601.2b/f/h, 602.2b, 606.2–6)

Unified, compositional `CostSpec` / `CostItem` AST for activation, additional,
alternative, trigger-payment, and ward costs, anchored to the 6 November 2026
Comprehensive Rules:

- `LoyaltySymbol` (CR 107.7 / 606.2 / 606.4–6)
- `CostCountSpec`, `SelfOrFilter`, `DiscardCostTarget`, `CounterCostTarget`
- `CostItem` (lowering to `EventCause.costPayment` + `CostKind`)
- `CostSpec` (items + optional `bindVar? : Option VarId` for step outcomes)
- `AdditionalCostSpec` and `AlternativeCostSpec` (CR 118.8 / 118.9)
- Functorial Layer 3 `HasTextChange` (canonical `ToOracle` / `ToString` live in `Mtg.Engine.Card.CostManaPrint`)

Every `inductive` in this module stays under `< 100` constructors (`< 42%` of the
Lean 4 C runtime `LeanMaxCtorTag = 243` ceiling).
-/

namespace Mtg.Engine

/-- A loyalty symbol in an activation cost (CR 107.7 / 606.2 / 606.4–6).

`[+N]` puts N loyalty counters on the source, `[-N]` removes N, and `[0]`
puts zero. `[+X]` and `[-X]` use X in place of a fixed number (CR 107.3a). -/
inductive LoyaltySymbol where
  | plus (n : Nat)
  | minus (n : Nat)
  | zero
  | plusX
  | minusX
deriving DecidableEq, Inhabited, BEq

namespace LoyaltySymbol

/-- Counters this symbol adds, or removes when negative.
`[+X]` and `[-X]` are not a fixed number. -/
def counters : LoyaltySymbol → Option Int
  | .plus n => some (Int.ofNat n)
  | .minus n => some (-Int.ofNat n)
  | .zero => some 0
  | .plusX | .minusX => none

/-- Net loyalty counter delta for `chosenX` (CR 606.4–5). -/
def netDelta (sym : LoyaltySymbol) (chosenX : Nat) : Int :=
  match sym with
  | .plus n => Int.ofNat n
  | .minus n => -Int.ofNat n
  | .zero => 0
  | .plusX => Int.ofNat chosenX
  | .minusX => -Int.ofNat chosenX


end LoyaltySymbol

/-- Quantity or aggregate threshold required by an object-based cost item
(CR 118.3 / 701.59 / 702.122 / 702.194). -/
inductive CostCountSpec where
  /-- Exactly `n` objects (evaluated via `ValueExpr`). -/
  | count (n : ValueExpr)
  /-- Any number (`0` or more; `X` when bound) of matching objects. -/
  | anyNumber
  /-- One or more matching objects (e.g. Plumb the Forbidden). -/
  | oneOrMore
  /-- Any number of matching objects with total power at least `n`
  (Crew CR 702.122a / Teamwork CR 702.194a). -/
  | totalPowerAtLeast (n : ValueExpr)
  /-- Any number of matching objects with total mana value at least `n`
  (Collect Evidence CR 701.59). -/
  | totalManaValueAtLeast (n : ValueExpr)
  /-- Any number of matching objects with at least `n` mana symbols of `color?`
  among their mana costs. -/
  | totalManaSymbolsAtLeast (color? : Option Color) (n : ValueExpr)
  /-- Any number of matching objects with at least `n` distinct card types among them (e.g. Nethergoyf). -/
  | distinctCardTypesAtLeast (n : Nat)
  /-- Exactly `n` matching objects with pairwise different names (e.g. Transmutation Font). -/
  | countDistinctNames (n : ValueExpr)
  /-- At least `n` matching objects (e.g. Craft with two or more Dinosaurs, CR 702.167). -/
  | atLeast (n : Nat)
  /-- Exactly `n` matching objects that share a card type among them (e.g. Eye of Ojer Taq, CR 702.167). -/
  | countSharingCardType (n : Nat)
  /-- Exactly `n` matching objects that share a creature type among them (e.g. Weight of Conscience). -/
  | countSharingCreatureType (n : Nat)
  /-- One or more (when `nonEmpty := true`) matching objects whose total mana value equals `n`
  (Fabrication Foundry). -/
  | totalManaValueExact (n : ValueExpr) (nonEmpty : Bool := true)
  /-- One distinct matching object for each predicate in `preds` (CR 702.167, e.g. Throne of the
  Grim Captain: a Dinosaur, a Merfolk, a Pirate, and a Vampire — one changeling cannot fill two slots). -/
  | oneOfEach (preds : Array ObjectPred)
deriving Inhabited, BEq, HasTextChange

namespace CostCountSpec

/-- Fixed natural count `n`. -/
def exact (n : Nat) : CostCountSpec := .count (.const n)

/-- True when `c` references `{X}` (`ValueExpr.chosenX`, CR 107.3a). -/
def containsX : CostCountSpec → Bool
  | .count v | .countDistinctNames v | .totalPowerAtLeast v | .totalManaValueAtLeast v
  | .totalManaValueExact v _ | .totalManaSymbolsAtLeast _ v =>
    v.usesChosenX
  | .anyNumber | .oneOrMore | .distinctCardTypesAtLeast _ | .atLeast _
  | .countSharingCardType _ | .countSharingCreatureType _ | .oneOfEach _ => false

end CostCountSpec

/-- Whether a cost acts on the source object itself or on chosen object(s)
matching an `ObjectPred` (CR 118.3). -/
inductive SelfOrFilter where
  | self
  | grantor
  | filter (pred : ObjectPred)
deriving Inhabited, BEq, HasTextChange

/-- Which card(s) a discard cost discards (CR 701.9 / 702.29). -/
inductive DiscardCostTarget where
  | self
  | hand
  /-- Discard your entire hand (0 or more cards; CR 701.9 / 118.3, e.g. Reverberating Summons). -/
  | entireHand
  | random
  | matching (pred : ObjectPred)
deriving Inhabited, BEq, HasTextChange

/-- Recipient of counters placed as a cost (CR 118.3 / 122.1 / 702.21). -/
inductive CounterCostTarget where
  | self
  | filter (pred : ObjectPred)
  | payer
deriving Inhabited, BEq, HasTextChange

mutual

/-- One atomic or choice-combinator item inside a `CostSpec` (CR 118, 17 constructors).
Lowers during payment to `EventCause.costPayment` + `RulesEvent`. -/
inductive CostItem where
  /-- Mana cost (CR 118.3 / 202.1). -/
  | mana (cost : ManaCost)
  /-- Dynamic generic mana payment (`{amount}`, e.g. Swallowed by Leviathan). -/
  | payGenericValue (amount : ValueExpr)
  /-- Mana payment containing `{X}` bounded above by `maxX` (e.g. Well of Lost Dreams:
  `"pay {X}, where X is less than or equal to the amount of life you gained"`). -/
  | manaBoundedX (cost : ManaCost) (maxX : ValueExpr)
  /-- Loyalty symbol `[+N]`, `[-N]`, `[0]`, `[+X]`, `[-X]` (CR 606.2 / 606.4–6). -/
  | loyalty (sym : LoyaltySymbol)
  /-- `{T}` tap this permanent (CR 118.3 / 701.26). -/
  | tapSelf
  /-- Tap the permanent that granted this ability (CR 118.3 / 701.26, e.g. Fishing Pole). -/
  | tapGrantor
  /-- `{Q}` untap this permanent (CR 118.3 / 701.26). -/
  | untapSelf
  /-- Exert this permanent as a cost (CR 701.43a–b, e.g. Basri, Tomorrow's Champion). -/
  | exertSelf
  /-- Tap chosen untapped permanent(s) matching `filter` (incl. Crew CR 702.122 / Teamwork CR 702.194). -/
  | tapObjects (count : CostCountSpec) (filter : ObjectPred)
  /-- Untap chosen tapped permanent(s) matching `filter` (CR 701.26b / 118.3, e.g. Crackleburr). -/
  | untapObjects (count : CostCountSpec) (filter : ObjectPred)
  /-- Pay `amount` life (CR 118.3b / 119.4). -/
  | payLife (amount : ValueExpr)
  /-- Pay any amount of life (0 or more; CR 118.3b / 119.4, e.g. Necrodominance). -/
  | payAnyLife
  /-- Pay any amount of colored mana of `color` (0 or more; e.g. Leyline Tyrant `{R}`). -/
  | payAnyMana (color : Color)
  /-- Sacrifice this permanent or matching permanent(s) (CR 701.21). -/
  | sacrifice (count : CostCountSpec) (what : SelfOrFilter)
  /-- Discard this card or card(s) from hand (CR 701.9 / 702.29). -/
  | discard (count : CostCountSpec) (what : DiscardCostTarget)
  /-- Exile this object or card(s)/permanent(s) from `zones` (incl. Collect Evidence CR 701.59). -/
  | exile (count : CostCountSpec) (zones : ZoneSetSpec) (what : SelfOrFilter)
      (isCollectEvidence : Bool := false)
  /-- Remove counters from this permanent or matching permanent(s)/card(s) in `zones` (CR 122.1).
  When `kind? := none` and `allowedKinds` is non-empty, only counters of a kind in `allowedKinds`
  may be removed (e.g. Ion Storm: `+1/+1` or `charge`). -/
  | removeCounters (count : CostCountSpec) (kind? : Option CounterKind) (fromObj : SelfOrFilter)
      (zones : ZoneSetSpec := .battlefield) (allowedKinds : Array CounterKind := #[])
  /-- Pay counters from the paying player (e.g. `Pay {E}{E}`, `Pay six {E}`, `pay one or more {E}`; CR 107.14 / 118.3 / 122.1). -/
  | payPlayerCounters (count : CostCountSpec) (kind : CounterKind)
  /-- Put counters on this permanent, matching permanent(s), or the paying player (e.g. stun / poison; CR 122.1). -/
  | putCounters (count : ValueExpr) (kind : CounterKind) (target : CounterCostTarget := .self)
  /-- Return permanent(s) to their owners' hands (e.g. Sneak CR 702.190a / Beam me up CR 702.196a). -/
  | returnToHand (count : CostCountSpec) (what : SelfOrFilter)
  /-- Put this card or card(s) from `zones` on the top or bottom of a library (CR 401). -/
  | putOnLibrary (count : CostCountSpec) (zones : ZoneSetSpec) (what : SelfOrFilter)
      (pos : LibraryPosition := .bottom)
  /-- Put card(s) from `zones` (e.g. opponent's card in exile) into their owner's graveyard (CR 118.3, e.g. Void Attendant). -/
  | putIntoGraveyard (count : CostCountSpec) (zones : ZoneSetSpec) (what : SelfOrFilter)
  /-- Behold permanent(s)/card(s) of `subtype` (CR 701.4). When `exileBeheld := true`,
  exile the beheld object(s) and link them to this spell/permanent. -/
  | behold (subtype : CardSubtype) (count : Nat := 1) (exileBeheld : Bool := false)
  /-- Choose a creature type and behold `count` permanent(s)/card(s) of that type (CR 701.4, e.g. Celestial Reunion). -/
  | chooseTypeAndBehold (count : Nat := 2) (creaturesOnly : Bool := true)
  /-- Blight `count`: put `count` `-1 / -1` counters on a creature you control (CR 701.68). -/
  | blight (count : ValueExpr)
  /-- Reveal card(s) matching `filter` from your hand (CR 701.20, e.g. Snarl reveal lands). -/
  | reveal (count : CostCountSpec) (filter : ObjectPred)
  /-- Reveal this card from your hand (CR 702.57a Forecast, e.g. Sky Hussar). -/
  | revealSelf
  /-- Waterbend `{amount}` (CR 701.67). -/
  | waterbend (amount : ValueExpr)
  /-- Resolution-time action inside an `unless` clause: have `who` draw `count` cards
  (e.g. Tresserhorn's Lord, Returned). -/
  | havePlayerDraw (who : PlayerExpr) (count : ValueExpr)
  /-- Resolution-time action inside an `unless` clause: have this source deal `amount` damage
  to the paying player (e.g. Combustion Man). -/
  | haveSourceDealDamage (amount : ValueExpr)
  /-- Alternative/additional cost: have `who` gain `amount` life (CR 118.9 / 119.7, e.g. Invigorate). -/
  | havePlayerGainLife (who : PlayerExpr) (amount : ValueExpr)
  /-- Forage (CR 701.61): exile three cards from your graveyard or sacrifice a Food. -/
  | forage
  /-- Unattach matching attachment(s) from `fromObj` as a cost (CR 701.3, e.g. Captain America). -/
  | unattach (count : CostCountSpec) (filter : ObjectPred) (fromObj : SelfOrFilter := .self)
  /-- Mill `count` card(s) from your library (CR 701.17 / 118.3, e.g. Millikin). -/
  | mill (count : ValueExpr)
  /-- Choose object(s) matching any of `options` as an additional cost (CR 118.8 / 601.2b,
  e.g. Close Encounter: choose a creature you control or a warped creature card you own in exile). -/
  | chooseObject (count : CostCountSpec) (options : Array ObjectFilter)
  /-- Reveal the secret creature type chosen on this permanent (A Killer Among Us; payable only
  by the player who secretly chose the creature type per Gatherer ruling 11586). -/
  | revealSecretChoice
  /-- Reveal the secret opponent chosen on this permanent (Stalking Leonin; payable only by the
  player who secretly chose that opponent). -/
  | revealSecretPlayer
  /-- Choice combinator: pay any one of `choices` (CR 118.8 / 601.2b). -/
  | or (choices : Array CostSpec)

/-- Compositional cost specification (CR 118 / 601.2b,f,h / 602.2b).
Optionally binds paid objects/amounts to `bindVar?` so resolving effects can
query them via `ValueExpr.stepMetric` / `ObjectExpr.stepObjects`. -/
structure CostSpec where
  items : Array CostItem := #[]
  bindVar? : Option VarId := none

end

instance : Inhabited CostItem := ⟨.tapSelf⟩
instance : Inhabited CostSpec := ⟨{}⟩

-- Derive the 2-way mutual `BEq` and `HasTextChange` instances once
-- (`Repr` lives off `-O1` `CardModel` in `-O0` `Mtg.Engine.Card.CardRepr`).
deriving instance BEq, HasTextChange for CostItem

instance : BEq CostSpec := ⟨instBEqCostItem.beq_2⟩

namespace CostItem

/-- Primary `CostKind` lowered into `EventCause.costPayment` for this item
(CR 118.3 / 601.2h / 602.2b / 606.4). `.or` and `.forage` have no single
`CostKind` of their own: the chosen branch emits its own `CostKind`(s). -/
def costKind? : CostItem → Option CostKind
  | .mana _ | .payGenericValue _ | .manaBoundedX _ _ | .payAnyMana _ => some .mana
  | .loyalty _ => some .loyalty
  | .tapSelf | .tapGrantor => some .tap
  | .untapSelf => some .untap
  | .exertSelf => some .exert
  | .tapObjects _ _ => some .tap
  | .untapObjects _ _ => some .untap
  | .payLife _ | .payAnyLife => some .life
  | .sacrifice _ _ => some .sacrifice
  | .discard _ _ => some .discard
  | .exile _ _ _ isCollectEvidence =>
    some (if isCollectEvidence then .collectEvidence else .exile)
  | .removeCounters _ _ _ _ _ | .payPlayerCounters _ _ => some .removeCounters
  | .putCounters _ _ _ => some .putCounters
  | .returnToHand _ _ => some .returnToHand
  | .putOnLibrary _ _ _ _ => some .putOnLibrary
  | .putIntoGraveyard _ _ _ => some .putIntoGraveyard
  | .behold _ _ _ | .chooseTypeAndBehold _ _ => some .behold
  | .blight _ => some .blight
  | .reveal _ _ | .revealSelf => some .reveal
  | .waterbend _ => some .waterbend
  | .havePlayerDraw _ _ | .haveSourceDealDamage _ => none
  | .havePlayerGainLife _ _ => some .life
  | .forage => none
  | .unattach _ _ _ => some .unattach
  | .mill _ => some .mill
  | .chooseObject _ _ => none
  | .revealSecretChoice | .revealSecretPlayer => some .reveal
  | .or _ => none

/-- True when paying this item moves an object to or from a library (CR 605.1a). -/
def movesToOrFromLibrary : CostItem → Bool
  | .exile _ zones _ _ => zones.zones.contains .library
  | .putOnLibrary _ _ _ _ => true
  | .putIntoGraveyard _ zones _ => zones.zones.contains .library
  | .havePlayerDraw _ _ => true
  | .mill _ => true
  | .or cs =>
    cs.attach.any fun ⟨c, hc⟩ =>
      c.items.attach.any fun ⟨item, hitem⟩ =>
        have h1 : sizeOf item < sizeOf c.items := Array.sizeOf_lt_of_mem hitem
        have h2 : sizeOf c.items < sizeOf c := by cases c; simp; omega
        have h3 : sizeOf c < sizeOf cs := Array.sizeOf_lt_of_mem hc
        movesToOrFromLibrary item
  | _ => false
termination_by ci => sizeOf ci
decreasing_by
  simp only [CostItem.or.sizeOf_spec]
  omega

/-- True when paying this item requires a chosen value for `{X}` (CR 107.3a / 601.2b). -/
def containsX : CostItem → Bool
  | .mana m => m.containsX
  | .manaBoundedX _ _ => true
  | .loyalty .plusX | .loyalty .minusX => true
  | .payGenericValue v | .payLife v | .waterbend v | .blight v | .mill v
  | .putCounters v _ _ | .havePlayerGainLife _ v | .havePlayerDraw _ v
  | .haveSourceDealDamage v => v.usesChosenX
  | .tapObjects c _ | .untapObjects c _ | .sacrifice c _ | .discard c _ | .exile c _ _ _
  | .removeCounters c _ _ _ _ | .payPlayerCounters c _ | .returnToHand c _ | .putOnLibrary c _ _ _
  | .putIntoGraveyard c _ _
  | .reveal c _ | .unattach c _ _ | .chooseObject c _ => c.containsX
  | .or cs =>
    cs.attach.any fun ⟨c, hc⟩ =>
      c.items.attach.any fun ⟨item, hitem⟩ =>
        have h1 : sizeOf item < sizeOf c.items := Array.sizeOf_lt_of_mem hitem
        have h2 : sizeOf c.items < sizeOf c := by cases c; simp; omega
        have h3 : sizeOf c < sizeOf cs := Array.sizeOf_lt_of_mem hc
        containsX item
  | _ => false
termination_by ci => sizeOf ci
decreasing_by
  simp only [CostItem.or.sizeOf_spec]
  omega

end CostItem

namespace CostSpec

def empty : CostSpec := {}

def isEmpty (c : CostSpec) : Bool := c.items.isEmpty

def ofItem (item : CostItem) : CostSpec := { items := #[item] }

def forage : CostSpec := ofItem .forage

def ofItems (items : Array CostItem) : CostSpec := { items := items }

def ofMana (m : ManaCost) : CostSpec :=
  if m.symbols.isEmpty then {} else { items := #[.mana m] }

def ofGeneric (n : Nat) : CostSpec :=
  ofMana (ManaCost.ofGeneric n)

def ofLoyalty (sym : LoyaltySymbol) : CostSpec :=
  { items := #[.loyalty sym] }

def append (a b : CostSpec) : CostSpec :=
  { items := a.items ++ b.items, bindVar? := a.bindVar?.orElse fun _ => b.bindVar? }

/-- Combined `ManaCost` across all `.mana` and `.waterbend` items in `c`. -/
def manaCost (c : CostSpec) : ManaCost :=
  let syms := c.items.foldl (fun acc item =>
    match item with
    | .mana m => acc ++ m.symbols
    | .waterbend (.const n) =>
      if n > 0 then acc.push (.generic n.toNat) else acc.push (.generic 0)
    | .waterbend .chosenX => acc.push .x
    | _ => acc) #[]
  { symbols := syms }

/-- First waterbend amount expression in `c`, if any (CR 701.67a). -/
def waterbendExpr? (c : CostSpec) : Option ValueExpr :=
  c.items.findSome? fun
    | .waterbend amt => some amt
    | _ => none

/-- First collect-evidence minimum mana value expression in `c`, if any (CR 701.59a). -/
def collectEvidenceExpr? (c : CostSpec) : Option ValueExpr :=
  c.items.findSome? fun
    | .exile (.totalManaValueAtLeast ve) _ _ true => some ve
    | _ => none

/-- Mana portion of this cost specification. -/
@[inline] def mana (c : CostSpec) : ManaCost := c.manaCost

/-- All loyalty symbols in `c` (CR 606.2 / 606.5). -/
def loyaltySymbols (c : CostSpec) : Array LoyaltySymbol :=
  c.items.filterMap fun
    | .loyalty sym => some sym
    | _ => none

/-- First loyalty symbol in `c`, if any (CR 606.2). -/
def loyalty (c : CostSpec) : Option LoyaltySymbol :=
  c.items.findSome? fun
    | .loyalty sym => some sym
    | _ => none

/-- True when `c` contains a loyalty symbol (CR 606.2). -/
def isLoyalty (c : CostSpec) : Bool :=
  c.items.any fun | .loyalty _ => true | _ => false

/-- CR 606.5: combine every add/remove loyalty cost in `c` into one net delta
(`none` when `c` contains no loyalty symbols). -/
def netLoyaltyDelta (c : CostSpec) (chosenX : Nat := 0) : Option Int :=
  let syms := c.loyaltySymbols
  if syms.isEmpty then none
  else some (syms.foldl (fun acc sym => acc + sym.netDelta chosenX) 0)

/-- True when `c` includes `{T}`. -/
def tap (c : CostSpec) : Bool :=
  c.items.any fun | .tapSelf => true | _ => false

/-- True when `c` includes `{Q}`. -/
def untap (c : CostSpec) : Bool :=
  c.items.any fun | .untapSelf => true | _ => false

/-- True when `c` exerts the source permanent as a cost (CR 701.43a–b). -/
def exertsSelf (c : CostSpec) : Bool :=
  c.items.any fun | .exertSelf => true | _ => false

/-- Fixed life payment in `c`, summed across constant `.payLife` items (CR 119.4). -/
def payLife (c : CostSpec) : Nat :=
  c.items.foldl (fun acc item =>
    match item with
    | .payLife (.const n) => if n > 0 then acc + n.toNat else acc
    | _ => acc) 0

/-- True when `c` sacrifices the source itself. -/
def sacrificeSource (c : CostSpec) : Bool :=
  c.items.any fun | .sacrifice _ .self => true | _ => false

/-- True when `c` discards the source card itself (CR 702.29). -/
def discardSource (c : CostSpec) : Bool :=
  c.items.any fun | .discard _ .self => true | _ => false

def exileSourceFromGraveyard (c : CostSpec) : Bool :=
  c.items.any fun | .exile _ zones .self _ => zones.zones.contains .graveyard | _ => false

def exileSourceFromHand (c : CostSpec) : Bool :=
  c.items.any fun | .exile _ zones .self _ => zones.zones.contains .hand | _ => false

def exileSourceFromBattlefield (c : CostSpec) : Bool :=
  c.items.any fun | .exile _ zones .self _ => zones.zones.contains .battlefield | _ => false

/-- True when `c` taps the permanent that granted this ability (e.g. Fishing Pole). -/
def tapGrantor (c : CostSpec) : Bool :=
  c.items.any fun | .tapGrantor => true | _ => false

/-- True when `c` exiles the permanent that granted this ability (e.g. The Dominion Bracelet). -/
def exileGrantor (c : CostSpec) : Bool :=
  c.items.any fun | .exile _ _ .grantor _ => true | _ => false

/-- True when `c` removes a counter of `kind` from the source itself (fixed count 1). -/
def removesCounterFromSelf (c : CostSpec) (kind : CounterKind) : Bool :=
  c.items.any fun
    | .removeCounters (.count (.const 1)) (some k) .self _ _ => k == kind
    | _ => false

/-- True when `c` removes any number of `+1/+1` counters from the source itself. -/
def removeAnyNumberPlusOne (c : CostSpec) : Bool :=
  c.items.any fun
    | .removeCounters .anyNumber (some .plusOnePlusOne) .self _ _ => true
    | _ => false

/-- True when `c` removes one or more `+1/+1` counters from the source itself (e.g. Arcee, Sharpshooter). -/
def removeOneOrMorePlusOne (c : CostSpec) : Bool :=
  c.items.any fun
    | .removeCounters .oneOrMore (some .plusOnePlusOne) .self _ _ => true
    | _ => false

/-- Filter predicate when `c` removes one or more `+1/+1` counters from among matching permanents
(e.g. Jetfire, Ingenious Scientist: `"Remove one or more +1/+1 counters from among artifacts you control"`). -/
def removeOneOrMoreFilterPlusOne? (c : CostSpec) : Option ObjectPred :=
  c.items.findSome? fun
    | .removeCounters .oneOrMore (some .plusOnePlusOne) (.filter pred) _ _ => some pred
    | _ => none

def removeIndestructibleCounter (c : CostSpec) : Bool :=
  c.removesCounterFromSelf .indestructible

def removeStoryCounter (c : CostSpec) : Bool :=
  c.removesCounterFromSelf .story

/-- Counter kind when `c` puts a single counter on the source itself. -/
def putSelfCounterOnSource? (c : CostSpec) : Option CounterKind :=
  c.items.findSome? fun
    | .putCounters (.const 1) k .self => some k
    | _ => none

/-- True when `c` puts a stun counter on the source itself. -/
def putStunCounterOnSource (c : CostSpec) : Bool :=
  c.items.any fun
    | .putCounters (.const 1) .stun .self => true
    | _ => false

/-- Crew power requirement if `c` has a Crew tap-total-power item (CR 702.122a). -/
def crewPower? (c : CostSpec) : Option Nat :=
  c.items.findSome? fun
    | .tapObjects (.totalPowerAtLeast (.const n)) _ => if n ≥ 0 then some n.toNat else none
    | _ => none

/-- True when `c` has an exile-mana-symbols cost item (e.g. fifteen black mana symbols). -/
def exileManaSymbols? (c : CostSpec) : Option (Option Color × Nat × ObjectPred) :=
  c.items.findSome? fun
    | .exile (.totalManaSymbolsAtLeast col? (.const n)) _ (.filter pred) _ =>
      if n ≥ 0 then some (col?, n.toNat, pred) else none
    | _ => none

/-- True when `c` contains a `sacrifice` of a legendary artifact. -/
def sacrificeLegendaryArtifact (c : CostSpec) : Bool :=
  c.items.any fun
    | .sacrifice (.count (.const 1)) (.filter (.all #[.hasSupertype .legendary, .hasType .artifact])) => true
    | _ => false

/-- True when `c` contains a `sacrifice` of an Equipment attached to this permanent. -/
def sacrificeEquipmentAttachedToSource (c : CostSpec) : Bool :=
  c.items.any fun
    | .sacrifice (.count (.const 1)) (.filter (.all #[.hasSubtype (.literal s), .attachedTo .this])) =>
      s == .equipment
    | _ => false

/-- True when `c` contains a `sacrifice` of another creature or artifact. -/
def sacrificeAnotherCreatureOrArtifact (c : CostSpec) : Bool :=
  c.items.any fun
    | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]])) => true
    | .sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .artifact, .hasType .creature]])) => true
    | _ => false

/-- True when paying `c` moves any object to or from a library (CR 605.1a). -/
def movesToOrFromLibrary (c : CostSpec) : Bool :=
  c.items.any CostItem.movesToOrFromLibrary

/-- True when paying `c` requires a chosen value for `{X}` (CR 107.3a / 601.2b). -/
def containsX (c : CostSpec) : Bool :=
  c.items.any CostItem.containsX

/-- Remove the first item in `c` satisfying `pred`, leaving any remaining identical items intact
(used when multiple independent additional costs share the same non-pick cost item, CR 601.2b / 601.2h). -/
def eraseFirstItem (c : CostSpec) (pred : CostItem → Bool) : CostSpec :=
  match c.items.findIdx? pred with
  | some i => { c with items := c.items.eraseIdxIfInBounds i }
  | none => c

/-- True when `c` requires paying only mana (single `.mana` item, or empty). -/
def isManaOnly (c : CostSpec) : Bool :=
  c.items.all fun | .mana _ => true | _ => false

/-- If `c` is solely a generic mana cost `{n}`, return `some n`. -/
def soleGenericMana? (c : CostSpec) : Option Nat :=
  match c.items.toList with
  | [.mana { symbols := #[.generic n] }] => some n
  | _ => none

/-- If `c` is a single-item poison-counter payment (`Get N poison counters`), return `some n`. -/
def solePoisonCounters? (c : CostSpec) : Option Nat :=
  match c.items.toList with
  | [.putCounters (.const n) .poison .payer] => if n ≥ 0 then some n.toNat else none
  | _ => none

/-- Fixed constant player-counter payments in `c` (e.g. `Pay {E}{E}` -> `#[(.energy, 2)]`; CR 118.3 / 122.1). -/
def fixedPlayerCounterCosts (c : CostSpec) : Array (CounterKind × Nat) :=
  c.items.foldl (fun acc item =>
    match item with
    | .payPlayerCounters (.count (.const n)) k =>
      if n > 0 then
        let amt := n.toNat
        match acc.findIdx? (·.1 == k) with
        | some i => acc.modify i (fun (k0, v) => (k0, v + amt))
        | none => acc.push (k, amt)
      else acc
    | _ => acc) #[]

/-- Total fixed energy `{E}` cost in `c` (CR 107.14 / 118.3). -/
def payEnergy (c : CostSpec) : Nat :=
  (c.fixedPlayerCounterCosts.find? (·.1 == .energy)).map Prod.snd |>.getD 0

/-- First dynamic or variable player-counter payment in `c`, if any. -/
def playerCounterCostItem? (c : CostSpec) : Option (CostCountSpec × CounterKind) :=
  c.items.findSome? fun
    | .payPlayerCounters cnt k => some (cnt, k)
    | _ => none

-- Reusable canonical cost builders (zero card-specific constructors).

def tapOnly : CostSpec := ofItem .tapSelf
def discardCard : CostSpec := ofItem (.discard (.exact 1) .hand)
def discardNonland : CostSpec := ofItem (.discard (.exact 1) (.matching (.not (.hasType .land))))
def discardLegendarySameName : CostSpec :=
  ofItem (.discard (.exact 1) (.matching (.all #[
    .hasSupertype .legendary,
    .shares .name (.inZones .battlefield (.all #[.hasSupertype .legendary, .controlledBy .you]))
  ])))

def sacrificeCreature : CostSpec :=
  ofItem (.sacrifice (.exact 1) (.filter (.hasType .creature)))
def sacrificeAnotherCreature : CostSpec :=
  ofItem (.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasType .creature])))
def sacrificeAnotherSubtype (sub : CardSubtype) : CostSpec :=
  ofItem (.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasSubtype (.literal sub)])))
def sacrificeArtifact : CostSpec :=
  ofItem (.sacrifice (.exact 1) (.filter (.hasType .artifact)))
def sacrificeLegendaryArtifactSpec : CostSpec :=
  ofItem (.sacrifice (.exact 1) (.filter (.all #[.hasSupertype .legendary, .hasType .artifact])))
def sacrificeLegendaryArtifactOrCreature : CostSpec :=
  ofItem (.sacrifice (.exact 1) (.filter (.all #[.hasSupertype .legendary, .any #[.hasType .artifact, .hasType .creature]])))
def sacrificeArtifactOrCreature : CostSpec :=
  ofItem (.sacrifice (.exact 1) (.filter (.any #[.hasType .artifact, .hasType .creature])))
def sacrificeAnotherCreatureOrArtifactSpec : CostSpec :=
  ofItem (.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]])))
def sacrificeEquipmentAttached : CostSpec :=
  ofItem (.sacrifice (.exact 1) (.filter (.all #[.hasSubtype (.literal .equipment), .attachedTo .this])))
def sacrificeArtifactOrDiscardNonland : CostSpec :=
  ofItem (.or #[sacrificeArtifact, discardNonland])
def sacrificeArtifactOrDiscardCard : CostSpec :=
  ofItem (.or #[sacrificeArtifact, discardCard])
def tapUntappedCreature : CostSpec :=
  ofItem (.tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you]))
def tapTwoUntappedArtifacts : CostSpec :=
  ofItem (.tapObjects (.exact 2) (.all #[.hasType .artifact, .tapped false, .controlledBy .you]))

/-- Crew `n` cost: tap any number of other untapped creatures you control with
total power `n` or more (CR 702.122a). -/
def crewCost (power : Nat) : CostSpec :=
  ofItem (.tapObjects (.totalPowerAtLeast (.const power))
    (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you]))

/-- Teamwork `n` optional additional cost: tap any number of untapped creatures
you control with total power `n` or more (CR 702.194a). -/
def teamworkCost (power : Nat) : CostSpec :=
  ofItem (.tapObjects (.totalPowerAtLeast (.const power))
    (.all #[.hasType .creature, .tapped false, .controlledBy .you]))

/-- Exile any number of black cards from your graveyard with `n` or more black
mana symbols among their mana costs. -/
def exileBlackManaSymbols (n : Nat := 15) : CostSpec :=
  ofItem (.exile (.totalManaSymbolsAtLeast (some .black) (.const n)) .yourGraveyard
    (.filter (.all #[.hasColor (.literal .black), .isKind .card])))

/-- Sneak alternative cost: pay `cost` and return an unblocked attacking
creature you control to its owner's hand (CR 702.190a). -/
def sneakFullCost (base : CostSpec) : CostSpec :=
  base.append (ofItem (.returnToHand (.exact 1) (.filter (.all #[
    .hasType .creature, .combatRole .unblocked, .controlledBy .you
  ]))))

/-- Beam me up alternative cost: pay `cost` and return a creature you control
to its owner's hand (CR 702.196a). -/
def beamMeUpFullCost (base : CostSpec) : CostSpec :=
  base.append (ofItem (.returnToHand (.exact 1) (.filter (.all #[
    .hasType .creature, .controlledBy .you
  ]))))

/-- Web-slinging alternative cost: pay `cost` and return a tapped creature you
control to its owner's hand (CR 702.188a). -/
def webSlingingFullCost (base : CostSpec) : CostSpec :=
  base.append (ofItem (.returnToHand (.exact 1) (.filter (.all #[
    .hasType .creature, .tapped true, .controlledBy .you
  ]))))

end CostSpec

/-- A spell's additional cost specification (CR 118.8 / 601.2b,f,h). -/
structure AdditionalCostSpec where
  cost : CostSpec
  optional : Bool := false
  /-- True when the player may pay this additional cost any number of times
  (Multikicker CR 702.33c, Replicate CR 702.56a, Squad CR 702.157a). -/
  repeatable : Bool := false
  /-- Optional keyword tag when generated by a keyword (e.g. `.kicker`, `.teamwork`, `.gift`). -/
  keywordTag? : Option ParamKeywordTag := none
deriving Inhabited, BEq, HasTextChange

namespace AdditionalCostSpec

/-- Mandatory additional cost (printed `"As an additional cost to cast this spell, ..."`). -/
def mandatory (cost : CostSpec) : AdditionalCostSpec :=
  { cost, optional := false }

/-- Optional additional cost (e.g. Kicker CR 702.33a, Teamwork CR 702.194a, Gift CR 702.174a). -/
def opt (cost : CostSpec) (tag? : Option ParamKeywordTag := none)
    (repeatable : Bool := false) : AdditionalCostSpec :=
  { cost, optional := true, repeatable, keywordTag? := tag? }

end AdditionalCostSpec

/-- A spell's alternative cost specification (CR 118.9 / 601.2b,f). -/
structure AlternativeCostSpec where
  cost : CostSpec
  fromZones : Array ZoneKind := #[.hand]
  condition? : Option Condition := none
  /-- Optional keyword tag when generated by a keyword (e.g. `.morph`, `.flashback`, `.impending`, `.sneak`). -/
  keywordTag? : Option ParamKeywordTag := none
  /-- True when casting via this alternative cost casts the card face down as a
  2/2 creature with no text, name, subtypes, or mana cost (Morph CR 702.37a/c). -/
  faceDown : Bool := false
deriving Inhabited, BEq, HasTextChange

-- Compile-time guards for `CostSpec` / `CostItem` / `LoyaltySymbol`.

end Mtg.Engine
