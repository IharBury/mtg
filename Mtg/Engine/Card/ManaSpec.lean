import Mtg.Engine.Card.ManaTypes
import Mtg.Engine.Card.Expr

/-!
# Symbolic Mana Specifications (Layer 1 — CR 106, 605)

Card-level declarative mana-production specifications (`ManaPoolPalette`,
`ManaSpec`) parameterized over the Layer-1 expression algebra (`ValueExpr`,
`ObjectExpr`, `PlayerExpr`), anchored to the 6 November 2026 Comprehensive
Rules (CR 106.1, 106.6, 106.7, 605).

Layer-0 evaluated mana types (`ManaType`, `ManaOutput`, `ManaObjectPred`,
`ManaAbilityPred`, `SpellRiderSpec`, `ManaSpend`, `ManaSpendRestriction`) live
in `Mtg.Engine.Card.ManaTypes` below `Mtg.Engine.Mana` and are re-exported here.
-/

namespace Mtg.Engine

/-- Symbolic palette of mana types a mana ability can produce (CR 106.1 / 106.7). -/
inductive ManaPoolPalette where
  | explicit (types : Array ManaType)
  | explicitPlusChosenColor (fixed : Array ManaType)
  | anyColor
  | chosenColorOnSource
  | chosenColorFromStep (var : VarId)
  | commanderColorIdentity (who : PlayerExpr := .you)
  | colorsAmong (objs : ObjectExpr)
  /-- Types of mana that lands matching `lands` could produce (CR 106.7, e.g.
  Exotic Orchard, Reflecting Pool). -/
  | typesLandsCouldProduce (lands : ObjectExpr)
  /-- Mana type last noted on this source permanent (e.g. Jeweled Amulet). -/
  | lastNotedManaType
  /-- Any type of mana produced by the land that triggered this mana ability (CR 106.12 / 605.1b, e.g. Lavaleaper). -/
  | typesProducedByTrigger
deriving Inhabited, BEq, HasTextChange

namespace ManaPoolPalette

/-- Whether this palette depends on CR 106.7 "could produce" land inspection
(skipped by `intrinsicLandMana` to break Reflecting Pool / Exotic Orchard cycles). -/
def usesLandsCouldProduce : ManaPoolPalette → Bool
  | .typesLandsCouldProduce _ => true
  | _ => false

end ManaPoolPalette

/-- Card-level declarative mana-production specification (CR 106.1 / 605). -/
inductive ManaSpec where
  /-- Fixed or quantity-scaled sequence of mana types (e.g. `{R}{R}`, or `{G}` for each Elf). -/
  | sequence (items : Array (ManaType × ValueExpr))
  /-- `amount` mana of any one type from `palette`. -/
  | oneOf (palette : ManaPoolPalette) (amount : ValueExpr := .const 1)
  /-- `amount` mana in any combination of types from `palette`. -/
  | combination (palette : ManaPoolPalette) (amount : ValueExpr := .const 1)
  /-- `amount` mana of different colors chosen from `palette` (e.g. Firemind Vessel, Interplanar Beacon). -/
  | distinctColors (palette : ManaPoolPalette) (amount : ValueExpr := .const 2)
  /-- One mana of a type among `palette` (empty palette adds 0 mana, CR 106.1 / 106.7).
  When `includeColorless` is `false` ("any color", e.g. Exotic Orchard), `{C}` is excluded;
  when `true` ("any type", e.g. Reflecting Pool), `{C}` is included. -/
  | colorAmong (palette : ManaPoolPalette) (includeColorless : Bool := false)
  /-- For each color among `objs`, add one mana of that color (CR 106.1a, e.g. Bloom Tender). -/
  | oneOfEachColor (objs : ObjectExpr)
deriving Inhabited, BEq, HasTextChange

namespace ManaSpec

/-- Lift an evaluated `ManaOutput` into a constant `ManaSpec`. -/
def ofOutput : ManaOutput → ManaSpec
  | .fixed m => .sequence (m.map (fun t => (t, .const 1)))
  | .oneOf ts n => .oneOf (.explicit ts) (.const (Int.ofNat n))
  | .combination ts n => .combination (.explicit ts) (.const (Int.ofNat n))
  | .distinctColors ts n => .distinctColors (.explicit ts) (.const (Int.ofNat n))
  | .colorAmong ts incC => .colorAmong (.explicit ts) incC

/-- Single fixed mana type (`{C}`, `{G}`, etc.). -/
def fixedOne (t : ManaType) : ManaSpec :=
  .sequence #[(t, .const 1)]

/-- Fixed sequence of mana types (`{C}{C}`, `{W}{U}`, etc.). -/
def fixed (ts : Array ManaType) : ManaSpec :=
  .sequence (ts.map fun t => (t, .const 1))

/-- Project a constant `ManaSpec` (one requiring no game-state lookup) to a `ManaOutput`. -/
def toConstantOutput? : ManaSpec → Option ManaOutput
  | .sequence items =>
    let rec go (xs : List (ManaType × ValueExpr)) (acc : Array ManaType) : Option (Array ManaType) :=
      match xs with
      | [] => some acc
      | (t, v) :: rest =>
        match v.evalConst? 0 with
        | some n => go rest (acc ++ Array.replicate n.toNat t)
        | none => none
    (go items.toList #[]).map ManaOutput.fixed
  | .oneOf (.explicit ts) amt => (amt.evalConst? 0).map (fun n => .oneOf ts n.toNat)
  | .oneOf .anyColor amt => (amt.evalConst? 0).map (fun n => .oneOf anyColorMana n.toNat)
  | .combination (.explicit ts) amt => (amt.evalConst? 0).map (fun n => .combination ts n.toNat)
  | .combination .anyColor amt =>
    (amt.evalConst? 0).map (fun n => .combination anyColorMana n.toNat)
  | .distinctColors (.explicit ts) amt => (amt.evalConst? 0).map (fun n => .distinctColors ts n.toNat)
  | .distinctColors .anyColor amt =>
    (amt.evalConst? 0).map (fun n => .distinctColors anyColorMana n.toNat)
  | .colorAmong (.explicit ts) incC => some (.colorAmong ts incC)
  | .colorAmong .anyColor incC => some (.colorAmong anyColorMana incC)
  | _ => none

/-- Whether this `ManaSpec` queries CR 106.7 "could produce" on lands. -/
def usesLandsCouldProduce : ManaSpec → Bool
  | .oneOf pal _ | .combination pal _ | .distinctColors pal _ | .colorAmong pal _ => pal.usesLandsCouldProduce
  | .sequence _ | .oneOfEachColor _ => false

/-- Best-effort static mana types this spec may produce (used by card-level
color-identity / summary queries). -/
def staticPossibleTypes : ManaSpec → Array ManaType
  | .sequence items => items.map Prod.fst
  | .oneOf (.explicit ts) _ | .combination (.explicit ts) _ | .distinctColors (.explicit ts) _ | .colorAmong (.explicit ts) _ => ts
  | .oneOf .anyColor _ | .combination .anyColor _ | .distinctColors .anyColor _ | .colorAmong .anyColor _
  | .oneOf (.explicitPlusChosenColor _) _ | .combination (.explicitPlusChosenColor _) _ | .distinctColors (.explicitPlusChosenColor _) _
  | .colorAmong (.explicitPlusChosenColor _) _
  | .oneOf .chosenColorOnSource _ | .combination .chosenColorOnSource _ | .distinctColors .chosenColorOnSource _
  | .colorAmong .chosenColorOnSource _
  | .oneOf (.chosenColorFromStep _) _ | .combination (.chosenColorFromStep _) _ | .distinctColors (.chosenColorFromStep _) _
  | .colorAmong (.chosenColorFromStep _) _
  | .oneOf (.commanderColorIdentity _) _ | .combination (.commanderColorIdentity _) _ | .distinctColors (.commanderColorIdentity _) _
  | .colorAmong (.commanderColorIdentity _) _
  | .oneOf (.colorsAmong _) _ | .combination (.colorsAmong _) _ | .distinctColors (.colorsAmong _) _
  | .colorAmong (.colorsAmong _) _
  | .oneOfEachColor _ => anyColorMana
  | .oneOf .lastNotedManaType _ | .combination .lastNotedManaType _ | .distinctColors .lastNotedManaType _
  | .colorAmong .lastNotedManaType _
  | .oneOf .typesProducedByTrigger _ | .combination .typesProducedByTrigger _ | .distinctColors .typesProducedByTrigger _
  | .colorAmong .typesProducedByTrigger _ => anyColorMana.push .colorless
  | .oneOf (.typesLandsCouldProduce _) _ | .combination (.typesLandsCouldProduce _) _ | .distinctColors (.typesLandsCouldProduce _) _
  | .colorAmong (.typesLandsCouldProduce _) _ => #[]

end ManaSpec

/-- Complete declarative mana-production specification carried by an
`ActivatedAbility` (CR 106.1 / 106.6 / 605.1a). Combines the symbolic
`ManaSpec` with any spending restriction, spell riders, and resolution
self-damage (e.g. painlands, talismans). -/
structure ManaProductionSpec where
  spec : ManaSpec
  restriction : Option ManaSpendRestriction := none
  riders : Array SpellRiderSpec := #[]
  /-- Damage the source deals to its controller as this mana ability resolves
  (CR 605.3b, e.g. painlands / talismans). -/
  damageYou : Nat := 0
  /-- True when this mana isn't lost as steps and phases end until end of turn (CR 106.4 / 500.4). -/
  dontLoseUntilEot : Bool := false
  /-- True when this mana isn't lost as steps end during combat until end of combat (CR 702.189a). -/
  dontLoseUntilEndOfCombat : Bool := false
  /-- True when this mana is produced by a firebending triggered ability resolving (CR 702.189b). -/
  isFirebending : Bool := false
deriving Inhabited, BEq, HasTextChange

namespace ManaProductionSpec

/-- All spell riders attached to this mana production (combining `riders` with
any riders embedded on `restriction`). -/
def allRiders (m : ManaProductionSpec) : Array SpellRiderSpec :=
  let fromRestr := match m.restriction with | some r => r.riders | none => #[]
  m.riders.foldl (fun acc r => if acc.contains r then acc else acc.push r) fromRestr

end ManaProductionSpec

end Mtg.Engine
