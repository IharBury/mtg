import Mtg.Engine.Game.ActivationCosts.Reservations
import Mtg.Engine.Game.ManaAbilities.PlainTap

/-!
# Activation-Cost Backtracking Search & Payability (`Game.ActivationCosts.Search`)

Backtracking `CostPick` / Crew search, boast queries, and resolution-cost
payability checks, importing `ActivationCosts.Reservations` and
`ManaAbilities.PlainTap` directly with zero `@[extern]` forward hooks.
-/

namespace Mtg.Engine
namespace Game

/-- Objects that can pay `pick`, in a default order (tokens and cheaper
permanents first, preferring non-mana permanents for tap picks). -/
def costPickCandidates (g : Game) (p : PlayerId) (sourceId : Option ObjectId) (pick : CostPick)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false) :
    Array ObjectId :=
  let pl := g.player p
  let zoneCards (ids : Array ObjectId) := ids.filterMap g.findObject?
  let pool := g.cheapestFirst (g.permanentsOf p) ++ zoneCards pl.hand ++ zoneCards pl.graveyard
  let allowed := pool.filter (g.costPickAllows p sourceId pick
    (tapSource := tapSource)
    (sacrificeOrExileSource := sacrificeOrExileSource)
    (discardOrExileHandSource := discardOrExileHandSource))
  let ordered :=
    if pick.isTapPick then
      let (nonMana, manaSrcs) := allowed.partition (fun o => !g.canTapForPlainMana p o)
      nonMana ++ manaSrcs
    else allowed
  ordered.map (·.id)

/-- Branch-and-bound fold over `k`-element combinations of `cands`, short-circuiting
as soon as `isDone acc` becomes true. -/
def searchCombinations {α : Type} (cands : Array ObjectId) (k : Nat)
    (init : α) (isDone : α → Bool)
    (onPicked : Array ObjectId → α → α) : α :=
  let rec go (start left : Nat) (picked : Array ObjectId) (acc : α) : α :=
    if isDone acc then acc
    else if left = 0 then onPicked picked acc
    else if h : start + left > cands.size then acc
    else
      let acc1 := go (start + 1) (left - 1) (picked.push cands[start]!) acc
      if isDone acc1 then acc1
      else go (start + 1) left picked acc1
  termination_by cands.size - start
  go 0 k #[] init

/-- Configuration for unified disjoint `CostPick` backtracking (`Game.searchDisjointPicks`). -/
structure CostPickSearchCfg where
  sourceId : Option ObjectId := none
  tapSource : Bool := false
  sacrificeOrExileSource : Bool := false
  discardOrExileHandSource : Bool := false
  used : Array ObjectId := #[]
  preTappedIds : Array ObjectId := #[]
  bfSacReservedIds : Array ObjectId := #[]
  nonBfReservedIds : Array ObjectId := #[]
  /-- When true, once no remaining pick is a tap pick, short-circuit via
  `searchDisjointPicks` existence instead of enumerating non-tap combinations. -/
  stopWhenNoRemainingTapPicks : Bool := false
deriving Inhabited

/-- Unified branch-and-bound disjoint `CostPick` assignment solver shared by
`ActivationCosts`, `LandsAndMana`, and `Agent` (CR 118.10 / 602.2b). Honors
`CostPick.isTapPick`, `CostPick.isBfSacRemoval`, `CostPick.isNonBfRemoval`, and
`.removeCounters` counter multiplicity. Calls `onComplete firstSlice tappedIds removedIds acc`
for each valid full assignment until `isDone acc` holds. -/
partial def searchDisjointPicks {α : Type} (g : Game) (p : PlayerId)
    (picks : Array CostPick) (cfg : CostPickSearchCfg)
    (init : α) (isDone : α → Bool)
    (onComplete : Array ObjectId → Array ObjectId → Array ObjectId → α → α)
    (canContinue : Array ObjectId → α → Bool := fun _ _ => true) : α :=
  let rec go (idx : Nat) (used tappedIds removedIds firstSlice : Array ObjectId) (acc : α) : α :=
    if isDone acc || !canContinue tappedIds acc then acc
    else if idx ≥ picks.size then
      onComplete firstSlice tappedIds removedIds acc
    else if cfg.stopWhenNoRemainingTapPicks &&
        !(picks.extract idx picks.size).any CostPick.isTapPick then
      let remOk :=
        searchDisjointPicks g p (picks.extract idx picks.size)
          { cfg with
            used
            preTappedIds := cfg.preTappedIds ++ tappedIds
            stopWhenNoRemainingTapPicks := false }
          false id (fun _ _ _ _ => true)
      if remOk then onComplete firstSlice tappedIds removedIds acc else acc
    else
      let pick := picks[idx]!
      let isTapPick := pick.isTapPick
      let isBfSacPick := pick.isBfSacRemoval
      let isNonBfPick := pick.isNonBfRemoval
      let laterSacAttachedEquip :=
        isBfSacPick && (picks.extract (idx + 1) picks.size).any CostPick.isSacrificeEquipmentAttachedToSource
      let baseCands :=
        (g.costPickCandidates p cfg.sourceId pick
          (tapSource := cfg.tapSource)
          (sacrificeOrExileSource := cfg.sacrificeOrExileSource || laterSacAttachedEquip)
          (discardOrExileHandSource := cfg.discardOrExileHandSource)).filter fun cid =>
            !used.contains cid &&
              !(isTapPick && (cfg.preTappedIds.contains cid || tappedIds.contains cid)) &&
              !(isBfSacPick && cfg.bfSacReservedIds.contains cid &&
                (g.findObject? cid).any (·.isOnBattlefield)) &&
              !(isNonBfPick && cfg.nonBfReservedIds.contains cid &&
                (g.findObject? cid).any (!·.isOnBattlefield))
      let cands : Array ObjectId :=
        match pick with
        | .custom (.removeCounters _ kind? _) =>
          baseCands.foldl (fun acc cid =>
            match g.findObject? cid with
            | some o => acc ++ Array.replicate (matchingCounterCount o kind?) cid
            | none => acc) #[]
        | _ => baseCands
      if cands.size < pick.count then acc
      else
        searchCombinations cands pick.count acc isDone fun picked curAcc =>
          let nextFirst := if idx == 0 then picked else firstSlice
          let nextTap := if isTapPick then tappedIds ++ picked else tappedIds
          let nextRem :=
            if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
          go (idx + 1) (used ++ picked) nextTap nextRem nextFirst curAcc
  go 0 cfg.used #[] #[] #[] init

/-- First valid candidate slice for `picks[0]` (in `cheapestFirst` order) that
leaves the remaining `picks` payable with distinct objects (CR 602.2b / 118.10). -/
def firstPayableCostPickSlice? (g : Game) (p : PlayerId) (sourceId : Option ObjectId)
    (picks : Array CostPick)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false)
    (used : Array ObjectId := #[])
    (preTappedIds : Array ObjectId := #[])
    (sacReservedIds : Array ObjectId := #[])
    (nonBfReservedIds : Array ObjectId := #[]) : Option (Array ObjectId) :=
  if picks.isEmpty then none
  else
    g.searchDisjointPicks p picks
      { sourceId, tapSource, sacrificeOrExileSource, discardOrExileHandSource,
        used, preTappedIds, bfSacReservedIds := sacReservedIds, nonBfReservedIds }
      none Option.isSome (fun firstSlice _ _ _ => some firstSlice)

/-- Whether every pick can be paid by different objects, accounting for whether
`sourceId` itself is separately tapped, sacrificed/exiled, or discarded/exiled
from hand (CR 602.2b / 118.3 / 118.10). -/
def costPicksPayable (g : Game) (p : PlayerId) (sourceId : Option ObjectId) (picks : Array CostPick)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false)
    (used : Array ObjectId := #[])
    (preTappedIds : Array ObjectId := #[])
    (sacReservedIds : Array ObjectId := #[])
    (nonBfReservedIds : Array ObjectId := #[]) :
    Bool :=
  if picks.isEmpty then true
  else
    g.searchDisjointPicks p picks
      { sourceId, tapSource, sacrificeOrExileSource, discardOrExileHandSource,
        used, preTappedIds, bfSacReservedIds := sacReservedIds, nonBfReservedIds }
      false id (fun _ _ _ _ => true)

/-- Unified branch-and-bound search over subsets of untapped creatures with total
effective crew power ≥ `crewN` (`g.effectiveCrewPower`, CR 702.122a), invoking
`onCrew` for each qualifying subset until `isDone acc` holds. -/
def searchCrewSelections {α : Type} (g : Game) (p : PlayerId) (vehicleId : ObjectId)
    (crewN : Nat) (init : α) (isDone : α → Bool)
    (onCrew : Array ObjectId → α → α)
    (orderedCands? : Option (Array GameObject) := none)
    (excludeSelf : Bool := true)
    (tapSource : Bool := false)
    (used : Array ObjectId := #[])
    (preTappedIds : Array ObjectId := #[])
    (canContinue : Array ObjectId → α → Bool := fun _ _ => true) : α :=
  let exclSelf := excludeSelf || tapSource
  let cands :=
    (orderedCands?.getD
      ((g.creaturesControlledBy p).filter (fun c => (!exclSelf || c.id != vehicleId) && !c.status.tapped))).filter
      (fun c =>
        (!exclSelf || c.id != vehicleId) && !c.status.tapped &&
          !used.contains c.id && !preTappedIds.contains c.id)
  if crewN == 0 then
    if canContinue #[] init then onCrew #[] init else init
  else
    let powers := cands.map (fun c => g.effectiveCrewPower c vehicleId)
    let sufPow : Array Nat := Id.run do
      let mut out := Array.replicate (cands.size + 1) 0
      let mut i := cands.size
      while i > 0 do
        i := i - 1
        out := out.set! i (out[i + 1]! + powers[i]!)
      return out
    let rec go (idx : Nat) (curPow : Nat) (picked : Array ObjectId) (acc : α) : α :=
      if isDone acc || !canContinue picked acc then acc
      else if curPow ≥ crewN then onCrew picked acc
      else if h : idx ≥ cands.size then acc
      else if curPow + sufPow[idx]! < crewN then acc
      else
        let pwr := powers[idx]!
        if pwr == 0 then
          go (idx + 1) curPow picked acc
        else
          let acc1 := go (idx + 1) (curPow + pwr) (picked.push cands[idx]!.id) acc
          if isDone acc1 then acc1
          else go (idx + 1) curPow picked acc1
    termination_by cands.size - idx
    go 0 0 #[] init

/-- Find a subset of untapped creatures `p` controls (excluding `vehicleId` when
`excludeSelf || tapSource`) with total effective crew power at least `crewN`
whose tapping still leaves `allPicks` payable (CR 118.10 / 602.2b / 702.122a). -/
def firstPayableCrewSelection? (g : Game) (p : PlayerId) (vehicleId : ObjectId)
    (crewN : Nat) (allPicks : Array CostPick)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false)
    (orderedCands? : Option (Array GameObject) := none)
    (disjointFromAllPicks : Bool := false)
    (preTappedIds : Array ObjectId := #[])
    (used : Array ObjectId := #[])
    (sacReservedIds : Array ObjectId := #[])
    (excludeSelf : Bool := true) : Option (Array ObjectId) :=
  g.searchCrewSelections p vehicleId crewN none Option.isSome
    (fun picked _ =>
      let ok :=
        allPicks.isEmpty ||
          g.costPicksPayable p (some vehicleId) allPicks
            (tapSource := tapSource)
            (sacrificeOrExileSource := sacrificeOrExileSource)
            (discardOrExileHandSource := discardOrExileHandSource)
            (used := if disjointFromAllPicks then used ++ picked else used)
            (preTappedIds := preTappedIds ++ picked)
            (sacReservedIds := sacReservedIds)
      if ok then some picked else none)
    (orderedCands? := orderedCands?)
    (excludeSelf := excludeSelf)
    (tapSource := tapSource)
    (used := used)
    (preTappedIds := preTappedIds)


/-- Colored mana symbols of `col` among `ids` for Zemo's boast, counting hybrid
symbols that include `col` (MSH 128 / CR 612.2). -/
def zemoBoastBlackSymbols (g : Game) (ids : Array ObjectId) (col : Color := .black) : Nat :=
  ids.foldl (fun n id =>
    match g.findObject? id with
    | some o => n + (g.baseCard o).manaCost.symbolsIncludingColor col
    | none => n) 0

/-- True when `ids` are `col` cards in `p`'s graveyard whose mana costs have
fifteen or more `col` mana symbols, including `{col/x}` hybrids (MSH 128 / CR 612.2). -/
def canPayZemoBoast (g : Game) (p : PlayerId) (ids : Array ObjectId) (col : Color := .black) : Bool :=
  !ids.isEmpty &&
    ids.all (fun id =>
      match g.findObject? id with
      | some o =>
        o.zone == .graveyard p && isDiscardableCard o && (g.colors o).contains col
      | none => false) &&
    g.zemoBoastBlackSymbols ids col >= 15

/-- True when a boast ability of `o` may be activated (MSH / CR 702.142). -/
def canActivateBoast (g : Game) (o : GameObject) : Bool :=
  (g.activatedAbilitiesOf o).any ActivatedAbility.isBoast &&
    g.declaredAsAttackerThisTurn o.id && !g.boastUsedThisTurn o.id


/-- Multiply a `ManaCost` by `times` (for repeatable additional and resolution
costs such as multikicker CR 702.33c, squad CR 702.157a, and replicate CR 702.56a). -/
def repeatManaCost (mc : ManaCost) (times : Nat) : ManaCost :=
  if times == 0 then ManaCost.empty
  else if times == 1 then mc
  else { symbols := (List.replicate times mc.symbols.toList).flatten.toArray }

/-- Decompose non-mana items in `cost` into synchronous direct items (`.tapSelf`,
`.payLife`, self `.removeCounters`) and interactive `CostPick`s (paid via object
prompts), returning `none` if `cost` contains an unsupported item (CR 118.3). -/
def splitResolutionNonManaCost (cost : CostSpec) :
    Option (Array CostItem × Array CostPick) := Id.run do
  let mut direct : Array CostItem := #[]
  let mut picks : Array CostPick := #[]
  for item in cost.items do
    match item with
    | .mana _ => pure ()
    | .tapSelf | .payLife _ | .removeCounters _ (some _) .self | .havePlayerDraw _ _ =>
      direct := direct.push item
    | _ =>
      match optionalCostPickOfItem? item with
      | some pick => picks := picks.push pick
      | none => return none
  return some (direct, picks)

/-- Whether `p` can currently pay all non-mana items of `cost` `times` times
during resolution (including synchronous direct items and interactive
`CostPick`s; CR 118.3). -/
def canPayResolutionNonManaCost (g : Game) (p : PlayerId) (cost : CostSpec)
    (sourceId : Option ObjectId := none) (guard : BoolChoiceGuard := {})
    (times : Nat := 1) : Bool :=
  if times == 0 then false
  else
    match cost.items.toList with
    | .exile _ .stack .self :: _ =>
      let spellId? := g.resolvingSpell <|> sourceId
      let onStack := spellId?.any fun sid =>
        (g.findObject? sid).any (fun o => o.zone == .stack && !o.isCopy)
      let approaches := (g.player p).graveyard.filter fun id =>
        (g.findObject? id).any (fun o => g.name o == "Sphinx's Approach")
      (if onStack then 1 else 0) + approaches.size ≥ 5
    | [.forage] =>
      let exilePick : CostPick := .custom (.exile (.exact 3) .yourGraveyard (.filter .anyObject))
      let sacFoodPick : CostPick := .custom (.sacrifice (.exact 1) (.filter (.hasSubtype (.literal .food))))
      (g.costPickCandidates p sourceId exilePick).size ≥ 3 * times ||
        (g.costPickCandidates p sourceId sacFoodPick).size ≥ times
    | _ =>
      match splitResolutionNonManaCost cost with
      | none => false
      | some (direct, basePicks) => Id.run do
        let mut lifeNeed : Nat := 0
        for item in direct do
          match item with
          | .tapSelf =>
            if times > 1 then return false
            let ok := ((guard.untappedSource? <|> sourceId).bind g.findObject?).any
              (fun o => o.isOnBattlefield && !o.status.tapped)
            if !ok then return false
          | .payLife amtExpr =>
            let v := EvalExpr.evalValue g { controller := p, sourceId } amtExpr
            if v < 0 then return false
            lifeNeed := lifeNeed + v.toNat * times
          | .removeCounters cnt (some ck) .self =>
            let n : Nat :=
              match cnt with
              | .count v => max 1 (EvalExpr.evalValue g { controller := p, sourceId } v).toNat
              | _ => 1
            let ok := (((guard.counterOnSource?.map Prod.fst) <|> sourceId).bind g.findObject?).any
              (fun o => o.isOnBattlefield && o.status.counterCount ck ≥ n * times)
            if !ok then return false
          | .havePlayerDraw who _ =>
            let targetSlots : Array (Array Target) :=
              match g.topInterp? with
              | some st => st.ctx.targetSlots
              | none =>
                match (g.resolvingAbility <|> g.resolvingSpell).bind g.stackEntry? with
                | some se => se.targets.map fun t => #[t]
                | none => #[]
            let env : EvalEnv := { controller := p, sourceId, targetSlots }
            let players := (EvalExpr.evalPlayer g env who).filter g.stillInGame
            if players.isEmpty then return false
          | _ => return false
        if lifeNeed > 0 && !g.canPayLife p lifeNeed then
          return false
        if basePicks.isEmpty then
          return true
        let allPicks :=
          if times == 1 then basePicks
          else (List.replicate times basePicks.toList).flatten.toArray
        return g.costPicksPayable p sourceId allPicks

/-- Whether `p` can currently pay both mana (from pool) and all non-mana items
of `cost` `times` times during resolution (CR 118.3). -/
def canPayResolutionCost (g : Game) (p : PlayerId) (cost : CostSpec)
    (sourceId : Option ObjectId := none) (guard : BoolChoiceGuard := {})
    (times : Nat := 1) : Bool :=
  let manaOk :=
    !cost.mana.includesManaPayment ||
      (g.player p).manaPool.canPay (repeatManaCost cost.mana times) (g.withSpendAsAnyColor p {})
  manaOk && g.canPayResolutionNonManaCost p cost sourceId guard times


end Game
end Mtg.Engine
