import Mtg.Engine.Game.EvalExpr
import Mtg.Engine.Game.Layers.CombatQueries

/-!
# Activation-Cost Search, Reservations & Payability (`Game.ActivationCosts.Search`)

Pure `Game.EvalExpr`-only reservation predicates, counter-kind resolution,
backtracking `CostPick` / Crew search, boast queries, and resolution-cost
payability checks, decoupled from `CostManaPrint` and execution-side `-O0`
`Game` modules so `ActivationCosts.Search` and `ManaAbilities.Defs` compile
directly above `GameCore`.
-/

namespace Mtg.Engine
namespace Game

/-- Forward reference to `ManaAbilities.canTapForPlainMana` (resolved at link time via `@[export]`). -/
@[extern "mtg_game_can_tap_for_plain_mana"]
private opaque canTapForPlainManaFwd (g : Game) (p : PlayerId) (o : GameObject) : Bool := false

/-- Default order for paying a cost with permanents: tokens first, then the
lowest mana value. -/
def cheapestFirst (g : Game) (cands : Array GameObject) : Array GameObject :=
  let key (x : GameObject) : Nat := (if x.printed.isToken then 0 else 1000) + g.objectManaValue x
  cands.qsort (fun a b => key a < key b)

/-- Whether `sid` was already sacrificed from the battlefield as a cost for
`forObject` (CR 601.2h). -/
def sourceSacrificedForCost (g : Game) (sid : ObjectId) (forObject : Option ObjectId)
    (sinceIdx : Nat := 0) : Bool :=
  match forObject with
  | none => false
  | some fid =>
    let slice := g.events.extract (min sinceIdx g.events.size) g.events.size
    slice.any fun
      | .rules _ (.zone (.moved before _ .battlefield _ ..)) cause _ =>
        before.id == some sid &&
          match cause.unreplaced with
          | .costPayment .sacrifice _ (some f) => f == fid
          | _ => false
      | _ => false

/-- Whether `sid` was already discarded from its owner's hand as a cost for
`forObject` (CR 601.2h). -/
def sourceDiscardedFromHandForCost (g : Game) (sid : ObjectId) (forObject : Option ObjectId)
    (sinceIdx : Nat := 0) : Bool :=
  match forObject with
  | none => false
  | some fid =>
    let slice := g.events.extract (min sinceIdx g.events.size) g.events.size
    slice.any fun
      | .rules _ (.zone (.moved before _ (.hand _) _ ..)) cause _ =>
        before.id == some sid &&
          match cause.unreplaced with
          | .costPayment .discard _ (some f) => f == fid
          | _ => false
      | _ => false

/-- Whether `sid` was already tapped to pay `{T}` for `forObject` (CR 601.2h). -/
def sourceTappedForCost (g : Game) (sid : ObjectId) (forObject : Option ObjectId)
    (sinceIdx : Nat := 0) : Bool :=
  match forObject with
  | none => false
  | some fid =>
    let slice := g.events.extract (min sinceIdx g.events.size) g.events.size
    slice.any fun
      | .rules _ (.permanent (.tapped snap _)) cause _ =>
        snap.id == some sid &&
          match cause.unreplaced with
          | .costPayment .tap _ (some f) => f == fid
          | _ => false
      | _ => false

/-- Whether `sid` already paid a counter cost of `costKind` (and optional
`counterKind?`) for `forObject` (CR 601.2h). -/
def sourceCounterCostPaidFor (g : Game) (sid : ObjectId) (forObject : Option ObjectId)
    (costKind : CostKind) (counterKind? : Option CounterKind := none)
    (sinceIdx : Nat := 0) : Bool :=
  match forObject with
  | none => false
  | some fid =>
    let slice := g.events.extract (min sinceIdx g.events.size) g.events.size
    slice.any fun
      | .rules _ (.permanent (.counters (.object snap) ck ..)) cause _ =>
        snap.id == some sid && counterKind?.all (· == ck) &&
          match cause.unreplaced with
          | .costPayment k _ (some f) => k == costKind && f == fid
          | _ => false
      | _ => false

/-- Whether `sid` left the battlefield after `sinceIdx` as part of a cost paid
by `p` (e.g. sacrificing or exiling `sid` to a CR 601.2g mana ability). -/
def sourceRemovedByCostSince (g : Game) (p : PlayerId) (sid : ObjectId)
    (sinceIdx : Nat := 0) : Bool :=
  let slice := g.events.extract (min sinceIdx g.events.size) g.events.size
  slice.any fun
    | .rules _ (.zone (.moved before _ .battlefield _ ..)) cause _ =>
      before.id == some sid &&
        match cause.unreplaced with
        | .costPayment .sacrifice q _ | .costPayment .exile q _ => q == p
        | _ => false
    | _ => false

/-- Whether `prop` still requires its `sourceId` to remain on the battlefield
for an unpaid battlefield-source cost (CR 601.2g / 601.2h / 602.2b). -/
def proposedNeedsBattlefieldSource (g : Game) (prop : ProposedSpell)
    (sinceIdx : Nat := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size) : Bool :=
  match prop.sourceId with
  | none => false
  | some sid =>
    if prop.kind == .turnFaceUp then true
    else if prop.kind != .activatedAbility then false
    else
      let forObj := some prop.spellId
      (prop.tapSource && !g.sourceTappedForCost sid forObj sinceIdx) ||
        ((prop.sacrificeSource || prop.activation.any (·.cost.sacrificeSource)) &&
          !g.sourceSacrificedForCost sid forObj sinceIdx) ||
        prop.activation.any (·.cost.exileSourceFromBattlefield) ||
        (prop.activation.any (·.cost.isLoyalty) && !prop.loyaltyPaid &&
          !g.sourceCounterCostPaidFor sid forObj .loyalty (some .loyalty) sinceIdx) ||
        (prop.removePlusOneX &&
          !g.sourceCounterCostPaidFor sid forObj .removeCounters (some .plusOnePlusOne) sinceIdx) ||
        (prop.activation.any (·.cost.removeStoryCounter) &&
          !g.sourceCounterCostPaidFor sid forObj .removeCounters (some .story) sinceIdx) ||
        (prop.activation.any (·.cost.removeIndestructibleCounter) &&
          !g.sourceCounterCostPaidFor sid forObj .removeCounters (some .indestructible) sinceIdx) ||
        (prop.activation.any (fun a =>
          (a.cost.putStunCounterOnSource &&
            !g.sourceCounterCostPaidFor sid forObj .putCounters (some .stun) sinceIdx) ||
          (a.cost.sacrificeEquipmentAttachedToSource && g.pending == .activateManaAbilities prop.caster)))

/-- Permanents currently reserved to tap for `prop` (`tapSource` if unpaid, plus
`teamworkCreatures`; CR 601.2g–h). -/
def proposedTapReservedIds (g : Game) (prop : ProposedSpell)
    (sinceIdx : Nat := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size) :
    Array ObjectId :=
  let srcTap :=
    match prop.sourceId with
    | some sid =>
      if prop.tapSource && !g.sourceTappedForCost sid (some prop.spellId) sinceIdx then #[sid]
      else #[]
    | none => #[]
  srcTap ++ prop.teamworkCreatures

/-- Permanents currently reserved to remain on the battlefield for `prop`
(`sourceId` when `proposedNeedsBattlefieldSource`, `teamworkCreatures`, unpaid
`sneakAttacker`, and unpaid `beamMeUpCreature`; CR 601.2g–h / 702.196a). -/
def proposedBattlefieldRemovalReservedIds (g : Game) (prop : ProposedSpell)
    (sinceIdx : Nat := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size) :
    Array ObjectId :=
  let srcSac :=
    match prop.sourceId with
    | some sid => if g.proposedNeedsBattlefieldSource prop sinceIdx then #[sid] else #[]
    | none => #[]
  let sneakSac :=
    match prop.sneakAttacker with
    | some aid => if !g.sneakPaid prop.spellId then #[aid] else #[]
    | none => #[]
  let beamCostPaid : Bool :=
    g.events.any fun e =>
      match e.change with
      | .rules (.cast (.announced obj _ _ costs)) =>
        obj == prop.spellId && costs.any (fun | .beamMeUp _ => true | _ => false)
      | _ => false
  let beamSac :=
    match prop.beamMeUpCreature with
    | some cid => if !beamCostPaid then #[cid] else #[]
    | none => #[]
  srcSac ++ prop.teamworkCreatures ++ sneakSac ++ beamSac

/-- Non-battlefield objects (hand or graveyard) currently reserved for `prop`'s
activation cost (CR 601.2g–h). -/
def proposedNonBfRemovalReservedIds (prop : ProposedSpell) : Array ObjectId :=
  match prop.sourceId with
  | some sid =>
    if prop.kind == .activatedAbility &&
        (prop.discardSource ||
          prop.activation.any (fun a =>
            a.cost.discardSource || a.cost.exileSourceFromHand || a.isFromHand || a.isFromGraveyard)) then
      #[sid]
    else #[]
  | none => #[]

/-- Whether `prop` still has activation costs remaining to be paid after a
CR 601.2h chosen-object cost step (`.crew`, `.zemoBoast`, or `CostPick`). -/
def propHasRemainingExtraCosts (g : Game) (prop : ProposedSpell)
    (remainingPicks : Array CostPick := (prop.activation.map costPicksOf).getD #[])
    (sinceIdx : Nat := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size) : Bool :=
  prop.kind != .activatedAbility ||
    prop.sourceId.isNone ||
    !remainingPicks.isEmpty ||
    prop.needsSacrificeOther ||
    prop.payLife > 0 ||
    prop.discardSource ||
    g.proposedNeedsBattlefieldSource prop sinceIdx ||
    prop.activation.any (fun a =>
      a.isFromGraveyard || a.isFromHand || a.isFromExile || a.cost.removeAnyNumberPlusOne)

def matchingCounterCount (o : GameObject) (kind? : Option CounterKind) : Nat :=
  match kind? with
  | some k => o.status.counterCount k
  | none => o.status.toCounterBag.foldl (fun acc (_, n) => acc + n) 0

/-- Walk `remIds` in order, auto-resolving any object whose remaining counter
removal is unambiguous (only one counter kind left, or all remaining counters
on that object are being removed) and pausing with `.inl` at the first
ambiguous object so the player can choose which counter kind to remove. -/
def resolveCostCounterKinds (g : Game) (remIds : Array ObjectId)
    (chosen : Array (ObjectId × CounterKind) := #[]) :
    Sum (ObjectId × Array CounterKind × Array ObjectId × Array (ObjectId × CounterKind))
        (Array (ObjectId × CounterKind)) := Id.run do
  let mut acc := chosen
  for i in [0:remIds.size] do
    let tid := remIds[i]!
    let tail := remIds.extract (i + 1) remIds.size
    let bag :=
      match g.findObject? tid with
      | some o => o.status.toCounterBag
      | none => #[]
    let remBag := bag.filterMap fun (k, n) =>
      let used := (acc.filter (fun (id, ck) => id == tid && ck == k)).size
      if n > used then some (k, n - used) else none
    let remTotal := remBag.foldl (fun s (_, n) => s + n) 0
    let remNeedOnTid := 1 + (tail.filter (· == tid)).size
    if remBag.isEmpty then
      return .inr acc
    else if remBag.size == 1 || remTotal ≤ remNeedOnTid then
      acc := acc.push (tid, remBag[0]!.1)
    else
      return .inl (tid, remBag.map Prod.fst, tail, acc)
  return .inr acc

private partial def costItemAllowsObject (g : Game) (p : PlayerId) (sourceId : Option ObjectId)
    (item : CostItem) (o : GameObject)
    (tapSource sacrificeOrExileSource discardOrExileHandSource : Bool) : Bool :=
  let perm := o.isOnBattlefield && g.controlledBy o p
  let inHand := o.owner == p && o.zone == .hand p && isDiscardableCard o
  let other := sourceId.all (o.id != ·)
  let env : EvalEnv := { controller := p, sourceId }
  match item with
  | .sacrifice _ (.filter pred) =>
    perm && !g.cantSacrificeObject p o && (!sacrificeOrExileSource || other) && EvalExpr.evalObjectPred g env (.live o) pred
  | .discard _ .hand =>
    inHand && (!discardOrExileHandSource || other)
  | .discard _ (.matching pred) =>
    inHand && (!discardOrExileHandSource || other) && EvalExpr.evalObjectPred g env (.live o) pred
  | .exile _ zones (.filter pred) _ =>
    let inZone :=
      (zones.zones.contains .graveyard && o.owner == p && o.zone == .graveyard p && isDiscardableCard o) ||
      (zones.zones.contains .hand && inHand && (!discardOrExileHandSource || other)) ||
      (zones.zones.contains .battlefield && perm && (!sacrificeOrExileSource || other))
    inZone && EvalExpr.evalObjectPred g env (.live o) pred
  | .putOnLibrary _ zones (.filter pred) _ =>
    let inZone :=
      (zones.zones.contains .graveyard && o.owner == p && o.zone == .graveyard p && isDiscardableCard o) ||
      (zones.zones.contains .hand && inHand && (!discardOrExileHandSource || other)) ||
      (zones.zones.contains .battlefield && perm && (!sacrificeOrExileSource || other))
    inZone && EvalExpr.evalObjectPred g env (.live o) pred
  | .removeCounters _ kind? .self =>
    perm && sourceId == some o.id && matchingCounterCount o kind? > 0
  | .removeCounters _ kind? (.filter pred) =>
    perm && EvalExpr.evalObjectPred g env (.live o) pred && matchingCounterCount o kind? > 0
  | .tapObjects _ pred =>
    perm && (!tapSource || other) && !o.status.tapped && EvalExpr.evalObjectPred g env (.live o) pred
  | .returnToHand _ (.filter pred) =>
    perm && (!sacrificeOrExileSource || other) && EvalExpr.evalObjectPred g env (.live o) pred
  | .or choices =>
    choices.any fun c =>
      c.items.any fun sub =>
        costItemAllowsObject g p sourceId sub o tapSource sacrificeOrExileSource discardOrExileHandSource
  | _ => false

/-- Whether `o` can pay `pick` for `p`'s ability of `sourceId`. -/
def costPickAllows (g : Game) (p : PlayerId) (sourceId : Option ObjectId) (pick : CostPick)
    (o : GameObject)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false) : Bool :=
  match pick with
  | .custom item =>
    costItemAllowsObject g p sourceId item o tapSource sacrificeOrExileSource discardOrExileHandSource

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
      let (nonMana, manaSrcs) := allowed.partition (fun o => !canTapForPlainManaFwd g p o)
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

/-- Append `CostPick.sacrificeAnotherCreatureOrArtifact` when `needsSacrificeOther`
holds so disjointness is checked across all non-mana object picks (CR 118.10 / 602.2b). -/
def costPicksWithSacrificeOther (picks : Array CostPick) (needsSacrificeOther : Bool) :
    Array CostPick :=
  if needsSacrificeOther then picks.push .sacrificeAnotherCreatureOrArtifact else picks

/-- Whether a `.tapObjects (.totalPowerAtLeast ..)` cost item excludes the
source permanent itself (`.otherThan .this`, CR 702.122a). -/
def crewExcludesSelf (c : CostSpec) : Bool :=
  c.items.any fun
    | .tapObjects (.totalPowerAtLeast _) pred =>
      match pred with
      | .all ps => ps.contains (.otherThan .this)
      | .otherThan .this => true
      | _ => false
    | _ => false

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
    | .tapSelf | .payLife _ | .removeCounters _ (some _) .self =>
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
      (g.player p).manaPool.canPay (repeatManaCost cost.mana times)
  manaOk && g.canPayResolutionNonManaCost p cost sourceId guard times


end Game
end Mtg.Engine
