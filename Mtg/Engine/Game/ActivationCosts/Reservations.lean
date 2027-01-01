import Mtg.Engine.Game.EvalExpr
import Mtg.Engine.Game.Layers.CombatQueries

/-!
# Activation-Cost Reservations & Cost-Item Predicates (`Game.ActivationCosts.Reservations`)

Pure `Game.EvalExpr`-only reservation predicates, counter-kind resolution,
`CostPick` object-matching predicates, and `CostSpec` helpers, kept below
`ManaAbilities.PlainTap` so plain-`{T}` mana queries stay strictly acyclic
with `ActivationCosts.Search`.
-/

namespace Mtg.Engine
namespace Game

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
      | .rules _ (.permanent (.tapped snap _ _)) cause _ =>
        snap.id == some sid &&
          match cause.unreplaced with
          | .costPayment .tap _ (some f) => f == fid
          | _ => false
      | _ => false

/-- Whether `sid` already paid `{Q}` for `forObject` — either by untapping or by
having a stun counter removed instead of untapping (CR 107.6 / 118.11 / 122.1d / 601.2h). -/
def sourceUntappedForCost (g : Game) (sid : ObjectId) (forObject : Option ObjectId)
    (sinceIdx : Nat := 0) : Bool :=
  match forObject with
  | none => false
  | some fid =>
    let slice := g.events.extract (min sinceIdx g.events.size) g.events.size
    slice.any fun
      | .rules _ (.permanent (.untapped snap)) cause _ =>
        snap.id == some sid &&
          match cause.unreplaced with
          | .costPayment .untap _ (some f) => f == fid
          | _ => false
      | .rules _ (.permanent (.counters (.object snap) .stun (.removed _) _)) cause _ =>
        snap.id == some sid &&
          match cause.unreplaced with
          | .costPayment .untap _ (some f) => f == fid
          | _ => false
      | _ => false

/-- Whether `sid` was already exerted to pay an exert cost for `forObject` (CR 701.43a–b). -/
def sourceExertedForCost (g : Game) (sid : ObjectId) (forObject : Option ObjectId)
    (sinceIdx : Nat := 0) : Bool :=
  match forObject with
  | none => false
  | some fid =>
    let slice := g.events.extract (min sinceIdx g.events.size) g.events.size
    slice.any fun
      | .rules _ (.permanent (.exerted snap _)) cause _ =>
        snap.id == some sid &&
          match cause.unreplaced with
          | .costPayment .exert _ (some f) => f == fid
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
    if prop.kind.isSpecialAction then true
    else if prop.kind != .activatedAbility then false
    else
      let forObj := some prop.spellId
      (prop.tapSource && !g.sourceTappedForCost sid forObj sinceIdx) ||
        (prop.untapSource && !prop.untapSourcePaid) ||
        (prop.activation.any (·.cost.exertsSelf) && !g.sourceExertedForCost sid forObj sinceIdx) ||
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
          (match a.cost.putSelfCounterOnSource? with
            | some k => !g.sourceCounterCostPaidFor sid forObj .putCounters (some k) sinceIdx
            | none => false) ||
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

/-- Permanents currently reserved to pay `{Q}` for `prop` (`untapSource` if unpaid;
CR 107.6 / 601.2g–h). -/
def proposedUntapReservedIds (g : Game) (prop : ProposedSpell)
    (sinceIdx : Nat := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size) :
    Array ObjectId :=
  let _ := (g, sinceIdx)
  match prop.sourceId with
  | some sid =>
    if prop.untapSource && !prop.untapSourcePaid then #[sid]
    else #[]
  | none => #[]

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
  let beamSac :=
    match prop.beamMeUpCreature with
    | some cid =>
      let beamCostPaid : Bool :=
        g.events.any fun e =>
          match e.change with
          | .rules (.cast (.announced obj _ _ costs)) =>
            obj == prop.spellId && costs.any (fun | .beamMeUp _ => true | _ => false)
          | _ => false
      if !beamCostPaid then #[cid] else #[]
    | none => #[]
  srcSac ++ prop.teamworkCreatures ++ sneakSac ++ beamSac ++ prop.additionalSacrificeIds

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
      a.isFromGraveyard || a.isFromHand || a.isFromExile || a.cost.removeAnyNumberPlusOne || a.cost.removeOneOrMorePlusOne)

def matchingCounterCount (o : GameObject) (kind? : Option CounterKind)
    (allowedKinds : Array CounterKind := #[]) : Nat :=
  match kind? with
  | some k => o.status.counterCount k
  | none =>
    o.status.toCounterBag.foldl (fun acc (k, n) =>
      if allowedKinds.isEmpty || allowedKinds.contains k then acc + n else acc) 0

/-- Walk `remIds` in order, auto-resolving any object whose remaining counter
removal is unambiguous (only one counter kind left, or all remaining counters
on that object are being removed) and pausing with `.inl` at the first
ambiguous object so the player can choose which counter kind to remove. -/
def resolveCostCounterKinds (g : Game) (remIds : Array ObjectId)
    (chosen : Array (ObjectId × CounterKind) := #[])
    (allowedKinds : Array CounterKind := #[]) :
    Sum (ObjectId × Array CounterKind × Array ObjectId × Array (ObjectId × CounterKind))
        (Array (ObjectId × CounterKind)) :=
  let rec go (i : Nat) (acc : Array (ObjectId × CounterKind)) :
      Sum (ObjectId × Array CounterKind × Array ObjectId × Array (ObjectId × CounterKind))
          (Array (ObjectId × CounterKind)) :=
    if hi : i < remIds.size then
      let tid := remIds[i]'hi
      let tail := remIds.extract (i + 1) remIds.size
      let bag : Array (CounterKind × Nat) :=
        match g.findObject? tid with
        | some o =>
          o.status.toCounterBag.filter fun (k, _) =>
            (allowedKinds.isEmpty || allowedKinds.contains k) && !g.cantRemoveCounterFrom o k
        | none => #[]
      let remBag := bag.filterMap fun (k, n) =>
        let used := (acc.filter (fun (id, ck) => id == tid && ck == k)).size
        if n > used then some (k, n - used) else none
      let remTotal := remBag.foldl (fun s (_, n) => s + n) 0
      let remNeedOnTid := 1 + (tail.filter (· == tid)).size
      if hpos : 0 < remBag.size then
        if remBag.size == 1 || remTotal ≤ remNeedOnTid then
          go (i + 1) (acc.push (tid, (remBag[0]'hpos).1))
        else
          .inl (tid, remBag.map Prod.fst, tail, acc)
      else
        .inr acc
    else
      .inr acc
  termination_by remIds.size - i
  go 0 chosen

def costItemAllowsObject (g : Game) (p : PlayerId) (sourceId : Option ObjectId)
    (item : CostItem) (o : GameObject)
    (tapSource sacrificeOrExileSource discardOrExileHandSource exileGraveyardSource : Bool)
    (untapSource : Bool := false) : Bool :=
  let perm := o.isOnBattlefield && g.controlledBy o p
  let inHand := o.owner == p && o.zone == .hand p && isDiscardableCard o
  let other := sourceId.all (o.id != ·)
  let trigPs : Array (TriggerPlayerRole × PlayerId) :=
    match (g.resolvingAbility.bind g.findObject?).map (·.triggerCausePlayers) with
    | some ps => (ps.map fun q => (.actor, q)) ++ (ps.map fun q => (.damagedPlayer, q))
    | none => #[]
  let env : EvalEnv := { controller := p, sourceId, triggerPlayers := trigPs }
  match item with
  | .sacrifice _ (.filter pred) =>
    perm && !g.cantSacrificeObject p o && (!sacrificeOrExileSource || other) && EvalExpr.evalObjectPred g env (.live o) pred
  | .discard _ .hand =>
    inHand && (!discardOrExileHandSource || other)
  | .discard _ (.matching pred) =>
    inHand && (!discardOrExileHandSource || other) && EvalExpr.evalObjectPred g env (.live o) pred
  | .exile _ zones (.filter pred) _ =>
    let inZone :=
      (zones.zones.contains .graveyard && o.owner == p && o.zone == .graveyard p && isDiscardableCard o &&
        (!exileGraveyardSource || other)) ||
      (zones.zones.contains .hand && inHand && (!discardOrExileHandSource || other)) ||
      (zones.zones.contains .battlefield && perm && (!sacrificeOrExileSource || other)) ||
      (zones.zones.contains .stack && o.zone == .stack && g.controlledBy o p)
    inZone && EvalExpr.evalObjectPred g env (.live o) pred
  | .putIntoGraveyard _ zones (.filter pred) =>
    let inZone :=
      (zones.zones.contains .exile && o.zone == .exile && isDiscardableCard o) ||
      (zones.zones.contains .graveyard && o.owner == p && o.zone == .graveyard p && isDiscardableCard o &&
        (!exileGraveyardSource || other)) ||
      (zones.zones.contains .hand && inHand && (!discardOrExileHandSource || other)) ||
      (zones.zones.contains .battlefield && perm && (!sacrificeOrExileSource || other))
    inZone && EvalExpr.evalObjectPred g env (.live o) pred
  | .putOnLibrary _ zones (.filter pred) _ =>
    let inZone :=
      (zones.zones.contains .graveyard && o.owner == p && o.zone == .graveyard p && isDiscardableCard o &&
        (!exileGraveyardSource || other)) ||
      (zones.zones.contains .hand && inHand && (!discardOrExileHandSource || other)) ||
      (zones.zones.contains .battlefield && perm && (!sacrificeOrExileSource || other))
    inZone && EvalExpr.evalObjectPred g env (.live o) pred
  | .removeCounters _ kind? .self _ allowedKinds =>
    let remCnt :=
      match kind? with
      | some k => if g.cantRemoveCounterFrom o k then 0 else o.status.counterCount k
      | none => o.status.toCounterBag.foldl (fun acc (k, n) =>
          if (!allowedKinds.isEmpty && !allowedKinds.contains k) || g.cantRemoveCounterFrom o k then acc else acc + n) 0
    perm && sourceId == some o.id && remCnt > 0
  | .removeCounters _ kind? (.filter pred) zones allowedKinds =>
    let remCnt :=
      match kind? with
      | some k => if g.cantRemoveCounterFrom o k then 0 else o.status.counterCount k
      | none => o.status.toCounterBag.foldl (fun acc (k, n) =>
          if (!allowedKinds.isEmpty && !allowedKinds.contains k) || g.cantRemoveCounterFrom o k then acc else acc + n) 0
    let inZone :=
      (zones.zones.contains .battlefield && perm) ||
      (zones.zones.contains .exile && o.zone == .exile && isDiscardableCard o)
    inZone && EvalExpr.evalObjectPred g env (.live o) pred && remCnt > 0
  | .tapObjects _ pred =>
    perm && (!tapSource || other) && !o.status.tapped && EvalExpr.evalObjectPred g env (.live o) pred
  | .untapObjects _ pred =>
    perm && (!untapSource || other || g.canUntapSelfTwiceForCost o) &&
      g.canUntapSelfForCost o && EvalExpr.evalObjectPred g env (.live o) pred
  | .blight amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    perm && g.isCreature o && !g.cantPutCountersOn o .minusOneMinusOne n
  | .returnToHand _ (.filter pred) =>
    perm && (!sacrificeOrExileSource || other) && EvalExpr.evalObjectPred g env (.live o) pred
  | .unattach _ pred host =>
    let hostId? : Option ObjectId :=
      match host with
      | .self => sourceId
      | .grantor => none
      | .filter hp =>
        (g.battlefield.find? fun h => EvalExpr.evalObjectPred g env (.live h) hp).map (·.id)
    let mvOk : Bool :=
      match g.proposedSpell with
      | some prop =>
        if prop.sourceId == sourceId then
          match prop.activation, g.stackEntry? prop.spellId with
          | some ab, some se =>
            let divAmt := assignedDividedDamage se
            if divAmt > 0 &&
                ab.effect.targets.slots[0]?.any (fun sl =>
                  sl.division? == some (.damage, .objectStat .manaValue .costPaidObjects)) then
              g.objectManaValue o == divAmt
            else true
          | _, _ => true
        else true
      | none => true
    perm && hostId?.isSome && o.attachedTo == hostId? &&
      EvalExpr.evalObjectPred g env (.live o) pred && mvOk
  | .forage =>
    (o.isOnBattlefield && g.controlledBy o p && !(sacrificeOrExileSource && sourceId == some o.id) &&
      !g.cantSacrificeObject p o && g.hasSubtype o .food) ||
    (o.zone == .graveyard p && !(exileGraveyardSource && sourceId == some o.id) && isDiscardableCard o)
  | .or choices =>
    choices.attach.any fun ⟨c, hc⟩ =>
      c.items.attach.any fun ⟨sub, hsub⟩ =>
        have h1 : sizeOf sub < sizeOf c.items := Array.sizeOf_lt_of_mem hsub
        have h2 : sizeOf c.items < sizeOf c := by cases c; simp; omega
        have h3 : sizeOf c < sizeOf choices := Array.sizeOf_lt_of_mem hc
        costItemAllowsObject g p sourceId sub o tapSource sacrificeOrExileSource discardOrExileHandSource exileGraveyardSource untapSource
  | _ => false
termination_by sizeOf item
decreasing_by
  simp only [CostItem.or.sizeOf_spec]
  omega

/-- Whether `o` can pay `pick` for `p`'s ability of `sourceId`. -/
def costPickAllows (g : Game) (p : PlayerId) (sourceId : Option ObjectId) (pick : CostPick)
    (o : GameObject)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false)
    (exileGraveyardSource : Bool := false)
    (untapSource : Bool := false) : Bool :=
  match pick with
  | .custom item =>
    costItemAllowsObject g p sourceId item o tapSource sacrificeOrExileSource discardOrExileHandSource exileGraveyardSource untapSource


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


end Game
end Mtg.Engine
