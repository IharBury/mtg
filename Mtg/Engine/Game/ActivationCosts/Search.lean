import Mtg.Engine.Game.ActivationCosts.Reservations
import Mtg.Engine.Game.ManaAbilities.PlainTap
import Mtg.Engine.Game.State.ZoneReducers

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
    (discardOrExileHandSource : Bool := false)
    (exileGraveyardSource : Bool := false)
    (untapSource : Bool := false) :
    Array ObjectId :=
  let hand := ((g.findPlayer? p).map (·.hand)).getD #[]
  let graveyard := ((g.findPlayer? p).map (·.graveyard)).getD #[]
  let zoneCards (ids : Array ObjectId) := ids.filterMap g.findObject?
  let needsExile :=
    match pick with
    | .custom (.putIntoGraveyard _ zones _) | .custom (.removeCounters _ _ _ zones _)
    | .custom (.exile _ zones _ _) | .custom (.putOnLibrary _ zones _ _) =>
      zones.zones.contains .exile
    | _ => false
  let needsStack :=
    match pick with
    | .custom (.exile _ zones _ _) => zones.zones.contains .stack
    | _ => false
  let pool := g.cheapestFirst (g.permanentsOf p) ++ zoneCards hand ++ zoneCards graveyard ++
    (if needsExile then g.zoneObjects .exile else #[]) ++
    (if needsStack then g.zoneObjects .stack else #[])
  let allowed := pool.filter (g.costPickAllows p sourceId pick
    (tapSource := tapSource)
    (sacrificeOrExileSource := sacrificeOrExileSource)
    (discardOrExileHandSource := discardOrExileHandSource)
    (exileGraveyardSource := exileGraveyardSource)
    (untapSource := untapSource))
  let ordered :=
    if pick.isTapPick then
      let (nonMana, manaSrcs) := allowed.partition (fun o => !g.canTapForPlainMana p o)
      nonMana ++ manaSrcs
    else allowed
  ordered.map (·.id)

/-- Structural helper for `searchCombinations`: enumerate `left`-element
combinations from `cands[start..]` extending `picked`. -/
def searchCombinationsGo {α : Type} (cands : Array ObjectId) (isDone : α → Bool)
    (onPicked : Array ObjectId → α → α)
    (start left : Nat) (picked : Array ObjectId) (acc : α) : α :=
  if isDone acc then acc
  else if hleft : left = 0 then onPicked picked acc
  else if h : start + left > cands.size then acc
  else
    have hstart : start < cands.size := by omega
    let acc1 := searchCombinationsGo cands isDone onPicked (start + 1) (left - 1)
      (picked.push (cands[start]'hstart)) acc
    if isDone acc1 then acc1
    else searchCombinationsGo cands isDone onPicked (start + 1) left picked acc1
termination_by cands.size - start

/-- Branch-and-bound fold over `k`-element combinations of `cands`, short-circuiting
as soon as `isDone acc` becomes true. -/
def searchCombinations {α : Type} (cands : Array ObjectId) (k : Nat)
    (init : α) (isDone : α → Bool)
    (onPicked : Array ObjectId → α → α) : α :=
  searchCombinationsGo cands isDone onPicked 0 k #[] init

/-- Structural helper for Collect Evidence (`CostCountSpec.totalManaValueAtLeast`):
find subsets of `cands` whose mana values sum to at least `minMv`, stopping a branch
as soon as `curSum ≥ minMv` (no redundant cards). -/
def searchMinMvSubsetsGo {α : Type} (cands : Array (ObjectId × Nat)) (minMv : Nat)
    (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (start curSum remSum : Nat) (picked : Array ObjectId) (acc : α) : α :=
  if isDone acc then acc
  else if curSum ≥ minMv then onPicked picked acc
  else if curSum + remSum < minMv then acc
  else if hstart : start < cands.size then
    let (cid, mv) := cands[start]'hstart
    let nextRem := remSum - mv
    let acc1 := searchMinMvSubsetsGo cands minMv isDone onPicked
      (start + 1) (curSum + mv) nextRem (picked.push cid) acc
    if isDone acc1 then acc1
    else searchMinMvSubsetsGo cands minMv isDone onPicked
      (start + 1) curSum nextRem picked acc1
  else acc
termination_by cands.size - start

/-- Structural helper for exact-total-MV exile (`CostCountSpec.totalManaValueExact`,
e.g. Fabrication Foundry): find subsets of `cands` whose mana values sum to exactly `targetMv`
(and non-empty when `nonEmpty := true`), emitting each valid subset once at the leaf while
exploring extensions with zero-MV candidates. -/
def searchExactMvSubsetsGo {α : Type} (cands : Array (ObjectId × Nat)) (targetMv : Nat)
    (nonEmpty : Bool) (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (start curSum remSum : Nat) (picked : Array ObjectId) (acc : α) : α :=
  if isDone acc then acc
  else if curSum > targetMv || curSum + remSum < targetMv then acc
  else if hstart : start < cands.size then
    let (cid, mv) := cands[start]'hstart
    let nextRem := remSum - mv
    if curSum == targetMv && mv == 0 then
      let acc1 := searchExactMvSubsetsGo cands targetMv nonEmpty isDone onPicked
        (start + 1) curSum nextRem picked acc
      if isDone acc1 then acc1
      else searchExactMvSubsetsGo cands targetMv nonEmpty isDone onPicked
        (start + 1) curSum nextRem (picked.push cid) acc1
    else
      let acc1 :=
        if curSum + mv ≤ targetMv then
          searchExactMvSubsetsGo cands targetMv nonEmpty isDone onPicked
            (start + 1) (curSum + mv) nextRem (picked.push cid) acc
        else acc
      if isDone acc1 then acc1
      else searchExactMvSubsetsGo cands targetMv nonEmpty isDone onPicked
        (start + 1) curSum nextRem picked acc1
  else if curSum == targetMv && (!nonEmpty || !picked.isEmpty) then
    onPicked picked acc
  else acc
termination_by cands.size - start

/-- Structural helper for distinct-slot matching (`CostCountSpec.oneOfEach`, e.g. Throne of the
Grim Captain ruling 12715): pick one distinct candidate from `slotCands[slot]` for each slot `0..slotCands.size-1`. -/
def searchOneOfEachSubsetsGo {α : Type} (slotCands : Array (Array ObjectId))
    (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (slot : Nat) (picked : Array ObjectId) (acc : α) : α :=
  if isDone acc then acc
  else if hslot : slot < slotCands.size then
    (slotCands[slot]'hslot).foldl (fun curAcc cid =>
      if isDone curAcc || picked.contains cid then curAcc
      else searchOneOfEachSubsetsGo slotCands isDone onPicked (slot + 1) (picked.push cid) curAcc) acc
  else onPicked picked acc
termination_by slotCands.size - slot

/-- Whether `ids` can be bijectively matched to `preds` with distinct objects (CR 702.167a /
Throne of the Grim Captain ruling 12715: one Changeling cannot satisfy more than one slot). -/
def matchesOneOfEachPreds (g : Game) (env : EvalEnv) (preds : Array ObjectPred)
    (ids : Array ObjectId) : Bool :=
  if ids.size != preds.size then false
  else
    let slotCands : Array (Array ObjectId) := preds.map fun pred =>
      ids.filter fun cid =>
        (g.findObject? cid).any fun o => EvalExpr.evalObjectPred g env (.live o) pred
    searchOneOfEachSubsetsGo slotCands id (fun _ _ => true) 0 #[] false

/-- Structural helper for distinct-card-types exile (`CostCountSpec.distinctCardTypesAtLeast`):
find subsets of `cands` whose combined card types reach at least `minTypes`, branching only
on candidates that contribute at least one new card type. -/
def searchMinTypesSubsetsGo {α : Type} (cands : Array (ObjectId × Array CardType)) (minTypes : Nat)
    (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (start : Nat) (seen : Array CardType) (picked : Array ObjectId) (acc : α) : α :=
  if isDone acc then acc
  else if seen.size ≥ minTypes then onPicked picked acc
  else if hstart : start < cands.size then
    let (cid, tys) := cands[start]'hstart
    let newTys := tys.filter (!seen.contains ·)
    if newTys.isEmpty then
      searchMinTypesSubsetsGo cands minTypes isDone onPicked (start + 1) seen picked acc
    else
      let acc1 := searchMinTypesSubsetsGo cands minTypes isDone onPicked
        (start + 1) (seen ++ newTys) (picked.push cid) acc
      if isDone acc1 then acc1
      else searchMinTypesSubsetsGo cands minTypes isDone onPicked (start + 1) seen picked acc1
  else acc
termination_by cands.size - start

/-- Structural helper for distinct-names cost picks (`CostCountSpec.countDistinctNames`):
enumerate `left`-element subsets of `cands` with pairwise different non-empty names (CR 201.2a). -/
def searchDistinctNameSubsetsGo {α : Type} (cands : Array (ObjectId × String))
    (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (start left : Nat) (seenNames : Array String) (picked : Array ObjectId) (acc : α) : α :=
  if isDone acc then acc
  else if hleft : left = 0 then onPicked picked acc
  else if h : start + left > cands.size then acc
  else
    have hstart : start < cands.size := by omega
    let (cid, nm) := cands[start]'hstart
    if nm.isEmpty || seenNames.contains nm then
      searchDistinctNameSubsetsGo cands isDone onPicked (start + 1) left seenNames picked acc
    else
      let acc1 := searchDistinctNameSubsetsGo cands isDone onPicked (start + 1) (left - 1)
        (seenNames.push nm) (picked.push cid) acc
      if isDone acc1 then acc1
      else searchDistinctNameSubsetsGo cands isDone onPicked (start + 1) left seenNames picked acc1
termination_by cands.size - start

/-- Structural helper for shared-card-type cost picks (`CostCountSpec.countSharingCardType`):
enumerate `left`-element subsets of `cands` all sharing at least one common `CardType` (`commonTys`). -/
def searchSharedCardTypeSubsetsGo {α : Type} (cands : Array (ObjectId × Array CardType))
    (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (start left : Nat) (commonTys? : Option (Array CardType)) (picked : Array ObjectId) (acc : α) : α :=
  if isDone acc then acc
  else if hleft : left = 0 then onPicked picked acc
  else if h : start + left > cands.size then acc
  else
    have hstart : start < cands.size := by omega
    let (cid, tys) := cands[start]'hstart
    let nextCommon :=
      match commonTys? with
      | none => tys
      | some cur => cur.filter (tys.contains ·)
    let acc1 :=
      if nextCommon.isEmpty then acc
      else searchSharedCardTypeSubsetsGo cands isDone onPicked (start + 1) (left - 1)
        (some nextCommon) (picked.push cid) acc
    if isDone acc1 then acc1
    else searchSharedCardTypeSubsetsGo cands isDone onPicked (start + 1) left commonTys? picked acc1
termination_by cands.size - start

/-- Structural helper for shared-creature-type cost picks (`CostCountSpec.countSharingCreatureType`):
enumerate `left`-element subsets of `cands` all sharing at least one common creature subtype. -/
def searchSharedCreatureTypeSubsetsGo {α : Type} (cands : Array (ObjectId × Array CardSubtype))
    (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (start left : Nat) (commonSubs? : Option (Array CardSubtype)) (picked : Array ObjectId) (acc : α) : α :=
  if isDone acc then acc
  else if hleft : left = 0 then onPicked picked acc
  else if h : start + left > cands.size then acc
  else
    have hstart : start < cands.size := by omega
    let (cid, subs) := cands[start]'hstart
    let nextCommon :=
      match commonSubs? with
      | none => subs
      | some cur => cur.filter (subs.contains ·)
    let acc1 :=
      if nextCommon.isEmpty then acc
      else searchSharedCreatureTypeSubsetsGo cands isDone onPicked (start + 1) (left - 1)
        (some nextCommon) (picked.push cid) acc
    if isDone acc1 then acc1
    else searchSharedCreatureTypeSubsetsGo cands isDone onPicked (start + 1) left commonSubs? picked acc1
termination_by cands.size - start

/-- Configuration for unified disjoint `CostPick` backtracking (`Game.searchDisjointPicks`). -/
structure CostPickSearchCfg where
  sourceId : Option ObjectId := none
  tapSource : Bool := false
  untapSource : Bool := false
  sacrificeOrExileSource : Bool := false
  discardOrExileHandSource : Bool := false
  exileGraveyardSource : Bool := false
  used : Array ObjectId := #[]
  preTappedIds : Array ObjectId := #[]
  bfSacReservedIds : Array ObjectId := #[]
  nonBfReservedIds : Array ObjectId := #[]
  /-- When true, once no remaining pick is a tap pick, short-circuit via
  `searchDisjointPicks` existence instead of enumerating non-tap combinations. -/
  stopWhenNoRemainingTapPicks : Bool := false
deriving Inhabited

/-- Filtered candidate array for `picks[idx]` during disjoint `CostPick` search. -/
def costPickStepCands (g : Game) (p : PlayerId) (picks : Array CostPick)
    (cfg : CostPickSearchCfg) (idx : Nat) (hidx : idx < picks.size)
    (used tappedIds : Array ObjectId) : Array ObjectId :=
  let pick := picks[idx]'hidx
  let isTapPick := pick.isTapPick
  let isBfSacPick := pick.isBfSacRemoval
  let isNonBfPick := pick.isNonBfRemoval
  let laterSacAttachedEquip :=
    isBfSacPick && (picks.extract (idx + 1) picks.size).any CostPick.isSacrificeEquipmentAttachedToSource
  let baseCands :=
    (g.costPickCandidates p cfg.sourceId pick
      (tapSource := cfg.tapSource)
      (sacrificeOrExileSource := cfg.sacrificeOrExileSource || laterSacAttachedEquip)
      (discardOrExileHandSource := cfg.discardOrExileHandSource)
      (exileGraveyardSource := cfg.exileGraveyardSource)
      (untapSource := cfg.untapSource)).filter fun cid =>
        !used.contains cid &&
          !(isTapPick && (cfg.preTappedIds.contains cid || tappedIds.contains cid)) &&
          !(isBfSacPick && cfg.bfSacReservedIds.contains cid &&
            (g.findObject? cid).any (·.isOnBattlefield)) &&
          !(isNonBfPick && cfg.nonBfReservedIds.contains cid &&
            (g.findObject? cid).any (!·.isOnBattlefield))
  match pick with
  | .custom (.removeCounters _ kind? _ _ allowedKinds) =>
    baseCands.foldl (fun acc cid =>
      match g.findObject? cid with
      | some o => acc ++ Array.replicate (matchingCounterCount o kind? allowedKinds) cid
      | none => acc) #[]
  | _ => baseCands

/-- Total disjoint `CostPick` backtracking driver without tap-pick early exit
(`termination_by picks.size - idx`). -/
def searchDisjointPicksNoStop {α : Type} (g : Game) (p : PlayerId)
    (picks : Array CostPick) (cfg : CostPickSearchCfg)
    (isDone : α → Bool)
    (onComplete : Array ObjectId → Array ObjectId → Array ObjectId → α → α)
    (canContinue : Array ObjectId → α → Bool)
    (idx : Nat) (used tappedIds removedIds firstSlice : Array ObjectId) (acc : α) : α :=
  if isDone acc || !canContinue tappedIds acc then acc
  else if hidx : idx < picks.size then
    let pick := picks[idx]'hidx
    let isTapPick := pick.isTapPick
    let isBfSacPick := pick.isBfSacRemoval
    let isNonBfPick := pick.isNonBfRemoval
    let cands := costPickStepCands g p picks cfg idx hidx used tappedIds
    match pick with
    | .custom .forage =>
      let foodCands := cands.filter (fun cid => (g.findObject? cid).any (·.isOnBattlefield))
      let gyCands := cands.filter (fun cid => (g.findObject? cid).any (!·.isOnBattlefield))
      let stepPicked (picked : Array ObjectId) (curAcc : α) : α :=
        let nextFirst := if idx == 0 then picked else firstSlice
        searchDisjointPicksNoStop g p picks cfg isDone onComplete canContinue
          (idx + 1) (used ++ picked) tappedIds (removedIds ++ picked) nextFirst curAcc
      let acc1 :=
        if foodCands.size ≥ 1 then searchCombinations foodCands 1 acc isDone stepPicked
        else acc
      if isDone acc1 || gyCands.size < 3 then acc1
      else searchCombinations gyCands 3 acc1 isDone stepPicked
    | _ =>
      if let some minMv := pick.collectEvidenceMinMv? then
        let weighted := cands.reverse.map fun cid =>
          (cid, (g.findObject? cid).map g.objectManaValue |>.getD 0)
        let totalMv := weighted.foldl (fun s (_, mv) => s + mv) 0
        if totalMv < minMv then acc
        else
          searchMinMvSubsetsGo weighted minMv isDone (fun picked curAcc =>
            let nextFirst := if idx == 0 then picked else firstSlice
            let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
            searchDisjointPicksNoStop g p picks cfg isDone onComplete canContinue
              (idx + 1) (used ++ picked) tappedIds nextRem nextFirst curAcc)
            0 0 totalMv #[] acc
      else if let some (targetMv, nonEmpty) := pick.exactTotalMv? then
        let weighted := cands.reverse.map fun cid =>
          (cid, (g.findObject? cid).map g.objectManaValue |>.getD 0)
        let totalMv := weighted.foldl (fun s (_, mv) => s + mv) 0
        if totalMv < targetMv || (nonEmpty && cands.isEmpty) then acc
        else
          searchExactMvSubsetsGo weighted targetMv nonEmpty isDone (fun picked curAcc =>
            let nextFirst := if idx == 0 then picked else firstSlice
            let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
            searchDisjointPicksNoStop g p picks cfg isDone onComplete canContinue
              (idx + 1) (used ++ picked) tappedIds nextRem nextFirst curAcc)
            0 0 totalMv #[] acc
      else if let some preds := pick.oneOfEachPreds? then
        let envS : EvalEnv := { controller := p, sourceId := cfg.sourceId }
        let slotCands : Array (Array ObjectId) := preds.map fun pred =>
          cands.filter fun cid => (g.findObject? cid).any fun o => EvalExpr.evalObjectPred g envS (.live o) pred
        if slotCands.any Array.isEmpty then acc
        else
          searchOneOfEachSubsetsGo slotCands isDone (fun picked curAcc =>
            let nextFirst := if idx == 0 then picked else firstSlice
            let nextTap := if isTapPick then tappedIds ++ picked else tappedIds
            let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
            searchDisjointPicksNoStop g p picks cfg isDone onComplete canContinue
              (idx + 1) (used ++ picked) nextTap nextRem nextFirst curAcc)
            0 #[] acc
      else if let some minTypes := pick.distinctCardTypesMin? then
        let typed := cands.map fun cid =>
          (cid, (g.findObject? cid).map g.types |>.getD #[])
        let unionTys := typed.foldl (fun accTys (_, ts) =>
          ts.foldl (fun a t => if a.contains t then a else a.push t) accTys) #[]
        if unionTys.size < minTypes then acc
        else
          searchMinTypesSubsetsGo typed minTypes isDone (fun picked curAcc =>
            let nextFirst := if idx == 0 then picked else firstSlice
            let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
            searchDisjointPicksNoStop g p picks cfg isDone onComplete canContinue
              (idx + 1) (used ++ picked) tappedIds nextRem nextFirst curAcc)
            0 #[] #[] acc
      else if pick.requiresDistinctNames then
        let named := cands.map fun cid => (cid, (g.findObject? cid).map g.name |>.getD "")
        let distinctNames := named.foldl (fun accN (_, nm) =>
          if nm.isEmpty || accN.contains nm then accN else accN.push nm) #[]
        if distinctNames.size < pick.count then acc
        else
          searchDistinctNameSubsetsGo named isDone (fun picked curAcc =>
            let nextFirst := if idx == 0 then picked else firstSlice
            let nextTap := if isTapPick then tappedIds ++ picked else tappedIds
            let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
            searchDisjointPicksNoStop g p picks cfg isDone onComplete canContinue
              (idx + 1) (used ++ picked) nextTap nextRem nextFirst curAcc)
            0 pick.count #[] #[] acc
      else if pick.requiresSharedCardType then
        let typed := cands.map fun cid => (cid, (g.findObject? cid).map g.types |>.getD #[])
        if typed.size < pick.count then acc
        else
          searchSharedCardTypeSubsetsGo typed isDone (fun picked curAcc =>
            let nextFirst := if idx == 0 then picked else firstSlice
            let nextTap := if isTapPick then tappedIds ++ picked else tappedIds
            let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
            searchDisjointPicksNoStop g p picks cfg isDone onComplete canContinue
              (idx + 1) (used ++ picked) nextTap nextRem nextFirst curAcc)
            0 pick.count none #[] acc
      else if pick.requiresSharedCreatureType then
        let typed := cands.map fun cid =>
          (cid, ((g.findObject? cid).map g.subtypes |>.getD #[]).filter CardSubtype.isCreatureType)
        if typed.size < pick.count then acc
        else
          searchSharedCreatureTypeSubsetsGo typed isDone (fun picked curAcc =>
            let nextFirst := if idx == 0 then picked else firstSlice
            let nextTap := if isTapPick then tappedIds ++ picked else tappedIds
            let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
            searchDisjointPicksNoStop g p picks cfg isDone onComplete canContinue
              (idx + 1) (used ++ picked) nextTap nextRem nextFirst curAcc)
            0 pick.count none #[] acc
      else if cands.size < pick.count then acc
      else
        searchCombinations cands pick.count acc isDone fun picked curAcc =>
          let nextFirst := if idx == 0 then picked else firstSlice
          let nextTap := if isTapPick then tappedIds ++ picked else tappedIds
          let nextRem :=
            if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
          searchDisjointPicksNoStop g p picks cfg isDone onComplete canContinue
            (idx + 1) (used ++ picked) nextTap nextRem nextFirst curAcc
  else
    onComplete firstSlice tappedIds removedIds acc
termination_by picks.size - idx

/-- Total disjoint `CostPick` backtracking driver supporting
`cfg.stopWhenNoRemainingTapPicks` (`termination_by picks.size - idx`). -/
def searchDisjointPicksGo {α : Type} (g : Game) (p : PlayerId)
    (picks : Array CostPick) (cfg : CostPickSearchCfg)
    (isDone : α → Bool)
    (onComplete : Array ObjectId → Array ObjectId → Array ObjectId → α → α)
    (canContinue : Array ObjectId → α → Bool)
    (idx : Nat) (used tappedIds removedIds firstSlice : Array ObjectId) (acc : α) : α :=
  if isDone acc || !canContinue tappedIds acc then acc
  else if hidx : idx < picks.size then
    if cfg.stopWhenNoRemainingTapPicks &&
        !(picks.extract idx picks.size).any CostPick.isTapPick then
      let remOk :=
        searchDisjointPicksNoStop g p (picks.extract idx picks.size)
          { cfg with
            used
            preTappedIds := cfg.preTappedIds ++ tappedIds
            stopWhenNoRemainingTapPicks := false }
          id (fun _ _ _ _ => true) (fun _ _ => true)
          0 used #[] #[] #[] false
      if remOk then onComplete firstSlice tappedIds removedIds acc else acc
    else
      let pick := picks[idx]'hidx
      let isTapPick := pick.isTapPick
      let isBfSacPick := pick.isBfSacRemoval
      let isNonBfPick := pick.isNonBfRemoval
      let cands := costPickStepCands g p picks cfg idx hidx used tappedIds
      match pick with
      | .custom .forage =>
        let foodCands := cands.filter (fun cid => (g.findObject? cid).any (·.isOnBattlefield))
        let gyCands := cands.filter (fun cid => (g.findObject? cid).any (!·.isOnBattlefield))
        let stepPicked (picked : Array ObjectId) (curAcc : α) : α :=
          let nextFirst := if idx == 0 then picked else firstSlice
          searchDisjointPicksGo g p picks cfg isDone onComplete canContinue
            (idx + 1) (used ++ picked) tappedIds (removedIds ++ picked) nextFirst curAcc
        let acc1 :=
          if foodCands.size ≥ 1 then searchCombinations foodCands 1 acc isDone stepPicked
          else acc
        if isDone acc1 || gyCands.size < 3 then acc1
        else searchCombinations gyCands 3 acc1 isDone stepPicked
      | _ =>
        if let some minMv := pick.collectEvidenceMinMv? then
          let weighted := cands.reverse.map fun cid =>
            (cid, (g.findObject? cid).map g.objectManaValue |>.getD 0)
          let totalMv := weighted.foldl (fun s (_, mv) => s + mv) 0
          if totalMv < minMv then acc
          else
            searchMinMvSubsetsGo weighted minMv isDone (fun picked curAcc =>
              let nextFirst := if idx == 0 then picked else firstSlice
              let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
              searchDisjointPicksGo g p picks cfg isDone onComplete canContinue
                (idx + 1) (used ++ picked) tappedIds nextRem nextFirst curAcc)
              0 0 totalMv #[] acc
        else if let some (targetMv, nonEmpty) := pick.exactTotalMv? then
          let weighted := cands.reverse.map fun cid =>
            (cid, (g.findObject? cid).map g.objectManaValue |>.getD 0)
          let totalMv := weighted.foldl (fun s (_, mv) => s + mv) 0
          if totalMv < targetMv || (nonEmpty && cands.isEmpty) then acc
          else
            searchExactMvSubsetsGo weighted targetMv nonEmpty isDone (fun picked curAcc =>
              let nextFirst := if idx == 0 then picked else firstSlice
              let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
              searchDisjointPicksGo g p picks cfg isDone onComplete canContinue
                (idx + 1) (used ++ picked) tappedIds nextRem nextFirst curAcc)
              0 0 totalMv #[] acc
        else if let some preds := pick.oneOfEachPreds? then
          let envS : EvalEnv := { controller := p, sourceId := cfg.sourceId }
          let slotCands : Array (Array ObjectId) := preds.map fun pred =>
            cands.filter fun cid => (g.findObject? cid).any fun o => EvalExpr.evalObjectPred g envS (.live o) pred
          if slotCands.any Array.isEmpty then acc
          else
            searchOneOfEachSubsetsGo slotCands isDone (fun picked curAcc =>
              let nextFirst := if idx == 0 then picked else firstSlice
              let nextTap := if isTapPick then tappedIds ++ picked else tappedIds
              let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
              searchDisjointPicksGo g p picks cfg isDone onComplete canContinue
                (idx + 1) (used ++ picked) nextTap nextRem nextFirst curAcc)
              0 #[] acc
        else if let some minTypes := pick.distinctCardTypesMin? then
          let typed := cands.map fun cid =>
            (cid, (g.findObject? cid).map g.types |>.getD #[])
          let unionTys := typed.foldl (fun accTys (_, ts) =>
            ts.foldl (fun a t => if a.contains t then a else a.push t) accTys) #[]
          if unionTys.size < minTypes then acc
          else
            searchMinTypesSubsetsGo typed minTypes isDone (fun picked curAcc =>
              let nextFirst := if idx == 0 then picked else firstSlice
              let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
              searchDisjointPicksGo g p picks cfg isDone onComplete canContinue
                (idx + 1) (used ++ picked) tappedIds nextRem nextFirst curAcc)
              0 #[] #[] acc
        else if pick.requiresDistinctNames then
          let named := cands.map fun cid => (cid, (g.findObject? cid).map g.name |>.getD "")
          let distinctNames := named.foldl (fun accN (_, nm) =>
            if nm.isEmpty || accN.contains nm then accN else accN.push nm) #[]
          if distinctNames.size < pick.count then acc
          else
            searchDistinctNameSubsetsGo named isDone (fun picked curAcc =>
              let nextFirst := if idx == 0 then picked else firstSlice
              let nextTap := if isTapPick then tappedIds ++ picked else tappedIds
              let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
              searchDisjointPicksGo g p picks cfg isDone onComplete canContinue
                (idx + 1) (used ++ picked) nextTap nextRem nextFirst curAcc)
              0 pick.count #[] #[] acc
        else if pick.requiresSharedCardType then
          let typed := cands.map fun cid => (cid, (g.findObject? cid).map g.types |>.getD #[])
          if typed.size < pick.count then acc
          else
            searchSharedCardTypeSubsetsGo typed isDone (fun picked curAcc =>
              let nextFirst := if idx == 0 then picked else firstSlice
              let nextTap := if isTapPick then tappedIds ++ picked else tappedIds
              let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
              searchDisjointPicksGo g p picks cfg isDone onComplete canContinue
                (idx + 1) (used ++ picked) nextTap nextRem nextFirst curAcc)
              0 pick.count none #[] acc
        else if pick.requiresSharedCreatureType then
          let typed := cands.map fun cid =>
            (cid, ((g.findObject? cid).map g.subtypes |>.getD #[]).filter CardSubtype.isCreatureType)
          if typed.size < pick.count then acc
          else
            searchSharedCreatureTypeSubsetsGo typed isDone (fun picked curAcc =>
              let nextFirst := if idx == 0 then picked else firstSlice
              let nextTap := if isTapPick then tappedIds ++ picked else tappedIds
              let nextRem := if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
              searchDisjointPicksGo g p picks cfg isDone onComplete canContinue
                (idx + 1) (used ++ picked) nextTap nextRem nextFirst curAcc)
              0 pick.count none #[] acc
        else if cands.size < pick.count then acc
        else
          searchCombinations cands pick.count acc isDone fun picked curAcc =>
            let nextFirst := if idx == 0 then picked else firstSlice
            let nextTap := if isTapPick then tappedIds ++ picked else tappedIds
            let nextRem :=
              if isBfSacPick || isNonBfPick then removedIds ++ picked else removedIds
            searchDisjointPicksGo g p picks cfg isDone onComplete canContinue
              (idx + 1) (used ++ picked) nextTap nextRem nextFirst curAcc
  else
    onComplete firstSlice tappedIds removedIds acc
termination_by picks.size - idx

/-- Unified branch-and-bound disjoint `CostPick` assignment solver shared by
`ActivationCosts`, `LandsAndMana`, and `Agent` (CR 118.10 / 602.2b). Honors
`CostPick.isTapPick`, `CostPick.isBfSacRemoval`, `CostPick.isNonBfRemoval`, and
`.removeCounters` counter multiplicity. Calls `onComplete firstSlice tappedIds removedIds acc`
for each valid full assignment until `isDone acc` holds. -/
def searchDisjointPicks {α : Type} (g : Game) (p : PlayerId)
    (picks : Array CostPick) (cfg : CostPickSearchCfg)
    (init : α) (isDone : α → Bool)
    (onComplete : Array ObjectId → Array ObjectId → Array ObjectId → α → α)
    (canContinue : Array ObjectId → α → Bool := fun _ _ => true) : α :=
  searchDisjointPicksGo g p picks cfg isDone onComplete canContinue 0 cfg.used #[] #[] #[] init

/-- First valid candidate slice for `picks[0]` (in `cheapestFirst` order) that
leaves the remaining `picks` payable with distinct objects (CR 602.2b / 118.10). -/
def firstPayableCostPickSlice? (g : Game) (p : PlayerId) (sourceId : Option ObjectId)
    (picks : Array CostPick)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false)
    (exileGraveyardSource : Bool := false)
    (used : Array ObjectId := #[])
    (preTappedIds : Array ObjectId := #[])
    (sacReservedIds : Array ObjectId := #[])
    (nonBfReservedIds : Array ObjectId := #[])
    (untapSource : Bool := false) : Option (Array ObjectId) :=
  if picks.isEmpty then none
  else
    g.searchDisjointPicks p picks
      { sourceId, tapSource, untapSource, sacrificeOrExileSource, discardOrExileHandSource, exileGraveyardSource,
        used, preTappedIds, bfSacReservedIds := sacReservedIds, nonBfReservedIds }
      none Option.isSome (fun firstSlice _ _ _ => some firstSlice)

/-- Whether every pick can be paid by different objects, accounting for whether
`sourceId` itself is separately tapped, untapped, sacrificed/exiled, discarded/exiled
from hand, or exiled from a graveyard (CR 602.2b / 118.3 / 118.10). -/
def costPicksPayable (g : Game) (p : PlayerId) (sourceId : Option ObjectId) (picks : Array CostPick)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false)
    (exileGraveyardSource : Bool := false)
    (used : Array ObjectId := #[])
    (preTappedIds : Array ObjectId := #[])
    (sacReservedIds : Array ObjectId := #[])
    (nonBfReservedIds : Array ObjectId := #[])
    (untapSource : Bool := false) :
    Bool :=
  if picks.isEmpty then true
  else
    g.searchDisjointPicks p picks
      { sourceId, tapSource, untapSource, sacrificeOrExileSource, discardOrExileHandSource, exileGraveyardSource,
        used, preTappedIds, bfSacReservedIds := sacReservedIds, nonBfReservedIds }
      false id (fun _ _ _ _ => true)

private def crewSuffixPowersGo (powers : Array Nat) :
    (i : Nat) → i ≤ powers.size → (out : Array Nat) → out.size = powers.size + 1 → Array Nat
  | 0, _, out, _ => out
  | k + 1, hk, out, hout =>
    have hkP : k < powers.size := by omega
    have hkOut : k < out.size := by omega
    have hk1Out : k + 1 < out.size := by omega
    let out' := out.set k (out[k + 1]'hk1Out + powers[k]'hkP) hkOut
    crewSuffixPowersGo powers k (by omega) out' (by simp [out', hout])

private theorem crewSuffixPowersGo_size (powers : Array Nat) (i : Nat) (hi : i ≤ powers.size)
    (out : Array Nat) (hout : out.size = powers.size + 1) :
    (crewSuffixPowersGo powers i hi out hout).size = powers.size + 1 := by
  induction i generalizing out with
  | zero => exact hout
  | succ k ih => exact ih (by omega) _ (by simp [hout])

private def searchCrewSelectionsGo {α : Type} (cands : Array GameObject)
    (powers : Array Nat) (hpowSz : powers.size = cands.size)
    (sufPow : Array Nat) (hsufSz : sufPow.size = powers.size + 1)
    (crewN : Nat) (isDone : α → Bool) (onCrew : Array ObjectId → α → α)
    (canContinue : Array ObjectId → α → Bool)
    (idx : Nat) (curPow : Nat) (picked : Array ObjectId) (acc : α) : α :=
  if isDone acc || !canContinue picked acc then acc
  else if curPow ≥ crewN then onCrew picked acc
  else if h : idx < cands.size then
    have hSufIdx : idx < sufPow.size := by omega
    if curPow + sufPow[idx]'hSufIdx < crewN then acc
    else
      have hPowIdx : idx < powers.size := by omega
      let pwr := powers[idx]'hPowIdx
      if pwr == 0 then
        searchCrewSelectionsGo cands powers hpowSz sufPow hsufSz crewN isDone onCrew canContinue
          (idx + 1) curPow picked acc
      else
        let acc1 := searchCrewSelectionsGo cands powers hpowSz sufPow hsufSz crewN isDone onCrew canContinue
          (idx + 1) (curPow + pwr) (picked.push (cands[idx]'h).id) acc
        if isDone acc1 then acc1
        else searchCrewSelectionsGo cands powers hpowSz sufPow hsufSz crewN isDone onCrew canContinue
          (idx + 1) curPow picked acc1
  else acc
termination_by cands.size - idx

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
    let sufPow := crewSuffixPowersGo powers powers.size (Nat.le_refl _)
      (Array.replicate (powers.size + 1) 0) (by simp)
    searchCrewSelectionsGo cands powers (Array.size_map ..) sufPow
      (crewSuffixPowersGo_size powers powers.size (Nat.le_refl _) _ (by simp))
      crewN isDone onCrew canContinue 0 0 #[] init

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
    (excludeSelf : Bool := true)
    (untapSource : Bool := false) : Option (Array ObjectId) :=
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
            (untapSource := untapSource)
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
    | .tapSelf | .untapSelf | .exertSelf | .payLife _ | .payPlayerCounters (.count _) _
      | .removeCounters _ (some _) .self _ _ | .putCounters _ _ .self | .putCounters _ _ .payer
      | .havePlayerDraw _ _ | .haveSourceDealDamage _ | .mill _
      | .returnToHand (.count (.const 1)) .self =>
      direct := direct.push item
    | .exile (.count (.const 1)) zones .self _ =>
      if zones.zones.contains .graveyard then direct := direct.push item
      else return none
    | .exile (.count (.const 1)) zones (.filter (.sameAs .triggerSubject)) _ =>
      if zones.zones.contains .graveyard then direct := direct.push item
      else return none
    | _ =>
      match optionalCostPickOfItem? item with
      | some pick => picks := picks.push pick
      | none => return none
  return some (direct, picks)

/-- Build an `EvalEnv` for evaluating dynamic resolution-cost quantities (e.g.
"remove that many reprieve counters" referencing a trigger subject's mana value),
preserving the active interpreter's trigger subject, LKI snapshot, targets, and
bindings when resolving an ability or spell. -/
def resolutionCostEvalEnv (g : Game) (p : PlayerId) (sourceId : Option ObjectId) : EvalEnv :=
  match g.topInterp? with
  | some st =>
    let base := EvalEnv.ofInterpCtx g st.ctx
    { base with
      controller := p
      sourceId := sourceId <|> base.sourceId
      triggerSubjectSnapshot :=
        base.triggerSubjectSnapshot.orElse fun _ => base.triggerSubjectId.bind g.lastKnownBefore? }
  | none => { controller := p, sourceId }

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
      let approaches := (((g.findPlayer? p).map (·.graveyard)).getD #[]).filter fun id =>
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
        let mut tapSelfCount : Nat := 0
        let mut untapSelfCount : Nat := 0
        let mut returnSelfCount : Nat := 0
        let mut exileGySelfCount : Nat := 0
        let mut gySelfObj? : Option GameObject := none
        let mut millNeed : Nat := 0
        let mut remNeeds : Array (CounterKind × Nat) := #[]
        let mut playerCtrNeeds : Array (CounterKind × Nat) := #[]
        for item in direct do
          match item with
          | .tapSelf =>
            tapSelfCount := tapSelfCount + times
            if tapSelfCount > 1 then return false
            let ok := ((guard.untappedSource? <|> sourceId).bind g.findObject?).any
              (fun o => o.isOnBattlefield && !o.status.tapped)
            if !ok then return false
          | .untapSelf =>
            untapSelfCount := untapSelfCount + times
            if untapSelfCount > 1 then return false
            let ok := (sourceId.bind g.findObject?).any g.canUntapSelfForCost
            if !ok then return false
          | .exertSelf =>
            let ok := g.stillInGame p &&
              (sourceId.bind g.findObject?).any (·.isOnBattlefield)
            if !ok then return false
          | .payLife amtExpr =>
            let v := EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) amtExpr
            if v < 0 then return false
            lifeNeed := lifeNeed + v.toNat * times
          | .payPlayerCounters (.count amtExpr) ck =>
            let v := EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) amtExpr
            if v < 0 then return false
            let n := v.toNat * times
            playerCtrNeeds := match playerCtrNeeds.findIdx? (fun (k, _) => k == ck) with
              | some i => playerCtrNeeds.modify i (fun (k, cur) => (k, cur + n))
              | none => playerCtrNeeds.push (ck, n)
          | .removeCounters cnt (some ck) .self _ _ =>
            let n : Nat :=
              (match cnt with
               | .count v => max 1 (EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) v).toNat
               | _ => 1) * times
            remNeeds := match remNeeds.findIdx? (fun (k, _) => k == ck) with
              | some i => remNeeds.modify i (fun (k, cur) => (k, cur + n))
              | none => remNeeds.push (ck, n)
          | .putCounters amtExpr ck .self =>
            let n := (EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) amtExpr).toNat * times
            let ok := (sourceId.bind g.findObject?).any fun o =>
              o.isOnBattlefield && (n == 0 || !g.cantPutCountersOn o ck n)
            if !ok then return false
          | .putCounters _ _ .payer =>
            if !g.stillInGame p then return false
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
          | .haveSourceDealDamage _ =>
            pure ()
          | .mill amtExpr =>
            -- CR 118.12 / 701.13b: milling N cards as an optional resolution cost requires ≥ N cards in library.
            millNeed := millNeed + (EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) amtExpr).toNat * times
          | .exile (.count (.const 1)) zones .self _ =>
            if !zones.zones.contains .graveyard then return false
            exileGySelfCount := exileGySelfCount + times
            if exileGySelfCount > 1 then return false
            gySelfObj? := sourceId.bind fun sid =>
              g.followMovedToZone? sid (· == .graveyard p)
            if gySelfObj?.isNone then return false
          | .exile (.count (.const 1)) zones (.filter (.sameAs .triggerSubject)) _ =>
            if !zones.zones.contains .graveyard then return false
            exileGySelfCount := exileGySelfCount + times
            if exileGySelfCount > 1 then return false
            let subjId? :=
              (g.topInterp?.bind (·.ctx.triggerSubjectId)) <|>
                ((g.resolvingAbility.bind g.findObject?).bind (·.triggerCauseId))
            let gySubj? := subjId?.bind fun sid =>
              g.followMovedToZone? sid (fun | .graveyard _ => true | _ => false)
            if !gySubj?.any (fun o => !o.printed.isToken) then return false
          | .returnToHand (.count (.const 1)) .self =>
            returnSelfCount := returnSelfCount + times
            if returnSelfCount > 1 then return false
            let ok := (sourceId.bind g.findObject?).any fun o =>
              o.isOnBattlefield && g.controllerOf o == some p
            if !ok then return false
          | _ => return false
        for (ck, need) in remNeeds do
          let ok := (((guard.counterOnSource?.map Prod.fst) <|> sourceId).bind g.findObject?).any
            (fun o => o.isOnBattlefield && o.status.counterCount ck ≥ need &&
              !g.cantRemoveCounterFrom o ck)
          if !ok then return false
        if lifeNeed > 0 && !g.canPayLife p lifeNeed then
          return false
        for (ck, need) in playerCtrNeeds do
          if !g.canPayPlayerCounters p ck need then
            return false
        if millNeed > 0 && !((g.findPlayer? p).any (fun pl => decide (pl.library.size ≥ millNeed))) then
          return false
        if basePicks.isEmpty then
          return true
        let allPicks :=
          if times == 1 then basePicks
          else (List.replicate times basePicks.toList).flatten.toArray
        let effSrcId := (gySelfObj?.map (·.id)) <|> sourceId
        return g.costPicksPayable p effSrcId allPicks
          (tapSource := tapSelfCount > 0)
          (sacrificeOrExileSource := returnSelfCount > 0)
          (exileGraveyardSource := exileGySelfCount > 0)
          (untapSource := untapSelfCount > 0)

/-- Whether `p` can currently pay both mana (from pool) and all non-mana items
of `cost` `times` times during resolution (CR 118.3). -/
def canPayResolutionCost (g : Game) (p : PlayerId) (cost : CostSpec)
    (sourceId : Option ObjectId := none) (guard : BoolChoiceGuard := {})
    (times : Nat := 1) : Bool :=
  let manaOk :=
    !cost.mana.includesManaPayment ||
      (g.findPlayer? p).any (fun pl =>
        pl.manaPool.canPay (repeatManaCost cost.mana times) (g.withSpendAsAnyColor p {}))
  manaOk && g.canPayResolutionNonManaCost p cost sourceId guard times


end Game
end Mtg.Engine
