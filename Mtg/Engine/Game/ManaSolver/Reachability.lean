import Mtg.Engine.Game.ManaSolver.Plan
import Mtg.Engine.Game.Pumps

/-!
# Convoke/Improvise & Non-Plain Mana Ability Reachability (CR 605 / 702.51 / 702.126)

Affordability checks combining plain `{T}` sources with Convoke/Improvise
(`canPaySpellCostWithConvokeImprovise`) and non-plain CR 605 mana-ability
reachability (`hasUsableNonPlainManaAbility`).
-/

namespace Mtg.Engine
namespace Game

/-! ### Convoke / Improvise Affordability (CR 702.51 / 702.126) -/

/-- Remove one symbol from `cost` using a single convoke (`colors? = some cols`)
or improvise (`colors? = none`) tap, returning all distinct single-symbol
reductions a player can achieve (CR 702.51a / 702.126a). -/
private def convokeImproviseStepCosts (cost : ManaCost) (colors? : Option ColorSet) :
    Array ManaCost := Id.run do
  let syms := cost.symbols
  let without (i : Nat) : Array ManaSymbol :=
    syms.extract 0 i ++ syms.extract (i + 1) syms.size
  let mut out : Array ManaCost := #[]
  if let some colors := colors? then
    let mut seenSyms : Array ManaSymbol := #[]
    for (s, i) in syms.zipIdx do
      let matchesCol :=
        match s with
        | .colored c => colors.contains c
        | .hybrid a b => colors.contains a || colors.contains b
        | .colorlessHybrid c => colors.contains c
        | .twobrid c => colors.contains c
        | .phyrexian c => colors.contains c
        | _ => false
      if matchesCol && !seenSyms.contains s then
        seenSyms := seenSyms.push s
        out := out.push { symbols := without i }
  match hfind : syms.findIdx? (fun | .generic n => n > 0 | _ => false) with
  | none => pure ()
  | some i =>
    have hi : i < syms.size := (Array.findIdx?_eq_some_iff_getElem.mp hfind).1
    if let .generic n := syms[i]'hi then
      let reduced : ManaCost :=
        if n == 1 then { symbols := without i }
        else { symbols := syms.set i (.generic (n - 1)) hi }
      out := out.push reduced
  return out

private def convokeImproviseDfs (g : Game) (p : PlayerId) (spellObj : GameObject)
    (fromHand : Bool) (castFromZone : Option ZoneKind)
    (helpers : Array (ObjectId × Option ColorSet × Bool))
    (idx : Nat) (curCost : ManaCost) (curExcl : Array ObjectId) (budget : Nat) : Bool × Nat :=
  if g.canPaySpellCostFromSources p spellObj curCost
      (fromHand := fromHand) (excludeIds := curExcl) (castFromZone := castFromZone) then
    (true, budget)
  else if budget == 0 then
    (false, 0)
  else if hidx : idx < helpers.size then
    let (oid, cols?, isManaSrc) := helpers[idx]'hidx
    let nextExcl := if isManaSrc then curExcl.push oid else curExcl
    let stepCosts := convokeImproviseStepCosts curCost cols?
    let (hitTap, remBudget) :=
      stepCosts.foldl (fun (found, b) c' =>
        if found || b == 0 then (found, b)
        else convokeImproviseDfs g p spellObj fromHand castFromZone helpers
          (idx + 1) c' nextExcl (b - 1)) (false, budget)
    if hitTap || remBudget == 0 then (hitTap, remBudget)
    else if isManaSrc || stepCosts.isEmpty then
      convokeImproviseDfs g p spellObj fromHand castFromZone helpers (idx + 1) curCost curExcl remBudget
    else (false, remBudget)
  else
    (false, budget)
termination_by helpers.size - idx

/-- Whether `p` can pay `cost` for spell `spellObj` (`face`) using pool + plain
mana sources plus Convoke (untapped creatures, CR 702.51a) and/or Improvise
(untapped artifacts, CR 702.126a). -/
def canPaySpellCostWithConvokeImprovise (g : Game) (p : PlayerId)
    (spellObj : GameObject) (face : CardDef) (cost : ManaCost)
    (fromHand : Bool := spellObj.zone == .hand p)
    (excludeIds : Array ObjectId := #[])
    (castFromZone : Option ZoneKind := none) : Bool :=
  let stackDummy : GameObject :=
    { spellObj with
      id := noSourceSentinelId
      zone := .stack
      controller := some p
      printed := face
      status :=
        if face.name == "" then { spellObj.status with faceDown := true }
        else { spellObj.status with faceDown := false } }
  let kws := KeywordAbility.merge face.keywords (g.currentKeywords stackDummy)
  let cost : ManaCost :=
    if kws.contains (.simple (.mechanic .delve)) && cost.genericCount > 0 then
      let gyCount := ((((g.findPlayer? p).map (·.graveyard)).getD #[]).filter (fun id =>
        id != spellObj.id && (g.findObject? id).any isDiscardableCard)).size
      cost.reduceGeneric (min cost.genericCount gyCount)
    else cost
  if g.canPaySpellCostFromSources p spellObj cost
      (fromHand := fromHand) (excludeIds := excludeIds) (castFromZone := castFromZone) then
    true
  else
    -- CR 702.166 / 601.2f: if the spell has Bargain and a bargain-gated self cost reduction
    -- (e.g. *Ice Out*, *Johann's Stopgap*, *Hamlet Glutton*), check whether sacrificing an
    -- eligible artifact, enchantment, or token makes the bargained cost payable.
    let bargainPayable : Bool :=
      if !kws.contains (.simple (.mechanic .bargain)) then false
      else
        let selfEnv : EvalEnv := { controller := p, sourceId := some spellObj.id, chosenX := spellObj.chosenX.getD 0 }
        let (bargainGenRed, bargainManaReds) :=
          (g.staticAbilities stackDummy).foldl (fun (gRed, mReds) ab =>
            match ab with
            | .costModifier (some (.castPred (.wasBargained .this))) .thisSpell (.reduceGeneric amt) =>
              if !amt.mentionsTarget then (gRed + (EvalExpr.evalValue g selfEnv amt).toNat, mReds)
              else (gRed, mReds)
            | .costModifier (some (.castPred (.wasBargained .this))) .thisSpell (.reduceMana mc false) =>
              (gRed, mReds.push mc)
            | _ => (gRed, mReds)) (0, (#[] : Array ManaCost))
        if bargainGenRed == 0 && bargainManaReds.isEmpty then false
        else
          let reducedCost :=
            (bargainManaReds.foldl (fun acc r => acc.reduceByCost r) cost).reduceGeneric bargainGenRed
          if reducedCost == cost then false
          else
            (g.bargainSacrificeCandidates p (excludeIds.push spellObj.id)).any fun candId =>
              let sacExcl :=
                match g.findObject? candId with
                | some perm => if g.hasSubtype perm .treasure then excludeIds.push candId else excludeIds
                | none => excludeIds
              g.canPaySpellCostFromSources p spellObj reducedCost
                (fromHand := fromHand) (excludeIds := sacExcl) (castFromZone := castFromZone)
    if bargainPayable then true
    else
    let hasConvoke := KeywordAbility.hasConvoke kws
    let hasImprovise := g.spellHasImprovise face p (spellObj? := some stackDummy)
    let wbCap : Nat :=
      (face.additionalCosts.findSome? fun ac =>
        if !ac.optional && !ac.repeatable then
          match ac.cost.waterbendExpr? with
          | some (.const n) => some n.toNat
          | _ => none
        else none).getD 0
    let hasWaterbend := wbCap > 0 && cost.genericCount > 0
    if !hasConvoke && !hasImprovise && !hasWaterbend then false
    else
      let manaSrcIds : Array ObjectId := (g.manaSources p).map (·.1.id)
      let rawHelpers : Array (ObjectId × Option ColorSet × Bool) :=
        (g.permanentsOf p).filterMap fun o =>
          if !o.status.tapped && !excludeIds.contains o.id then
            let isConv := hasConvoke && g.isCreature o
            let isImp := hasImprovise && g.isArtifact o
            let isWb := hasWaterbend && (g.isArtifact o || g.isCreature o)
            if isConv then some (o.id, some (g.colors o), manaSrcIds.contains o.id)
            else if isImp || isWb then some (o.id, none, manaSrcIds.contains o.id)
            else none
          else none
      if rawHelpers.isEmpty then false
      else
        let helperRank (h : ObjectId × Option ColorSet × Bool) : Nat :=
          match h.2.1 with
          | none => 100
          | some cs =>
            let n := Color.all.foldl (fun acc c => if cs.contains c then acc + 1 else acc) 0
            if n == 0 then 90 else n
        let helpers := rawHelpers.qsort (fun a b => helperRank a < helperRank b)
        let (hit, rem) :=
          convokeImproviseDfs g p spellObj fromHand castFromZone helpers 0 cost excludeIds 256
        hit || rem == 0

/-! ### Non-Plain CR 605 Mana Abilities Reachability -/

private def manaAbilityAllowsZeroOutput (d : ManaAbilityDef) : Bool :=
  d.extraEffect?.isSome ||
    (if d.modeChoices.isEmpty then d.output.allows #[]
     else d.modeChoices.any (fun m => m.output?.isNone || m.output?.any (·.allows #[])))

private def zeroOutputManaAbilityChangesState (o : GameObject) (d : ManaAbilityDef)
    (effCost : ManaCost) : Bool :=
  d.tap || d.untap || d.removesSource || d.payLife > 0 || d.damageYou > 0 ||
    d.modeChoices.any (fun m => (m.output?.isNone || m.output?.any (·.allows #[])) && m.damageYou > 0) ||
    d.removeStoryCounter || d.removeIndestructibleCounter || d.removeChargeCounter || d.putSelfCounterOnSource?.isSome ||
    !d.picks.isEmpty || d.crewPower?.isSome || d.exileManaSymbols?.isSome ||
    d.extraEffect?.isSome || d.modeChoices.any (·.output?.isNone) ||
    effCost.includesManaPayment || effCost.containsX || d.hasUnmodeledCostItem ||
    d.turnLimit?.isSome || d.lifetimeLimit?.isSome ||
    d.isBoast || d.isExhaust || d.isPowerUp || d.isForecast || d.revealSelf ||
    (d.removeAnyNumberPlusOne && o.status.plusOnePlusOne > 0)

private def searchNonPlainEffChoices (s : PreparedManaSource) (hs : s.Valid)
    (curPool : ManaPool) (tappedIds : Array ObjectId)
    (cont : ManaPool → Array ObjectId → Bool) (j : Nat) : Bool :=
  if hj : j < s.spendableChoices.size then
    let entry := s.spendableChoices[j]'hj
    have hentry := hs.2.1 entry (Array.getElem_mem hj)
    let ch := s.choices[entry.2.2]'hentry.2.2
    if cont (ch.applyToPool curPool) (tappedIds.push s.obj.id) then
      true
    else
      searchNonPlainEffChoices s hs curPool tappedIds cont (j + 1)
  else false
termination_by s.spendableChoices.size - j

private def searchNonPlainEffCost (picksOkWith : Array ObjectId → Bool)
    (effCost : ManaCost) (spendEff : ManaSpend)
    (freeArr : Array PreparedManaSource) (hfree : ∀ s ∈ freeArr, s.Valid)
    (critArr : Array PreparedManaSource) (hcrit : ∀ s ∈ critArr, s.Valid)
    (idx : Nat) (curPool : ManaPool)
    (tappedIds : Array ObjectId) : Bool :=
  if !picksOkWith tappedIds then false
  else if canPayPreparedExact curPool freeArr hfree effCost spendEff then true
  else
    let rem := critArr.extract idx critArr.size
    have hrem : ∀ s ∈ rem ++ freeArr, s.Valid := by
      intro s hs
      rcases Array.mem_append.mp hs with h1 | h2
      · have hmem : s ∈ critArr := by
          rw [Array.mem_def] at h1 ⊢
          rw [Array.toList_extract] at h1
          exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
        exact hcrit s hmem
      · exact hfree s h2
    if !canPayPreparedExact curPool (rem ++ freeArr) hrem effCost spendEff then false
    else if hidx : idx < critArr.size then
      let s := critArr[idx]'hidx
      have hs : s.Valid := hcrit s (Array.getElem_mem hidx)
      searchNonPlainEffChoices s hs curPool tappedIds
        (fun nextPool nextTapped =>
          searchNonPlainEffCost picksOkWith effCost spendEff freeArr hfree critArr hcrit
            (idx + 1) nextPool nextTapped) 0 ||
        searchNonPlainEffCost picksOkWith effCost spendEff freeArr hfree critArr hcrit
          (idx + 1) curPool tappedIds
    else false
termination_by critArr.size - idx

private def canPayNonPlainEffCost (g : Game) (p : PlayerId) (prop? : Option ProposedSpell)
    (o : GameObject) (d : ManaAbilityDef) (effCost : ManaCost)
    (effSrcs : Array (GameObject × Array ManaType))
    (picksOkWith : Array ObjectId → Bool) : Bool :=
  let spendEff := g.withSpendAsAnyColor p
    { ManaSpend.forAbility (g.types o) (g.supertypes o) (g.subtypes o) (sourceOnBattlefield := o.isOnBattlefield) (sourceIsColorless := (g.colors o).isColorless) with
      spendAsAnyColor := d.ability.spendManaAsAnyColor } (forSource? := some o.id)
  let pool : ManaPool := ((g.findPlayer? p).map Player.manaPool).getD {}
  let preparedEff := prepareSourcesValid g effSrcs effCost spendEff none false
  have hprepEff : ∀ s ∈ preparedEff, s.Valid :=
    prepareSourcesValid_valid g effSrcs effCost spendEff none false
  if picksOkWith (preparedEff.map (·.obj.id)) then
    canPayPreparedExact pool preparedEff hprepEff effCost spendEff
  else
    let (propAllPicks, propSacSrc, propDiscSrc) :=
      match prop? with
      | some prop => proposalPostManaCritInfo prop
      | none => (#[], false, false)
    let isCrit (s : GameObject) : Bool :=
      g.isCreature s || g.isArtifact s ||
        (d.tap && s.id == o.id) ||
        d.picks.any (fun pk =>
          match pk with
          | .custom (.tapObjects ..) | .custom (.or _) =>
            g.costPickAllows p (some o.id) pk s
              (tapSource := d.tap)
              (sacrificeOrExileSource := d.sacrificeSelf || d.exileSelf)
              (discardOrExileHandSource := d.discardSelf || d.exileSelfFromHand)
              (untapSource := d.untap)
          | _ => false) ||
        prop?.any (fun prop =>
          isCriticalPostManaSource g p prop propAllPicks propSacSrc propDiscSrc s)
    let part := partitionPrepared (fun (s : PreparedManaSource) => isCrit s.obj) preparedEff 0 #[] #[]
    have hpart := partitionPrepared_valid (fun (s : PreparedManaSource) => isCrit s.obj)
      preparedEff hprepEff 0 #[] #[] (by intro _ h; simp at h) (by intro _ h; simp at h)
    searchNonPlainEffCost picksOkWith effCost spendEff part.2 hpart.2 part.1 hpart.1
      0 pool #[]

/-- Whether `p` currently controls a usable non-plain CR 605 mana ability
(`!isPlainTapManaAbilityDef`, such as Treasures, life/mana filter lands, or
counter-removal mana abilities). When `prop? = some prop`, also requires that
the source is not reserved for `prop`'s non-mana costs and that the ability can
produce mana covering `prop.cost` (or another usable mana ability's mana cost),
or spend pool mana when `includePoolSpending` is true. -/
def hasUsableNonPlainManaAbility (g : Game) (p : PlayerId)
    (prop? : Option ProposedSpell := none)
    (includePoolSpending : Bool := false) : Bool :=
  let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
  let perms := g.permanentsOf p
  let handManaObjs :=
    (((g.findPlayer? p).map (·.hand)).getD #[]).filterMap fun id =>
      (g.findObject? id).bind fun o =>
        if !(g.activatedAbilitiesOf o).isEmpty then some o else none
  let gyManaObjs :=
    (((g.findPlayer? p).map (·.graveyard)).getD #[]).filterMap fun id =>
      (g.findObject? id).bind fun o =>
        if !(g.activatedAbilitiesOf o).isEmpty then some o else none
  let manaObjs := perms ++ handManaObjs ++ gyManaObjs
  let plainManaSrcs := g.manaSources p
  let propTapReservedIds : Array ObjectId :=
    match prop? with
    | none => #[]
    | some prop => g.proposedTapReservedIds prop sinceIdx
  let propUntapReservedIds : Array ObjectId :=
    match prop? with
    | none => #[]
    | some prop => g.proposedUntapReservedIds prop sinceIdx
  let propBfSacReservedIds : Array ObjectId :=
    match prop? with
    | none => #[]
    | some prop => g.proposedBattlefieldRemovalReservedIds prop sinceIdx
  let propNonBfReservedIds : Array ObjectId :=
    match prop? with
    | none => #[]
    | some prop => proposedNonBfRemovalReservedIds prop
  let propRemoveReservedIds : Array ObjectId := propBfSacReservedIds ++ propNonBfReservedIds
  let propPostManaPayableAfter (tappedIds removedIds : Array ObjectId) : Bool :=
    match prop? with
    | none => true
    | some prop =>
      let beholdOk :=
        match prop.needsBehold with
        | none => true
        | some quality =>
          perms.any (fun perm =>
            !removedIds.contains perm.id && g.hasSubtype perm quality) ||
            (((g.findPlayer? p).map (·.hand)).getD #[]).any (fun id =>
              !removedIds.contains id &&
                (g.findObject? id).any (fun card => isDiscardableCard card && g.hasSubtype card quality))
      if !beholdOk then false
      else if prop.kind != .activatedAbility then
        let gSneak := g.probeAfterUnpaidSneak prop
        let sneakPerms := gSneak.permanentsOf p
        let excludeId := prop.sourceId.getD prop.spellId
        let src := gSneak.findObject? excludeId
        let isSpellSrc (s : GameObject) : Bool :=
          s.zone == .stack && (prop.spellId != excludeId || prop.kind == .spell)
        let pred? :=
          (if prop.spellId == excludeId && prop.kind == .spell then prop.sacrificeOtherPred? else none).orElse fun _ =>
            src.bind fun s =>
              if isSpellSrc s then gSneak.spellSacrificeCostPredFor? s (gSneak.baseCard s) else none
        let sacOk :=
          !prop.needsSacrificeOther ||
            match pred? with
            | some pred =>
              let env : EvalEnv := { controller := p, sourceId := some excludeId }
              sneakPerms.any fun perm =>
                perm.id != excludeId && !removedIds.contains perm.id &&
                  !propBfSacReservedIds.contains perm.id &&
                  EvalExpr.evalObjectPred gSneak env (.live perm) pred
            | none =>
              sneakPerms.any fun perm =>
                perm.id != excludeId && !removedIds.contains perm.id &&
                  !propBfSacReservedIds.contains perm.id &&
                  (gSneak.isCreature perm || gSneak.isArtifact perm)
        let discardOk := gSneak.proposalDiscardPayable p prop removedIds
        sacOk && discardOk
      else
        match prop.sourceId, prop.activation with
        | some sid, some ab =>
          let sacSrc :=
            prop.sacrificeSource || ab.cost.sacrificeSource || ab.cost.exileSourceFromBattlefield
          let discSrc :=
            prop.discardSource || ab.cost.discardSource || ab.cost.exileSourceFromHand
          let gySrc := ab.isFromGraveyard
          let srcZoneOk :=
            (!discSrc || !removedIds.contains sid) &&
              (!gySrc || !removedIds.contains sid)
          let allPicks :=
            costPicksWithSacrificeOther (costPicksOf ab)
              (prop.needsSacrificeOther || ab.cost.sacrificeAnotherCreatureOrArtifact)
          let zemoOk :=
            prop.choiceCostPaid ||
              match ab.cost.exileManaSymbols? with
              | none => true
              | some (col?, minSyms, pred) =>
                g.canPayExileManaSymbols p sid col? minSyms pred
                  (excludedIds := removedIds ++ (if ab.cost.exileSourceFromGraveyard then #[sid] else #[]))
          let crewOrPicksOk :=
            if !prop.choiceCostPaid then
              match ab.cost.crewPower? with
              | some n =>
                (g.firstPayableCrewSelection? p sid n allPicks
                  (tapSource := prop.tapSource)
                  (sacrificeOrExileSource := sacSrc)
                  (discardOrExileHandSource := discSrc)
                  (preTappedIds := propTapReservedIds ++ tappedIds)
                  (used := removedIds)
                  (sacReservedIds := propBfSacReservedIds)
                  (excludeSelf := crewExcludesSelf ab.cost)
                  (untapSource := prop.untapSource && !prop.untapSourcePaid)).isSome
              | none =>
                allPicks.isEmpty ||
                  g.costPicksPayable p (some sid) allPicks
                    (tapSource := prop.tapSource)
                    (sacrificeOrExileSource := sacSrc)
                    (discardOrExileHandSource := discSrc)
                    (exileGraveyardSource := ab.cost.exileSourceFromGraveyard)
                    (used := removedIds)
                    (preTappedIds := propTapReservedIds ++ tappedIds)
                    (sacReservedIds := propBfSacReservedIds)
                    (untapSource := prop.untapSource && !prop.untapSourcePaid)
            else
              allPicks.isEmpty ||
                g.costPicksPayable p (some sid) allPicks
                  (tapSource := prop.tapSource)
                  (sacrificeOrExileSource := sacSrc)
                  (discardOrExileHandSource := discSrc)
                  (exileGraveyardSource := ab.cost.exileSourceFromGraveyard)
                  (used := removedIds)
                  (preTappedIds := propTapReservedIds ++ tappedIds)
                  (sacReservedIds := propBfSacReservedIds)
                  (untapSource := prop.untapSource && !prop.untapSourcePaid)
          srcZoneOk && zemoOk && crewOrPicksOk
        | _, _ =>
          let excludeId := prop.sourceId.getD prop.spellId
          !prop.needsSacrificeOther ||
            perms.any (fun perm =>
              perm.id != excludeId && !removedIds.contains perm.id &&
                !propBfSacReservedIds.contains perm.id &&
                (g.isCreature perm || g.isArtifact perm))
  let existsValidDPicks (o : GameObject) (d : ManaAbilityDef)
      (extraEffTapped crewTapped : Array ObjectId) : Bool :=
    g.searchDisjointPicks p d.picks
      { sourceId := some o.id
        tapSource := d.tap
        untapSource := d.untap
        sacrificeOrExileSource := d.sacrificeSelf || d.exileSelf
        discardOrExileHandSource := d.discardSelf || d.exileSelfFromHand
        exileGraveyardSource := d.exileSelfFromGraveyard
        preTappedIds := propTapReservedIds ++ extraEffTapped ++ crewTapped
        bfSacReservedIds := propBfSacReservedIds
        nonBfReservedIds := propNonBfReservedIds }
      false id
      (fun _ dTap dRem _ =>
        let totTapped := (if d.tap then #[o.id] else #[]) ++ crewTapped ++ dTap ++ extraEffTapped
        let totRemoved := (if d.removesSource then #[o.id] else #[]) ++ dRem
        propPostManaPayableAfter totTapped totRemoved)
  let existsValidDCrewAndPicks (o : GameObject) (d : ManaAbilityDef)
      (extraEffTapped : Array ObjectId) : Bool :=
    match d.crewPower? with
    | none => existsValidDPicks o d extraEffTapped #[]
    | some crewN =>
      o.isOnBattlefield &&
        g.searchCrewSelections p o.id crewN false id
          (fun picked _ => existsValidDPicks o d extraEffTapped picked)
          (excludeSelf := d.crewExcludesSelf)
          (tapSource := d.tap)
          (preTappedIds := propTapReservedIds ++ extraEffTapped)
  let effectiveDefForProp (o : GameObject) (d : ManaAbilityDef) : ManaAbilityDef :=
    match prop? with
    | some prop =>
      if d.removeAnyNumberPlusOne &&
          prop.sourceId == some o.id && prop.removePlusOneX &&
          !g.sourceCounterCostPaidFor o.id (some prop.spellId) .removeCounters (some .plusOnePlusOne) sinceIdx &&
          o.status.plusOnePlusOne ≤ ((g.findObject? prop.spellId).bind (·.chosenX)).getD 0 then
        g.manaAbilityDefAtZeroPlusOnes p o d
      else d
    | none => d
  let respectsPropReservations (o : GameObject) (d : ManaAbilityDef) : Bool :=
    match prop? with
    | none => true
    | some prop =>
      prop.cost.includesManaPayment &&
      (d.payLife == 0 || g.canPayLife p (prop.payLife + d.payLife)) &&
      (!d.tap || !propTapReservedIds.contains o.id) &&
      (!d.untap || o.status.stun > 0 || !propUntapReservedIds.contains o.id) &&
      (!(d.sacrificeSelf || d.exileSelf) || !propBfSacReservedIds.contains o.id) &&
      (!(d.exileSelfFromHand || d.discardSelf || d.exileSelfFromGraveyard) ||
        !propRemoveReservedIds.contains o.id) &&
      (!d.removeStoryCounter ||
        !(prop.sourceId == some o.id && prop.activation.any (·.cost.removeStoryCounter) &&
          !g.sourceCounterCostPaidFor o.id (some prop.spellId) .removeCounters (some .story) sinceIdx &&
          o.status.story ≤ 1)) &&
      (!d.removeIndestructibleCounter ||
        !(prop.sourceId == some o.id && prop.activation.any (·.cost.removeIndestructibleCounter) &&
          !g.sourceCounterCostPaidFor o.id (some prop.spellId) .removeCounters (some .indestructible) sinceIdx &&
          o.status.indestructibleCounters ≤ 1)) &&
      d.exileManaSymbols?.all (fun (col?, minSyms, pred) =>
        g.canPayExileManaSymbols p o.id col? minSyms pred
          (excludedIds := propRemoveReservedIds ++ (if d.exileSelfFromGraveyard then #[o.id] else #[]))) &&
      existsValidDCrewAndPicks o d #[]
  let canPayEffCost (o : GameObject) (d : ManaAbilityDef) (effCost : ManaCost) : Bool :=
    if !effCost.includesManaPayment then true
    else
      let effSrcs :=
        plainManaSrcs.filter fun (src, _) =>
          !(d.tap && src.id == o.id) && !propTapReservedIds.contains src.id
      canPayNonPlainEffCost g p prop? o d effCost effSrcs
        (fun extraTapped => existsValidDCrewAndPicks o d extraTapped)
  let distinctCap (d : ManaAbilityDef) : Nat :=
    let base := match d.output with | .distinctColors _ n => n | _ => 1
    d.modeChoices.foldl (fun acc m =>
      match m.output? with
      | some (.distinctColors _ n) => Nat.max acc n
      | _ => acc) (Nat.max 1 base)
  let hasProducibleChoice (o : GameObject) (d : ManaAbilityDef) (effCost : ManaCost) : Bool :=
    let cap := distinctCap d
    let shrinkTs (ts : Array ManaType) : Array ManaType :=
      if cap ≤ 1 then
        if h : 1 < ts.size then #[ts[0]'(by omega)] else ts
      else
        ts.foldl (fun acc t =>
          if acc.size ≥ cap || acc.contains t then acc else acc.push t) #[]
    !(d.allChoicesFor shrinkTs).isEmpty ||
      d.extraEffect?.isSome || d.modeChoices.any (·.output?.isNone) ||
      (prop?.isNone && manaAbilityAllowsZeroOutput d && zeroOutputManaAbilityChangesState o d effCost) ||
      (includePoolSpending && effCost.includesManaPayment &&
        (!(((g.findPlayer? p).map Player.manaPool).getD ({} : ManaPool)).units.isEmpty || canPayEffCost o d effCost) &&
        manaAbilityAllowsZeroOutput d)
  let usableAbilityOn (o : GameObject) (d : ManaAbilityDef) (requireNonPlain : Bool) : Bool :=
    let d := effectiveDefForProp o d
    let effCost := g.manaAbilityEffectiveCost p o d
    (!requireNonPlain || !g.isPlainTapManaAbilityDef p o d) &&
      g.manaAbilityDefUsable p o d &&
      hasProducibleChoice o d effCost &&
      g.manaAbilityTapUntapReady p o d &&
      respectsPropReservations o d &&
      canPayEffCost o d effCost
  match prop? with
  | none =>
    manaObjs.any (fun o => (g.manaAbilityDefs o).any (fun d => usableAbilityOn o d true))
  | some prop =>
    if !prop.cost.includesManaPayment then false
    else
      let spend := g.proposedManaSpend prop
      let canChainTo (o : GameObject) (d : ManaAbilityDef) (o2 : GameObject) (d2 : ManaAbilityDef) : Bool :=
        let lifeOk :=
          d.payLife == 0 || d2.payLife == 0 || g.canPayLife p (prop.payLife + d.payLife + d2.payLife)
        if !lifeOk then false
        else if o2.id != o.id then true
        else
          let sameIdx := d.activatedIdx.isSome && d.activatedIdx == d2.activatedIdx
          let effTurnLim? : Option Nat :=
            match d2.turnLimit?, d2.isForecast with
            | some lim, true => some (min lim 1)
            | some lim, false => some lim
            | none, true => some 1
            | none, false => none
          let turnLimitOk : Bool :=
            if !sameIdx then true
            else
              match effTurnLim?, d2.activatedIdx with
              | some lim, some i => g.abilityActivationsThisTurn o.id i (isBoast := d2.isBoast) + 1 < lim
              | some lim, none => g.activationsThisTurn o.id + 1 < lim
              | none, _ => true
          let lifetimeLimitOk : Bool :=
            if !sameIdx then true
            else
              match d2.lifetimeLimit?, d2.activatedIdx with
              | some lim, some i =>
                let effLim := if d2.isPowerUp then g.powerUpActivationLimit p (some o) else lim
                g.abilityActivationsSinceEntered o.id i (isPowerUp := d2.isPowerUp) (isExhaust := d2.isExhaust) + 1 < effLim
              | some _, none =>
                !(d2.isExhaust && g.exhaustUsed o.id) &&
                  !(d2.isPowerUp &&
                    Nat.max (g.powerUpActivations o.id) (if g.powerUpUsed o.id then 1 else 0) + 1 ≥
                      g.powerUpActivationLimit p (some o))
              | none, _ => true
          !d.removesSource &&
            !(d.tap && d2.tap) &&
            !(d.untap && d2.untap && o.status.stun == 0) &&
            !(d.removeStoryCounter && d2.removeStoryCounter && o.status.story ≤ 1) &&
            !(d.removeIndestructibleCounter && d2.removeIndestructibleCounter && o.status.indestructibleCounters ≤ 1) &&
            turnLimitOk && lifetimeLimitOk
      let otherManaCosts : Array (GameObject × ManaAbilityDef × ManaCost) :=
        manaObjs.foldl (fun acc o2 =>
          (g.manaAbilityDefs o2).foldl (fun acc d2Raw =>
            let d2 := effectiveDefForProp o2 d2Raw
            let eff2 := g.manaAbilityEffectiveCost p o2 d2
            if eff2.includesManaPayment && g.manaAbilityDefUsable p o2 d2 &&
                hasProducibleChoice o2 d2 eff2 &&
                g.manaAbilityTapUntapReady p o2 d2 &&
                respectsPropReservations o2 d2 then
              acc.push (o2, d2, eff2)
            else acc) acc) #[]
      manaObjs.any fun o =>
        (g.manaAbilityDefs o).any fun dRaw =>
          let d := effectiveDefForProp o dRaw
          let effCost := g.manaAbilityEffectiveCost p o d
          let poolSpendLaunder :=
            includePoolSpending && effCost.includesManaPayment &&
              (!(((g.findPlayer? p).map Player.manaPool).getD ({} : ManaPool)).units.isEmpty || canPayEffCost o d effCost)
          usableAbilityOn o d true &&
            (poolSpendLaunder || d.extraEffect?.isSome || d.modeChoices.any (·.output?.isNone) ||
              let zeroCap := distinctCap d
              let dedupForProp (ts : Array ManaType) : Array ManaType :=
                if ts.size ≤ 1 then ts
                else Id.run do
                  let mut acc : Array ManaType := #[]
                  let mut zeroCount : Nat := 0
                  for t in ts do
                    match t with
                    | .colored c =>
                      let req :=
                        spend.spendColorAsAny.contains c ||
                          prop.cost.symbolsIncludingColor c > 0 ||
                          otherManaCosts.any (fun (o2, d2, c2) =>
                            canChainTo o d o2 d2 &&
                              (c2.symbolsIncludingColor c > 0 ||
                                d2.ability.spendManaAsAnyColor ||
                                g.playerCanSpendManaAsAnyColor p (some c) (some o2.id)))
                      if !req then
                        if zeroCount < zeroCap then
                          zeroCount := zeroCount + 1
                          acc := acc.push t
                      else
                        acc := acc.push t
                    | .colorless => acc := acc.push t
                  return acc
              (d.allChoicesFor dedupForProp).any fun (added, restr, riders) =>
                let extra := if o.isOnBattlefield && d.tap then g.extraMountainRedFromTap o added else #[]
                let simPool :=
                  addRestrictedMana (addRestrictedMana ManaPool.empty added restr riders) extra .none
                simPool.coveredMana prop.cost spend > 0 ||
                  otherManaCosts.any (fun (o2, d2, eff2) =>
                    canChainTo o d o2 d2 &&
                      simPool.coveredMana eff2
                        (g.withSpendAsAnyColor p
                          { ManaSpend.forAbility (g.types o2) (g.supertypes o2) (g.subtypes o2) (sourceOnBattlefield := o2.isOnBattlefield) (sourceIsColorless := (g.colors o2).isColorless) with
                            spendAsAnyColor := d2.ability.spendManaAsAnyColor }
                          (forSource? := some o2.id)) > 0))

end Game
end Mtg.Engine
