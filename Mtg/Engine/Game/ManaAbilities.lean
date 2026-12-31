import Mtg.Engine.Game.ActivationCosts
import Mtg.Engine.Game.ManaAbilities.Defs
import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.ProposalReversal

/-!
# Mana Ability Execution & Payment (`Game.ManaAbilities`)

Executes mana abilities (CR 605.3b) and triggered mana abilities (CR 605.4a):
reservation validation (`validateManaAbilityCostReservations`), pick/cost
completion (`finishActivateManaAbilityPostSac`, `finishActivateManaAbilityPicks`),
`activateManaAbility`, and `tapForMana`. Pure definitions, evaluation,
validation, and tap-choice queries live in `Mtg.Engine.Game.ManaAbilities.Defs`.
-/

namespace Mtg.Engine
namespace Game

/-- Molten Tide: a triggered mana ability that resolves immediately, attributing
each extra `{R}` to its `.mountainExtraRed` effect's source (CR 106.1 / 605.4a). -/
def finishManaAbilityMountainTrigger (g : Game) (p : PlayerId) (_id : ObjectId) : Game :=
  if g.over || !g.stillInGame p then g
  else
    let entries := g.mountainExtraRedEntriesThisTurn p
    let extraUnits : Array ManaUnit :=
      entries.foldl (fun acc (n, src?) =>
        acc ++ Array.replicate n ({ mana := .colored .red, source := src? } : ManaUnit)) #[]
    if !extraUnits.isEmpty then
      let extraRed := extraUnits.size
      (g.addManaUnits p extraUnits (cause := some (.gameRule .abilityActivated))).logMsg
        (s!"{g.playerName p} adds an additional " ++ String.join (List.replicate extraRed "{R}"))
    else g

def applyTriggeredTapForMana (g : Game) (p : PlayerId) (srcSnap : EventObject)
    (baseMana : Array ManaType) (prevPending : Pending := .none) (wasTapped : Bool := true) : Game :=
  if g.over || !g.stillInGame p || baseMana.isEmpty then g
  else
    let entries := g.triggeredTapForManaEntries p srcSnap baseMana wasTapped
    entries.foldl (fun g (trigCtrl, trigSrcId, opts, n, mp) =>
      if !g.stillInGame trigCtrl || opts.isEmpty then g
      else if n > 0 && opts.size > 1 && g.pending == prevPending then
        let parts := opts.mapIdx fun i t =>
          let nm := match t with | .colored c => c.englishName.toLower | .colorless => "colorless"
          s!"{i} {nm}"
        let prompt := s!"choose a type of mana: {String.intercalate ", " parts.toList}"
        let addSpec : ManaAddChoiceSpec := {
          options := opts
          perPick := n
          riders := mp.allRiders
          dontLoseUntilEot := mp.dontLoseUntilEot
          dontLoseUntilEndOfCombat := mp.dontLoseUntilEndOfCombat
          damageYou := mp.damageYou
          sourceId := trigSrcId
          cause? := some (.gameRule .abilityActivated)
        }
        let trigSrcObj? := trigSrcId.bind g.findObject?
        let resolvedRest := mp.restriction.map fun r =>
          (r.resolveChosenSubtype (trigSrcObj?.bind (·.status.chosenCreatureType))).resolveChosenColor
            (trigSrcObj?.bind (·.status.chosenColor))
        g.beginResolutionChoice trigCtrl
          (.chooseOption (.color 1 resolvedRest prompt addSpec))
          s!"{g.playerName trigCtrl} chooses a mana type for triggered mana ability"
      else
        let addTypes : Array ManaType :=
          if n == 0 then opts
          else match opts[0]? with | some t => Array.replicate n t | none => #[]
        if addTypes.isEmpty then g
        else
          let trigSrcObj? := trigSrcId.bind g.findObject?
          let resolvedRest := mp.restriction.map fun r =>
            (r.resolveChosenSubtype (trigSrcObj?.bind (·.status.chosenCreatureType))).resolveChosenColor
              (trigSrcObj?.bind (·.status.chosenColor))
          let units := addTypes.map fun t =>
            ({ mana := t, source := trigSrcId, restriction := resolvedRest,
               riders := mp.allRiders, keepUntilEndOfTurn := mp.dontLoseUntilEot,
               keepUntilEndOfCombat := mp.dontLoseUntilEndOfCombat } : ManaUnit)
          let shown := String.join (units.toList.map (fun u => toString u.mana))
          (g.addManaUnits trigCtrl units (cause := some (.gameRule .abilityActivated))).logMsg
            s!"{g.playerName trigCtrl} adds an additional {shown}") g

private def departedSinceOptionalCkpt (g : Game) (ckpt? : Option ProposalCheckpoint)
    (seed : Array PlayerId := #[]) : Array PlayerId :=
  match ckpt? with
  | some ckpt => g.playersDepartedSinceCheckpoint ckpt seed
  | none =>
    g.players.foldl (fun acc pl =>
      if pl.leftTheGame && !acc.contains pl.id then acc.push pl.id else acc) seed

private def abortDepartedManaAbilityContCore (g : Game) (drain : TrampolineDrain) (p : PlayerId) (prevPending : Pending)
    (wasPaused : Bool := true) : Game × Bool :=
  Id.run do
    let mut g := g
    let mut didReverseManaCkpt := false
    let manaCkpt? := if g.hasActiveManaProposalScope then g.currentProposalCheckpoint? else none
    let preDeparted := departedSinceOptionalCkpt g manaCkpt?
    if g.hasActiveManaProposalScope then
      match g.reverseToProposalCheckpoint?With drain with
      | .ok g' =>
        g := g'
        didReverseManaCkpt := true
      | .error _ =>
        g := g.clearProposalScope
    else if g.hasProposalScope then
      g := g.change .endProposalAction
    let allDeparted := departedSinceOptionalCkpt g manaCkpt? preDeparted
    if !wasPaused && didReverseManaCkpt &&
        manaCkpt?.any (fun ckpt => g.events.size == ckpt.eventsSize) &&
        !g.over && g.stillInGame p then
      return (g, true)
    if !g.over then
      let mut strippedSoloPrev := false
      if didReverseManaCkpt && prevPending != .none &&
          g.pending == .none && g.afterRandom == .none && !g.sbaPaused then
        if let some (.work (.restorePending p' _ _ _)) := g.tasks.back? then
          if p' == prevPending then
            g := g.change .popTask
            strippedSoloPrev := true
      let shouldRestorePrev :=
        prevPending != .none &&
          if didReverseManaCkpt then
            (g.pending == prevPending || strippedSoloPrev) && g.afterRandom == .none && !g.sbaPaused
          else
            !g.sbaPaused
      let hadOuterProp := prevPending != .none && g.proposedSpell.isSome
      if shouldRestorePrev then
        let rBase := g.tasks.size
        g := drain (g.pushTask (.work (.restorePending prevPending none allDeparted))) rBase
      let reversedOuter := shouldRestorePrev && hadOuterProp && g.proposedSpell.isNone
      if !reversedOuter && !g.over && g.pending == .none && g.afterRandom == .none && !g.sbaPaused then
        let prio := if g.stillInGame p then g.priorityInstead p else g.priorityInstead g.activePlayer
        g := g.ensureControlOwner prio
    return (g, false)

private def abortDepartedManaAbilityCont (g : Game) (drain : TrampolineDrain) (p : PlayerId) (prevPending : Pending)
    (wasPaused : Bool := true) : Game :=
  (abortDepartedManaAbilityContCore g drain p prevPending (wasPaused := wasPaused)).1

private def manaSourceTapPaidSinceCkpt (g : Game) (p : PlayerId) (id : ObjectId) : Bool :=
  let rec unwrapReplaced : EventCause → EventCause
    | .replaced _ orig => unwrapReplaced orig
    | other => other
  match g.currentProposalCheckpoint? with
  | none => false
  | some ckpt =>
    let slice := g.events.extract (min ckpt.eventsSize g.events.size) g.events.size
    slice.any fun
      | .rules _ (.permanent (.tapped snap _ _)) cause _ =>
        snap.id == some id &&
          match unwrapReplaced cause with
          | .costPayment .tap q (some f) => q == p && f == id
          | _ => false
      | _ => false

private def manaSourceUntapPaidSinceCkpt (g : Game) (p : PlayerId) (id : ObjectId) : Bool :=
  match g.currentProposalCheckpoint? with
  | none => false
  | some ckpt =>
    let slice := g.events.extract (min ckpt.eventsSize g.events.size) g.events.size
    slice.any fun
      | .rules _ (.permanent (.untapped snap)) cause _ =>
        snap.id == some id &&
          match cause.unreplaced with
          | .costPayment .untap q (some f) => q == p && f == id
          | _ => false
      | .rules _ (.permanent (.counters (.object snap) .stun (.removed _) _)) cause _ =>
        snap.id == some id &&
          match cause.unreplaced with
          | .costPayment .untap q (some f) => q == p && f == id
          | _ => false
      | _ => false

/-- Finish the post-sacrifice steps (`abilityActivated`, `manaAdded`, pain-land
damage, modal/extra non-mana effect, Mountain extra mana, and CR 734.1 / priority
cleanup) of a mana ability. -/
def finishActivateManaAbilityPostSacWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (id : ObjectId) (oname : String)
    (srcSnap : EventObject) (mana : Array ManaType) (tap : Bool)
    (activatedIdx : Option Nat) (restriction : Option ManaSpendRestriction)
    (damageYou : Nat) (isMountain : Bool) (prevPending : Pending)
    (powerUp : Bool := false) (exhaust : Bool := false)
    (riders : Array SpellRiderSpec := #[])
    (extraEffect? : Option Effect := none)
    (keepUntilEot : Bool := false)
    (wasPaused : Bool := true)
    (untap : Bool := false) : Game := Id.run do
  let mut g := g
  if g.over || !g.stillInGame p then
    return abortDepartedManaAbilityCont g drain p prevPending (wasPaused := wasPaused)
  let isTreasure := srcSnap.subtypes.contains .treasure
  let isArtifact := srcSnap.types.contains .artifact
  let isCreature := srcSnap.types.contains .creature
  let isSnow := srcSnap.supertypes.contains .snow
  let isLegendary := srcSnap.supertypes.contains .legendary
  let tappedSrc? := (g.findObject? id).orElse (fun _ => some (Game.lkiEventObjectAsGameObject srcSnap))
  let (effMana, manaReplApplied, manaReplChoice?) :=
    if tap && !mana.isEmpty then g.applyTappedManaReplacements p tappedSrc? mana
    else (mana, #[], none)
  if let some (chooser, choices) := manaReplChoice? then
    return g.promptChooseReplacement chooser choices
      (.finishActivateManaAbilityPostSac p id oname srcSnap mana tap activatedIdx
        restriction damageYou isMountain prevPending powerUp exhaust riders extraEffect?
        keepUntilEot untap)
  g := g.consumeReplacementOrder manaReplApplied
  let verb := if tap then "taps" else if untap then "untaps" else "activates"
  if !effMana.isEmpty || extraEffect?.isNone then
    let addedUnits := effMana.map (fun t =>
      ({ mana := t, source := some id, restriction := restriction, riders := riders,
         fromTreasure := isTreasure, fromArtifact := isArtifact, fromCreature := isCreature,
         fromSnow := isSnow, fromLegendary := isLegendary,
         sourceSubtypes := srcSnap.subtypes,
         keepUntilEndOfTurn := keepUntilEot } : ManaUnit))
    -- Record `abilityActivated` and `manaAdded` in one atomic batch so CR 106.12a
    -- non-mana `"tapped for mana"` triggers observe both the `{T}` mana activation
    -- and the mana it produced.
    g := g.withBatchCore (some (.gameRule .abilityActivated)) fun g =>
      let g := g.record (GameEvent.abilityActivated g.turnNumber id srcSnap p
        (.mana activatedIdx powerUp exhaust tap))
      g.record (GameEvent.manaAdded g.turnNumber p addedUnits)
    let produced :=
      match effMana[0]? with
      | some t =>
        if !effMana.all (· == t) then String.intercalate ", " (effMana.toList.map toString)
        else if effMana.size == 1 then toString t
        else s!"{t} ×{effMana.size}"
      | none => ""
    let restrNote := ManaSpendRestriction.note restriction
    g :=
      if effMana.isEmpty then g.logMsg s!"{g.playerName p} {verb} {oname} but adds no mana"
      else g.logMsg s!"{g.playerName p} {verb} {oname} for {produced}{restrNote}"
    if !effMana.isEmpty then
      g := g.applyTriggeredTapForMana p srcSnap effMana prevPending (wasTapped := tap)
  else
    g := g.record (GameEvent.abilityActivated g.turnNumber id srcSnap p
      (.mana activatedIdx powerUp exhaust tap))
    g := g.logMsg s!"{g.playerName p} {verb} {oname}'s mana ability"
  if tap then
    g := match g.proposedSpell with
      | some _ => g.changeProposal (.pushTapped id)
      | none => g
  g := g.change (.consecutivePasses 0)
  if damageYou > 0 then
    let dmgSrc := (g.findLiveSourceObject? id).orElse (fun _ => some (damageSourceObjectFromLki srcSnap))
    g := g.dealDamageToPlayer p damageYou (source := dmgSrc)
      (cause := some (.gameRule .abilityActivated))
  let mut deferredExtraEff? : Option Effect := none
  if let some eff0 := extraEffect? then
    let eff : Effect :=
      match eff0.body, mana[0]? with
      | .bind v .noop (.installEffect (.applyContinuous dur obj (.modifyColors cm))), some (ManaType.colored col) =>
        if cm.useStepColor? == some v.idx then
          { eff0 with
            body := .installEffect (.applyContinuous dur obj
              (.modifyColors { cm with colors := ColorSet.singleton col, useStepColor? := none })) }
        else eff0
      | .installEffect (.applyContinuous dur obj (.modifyColors cm)), some (ManaType.colored col) =>
        if cm.useStepColor?.isSome then
          { eff0 with
            body := .installEffect (.applyContinuous dur obj
              (.modifyColors { cm with colors := ColorSet.singleton col, useStepColor? := none })) }
        else eff0
      | .queueReflexiveTrigger _, _ =>
        if effMana.isEmpty then { eff0 with body := .noop } else eff0
      | .bind _ .noop (.queueReflexiveTrigger refTr), _ =>
        if effMana.isEmpty then { eff0 with body := .noop }
        else { eff0 with body := .queueReflexiveTrigger refTr }
      | _, _ => eff0
    if g.pending != .none && g.pending != prevPending then
      deferredExtraEff? := some eff
    else
      let modalBase := g.tasks.size
      g := drain (g.pushTask (.work (.runModalManaEffect p id eff))) modalBase
  let allDeparted := departedSinceOptionalCkpt g g.currentProposalCheckpoint?
  if g.pending != .none && g.pending != prevPending then
    if let some eff := deferredExtraEff? then
      g := g.chainWork (.runModalManaEffect p id eff)
    if isMountain then
      g := g.chainWork (.finishManaAbilityMountainTrigger p id)
    let manaCkpt := g.hasActiveManaProposalScope
    if g.hasProposalScope then
      g := g.chainWork (.endProposalAction manaCkpt)
    if prevPending == .none then
      let prio := if g.stillInGame p then g.priorityInstead p else g.priorityInstead g.activePlayer
      g := g.ensureControlOwner prio
    else
      g := g.chainWork (.restorePending prevPending none allDeparted)
    return g
  else
    if isMountain then
      g := g.finishManaAbilityMountainTrigger p id
    let manaCkpt := g.hasActiveManaProposalScope
    if manaCkpt then
      g := g.clearProposalScope
    if g.hasProposalScope then
      g := g.change .endProposalAction
    if prevPending == .none then
      if !g.over && g.pending == .none && g.afterRandom == .none && !g.sbaPaused then
        let prio := if g.stillInGame p then g.priorityInstead p else g.priorityInstead g.activePlayer
        if g.hasWaitingTriggers then
          g := drain (g.ensureControlOwner prio) 0
        else
          g := g.ensureControlOwner prio
    else if wasPaused then
      g := g.chainWork (.restorePending prevPending none allDeparted)
    return g

/-- Number of `ObjectId`s consumed from `rest` by `pick` in a mana ability:
`pick.count` for fixed-count picks, or for `.custom .forage` (CR 701.61a)
`1` when the leading id is a battlefield Food and `3` when it is a graveyard card. -/
private def manaPickSliceCount (g : Game) (pick : CostPick) (rest : Array ObjectId) : Nat :=
  match pick with
  | .custom .forage =>
    match rest[0]?.bind g.findObject? with
    | some o => if o.isOnBattlefield then 1 else 3
    | none => 1
  | _ =>
    if pick.collectEvidenceMinMv?.isSome then rest.size
    else pick.count

/-- True when `slice` is a valid homogeneous payment for `.custom .forage`
(either 1 battlefield Food or 3 graveyard cards, CR 701.61a). -/
private def manaForageSliceOk (g : Game) (p : PlayerId) (id : ObjectId)
    (sacOrExileSelf exileGy : Bool) (slice : Array ObjectId) : Bool :=
  let allFood := slice.size == 1 && slice.all fun cid =>
    (g.findObject? cid).any fun co =>
      co.isOnBattlefield && g.controlledBy co p &&
        !(sacOrExileSelf && id == co.id) &&
        !g.cantSacrificeObject p co && g.hasSubtype co .food
  let allGy := slice.size == 3 && slice.all fun cid =>
    (g.findObject? cid).any fun co =>
      co.zone == .graveyard p &&
        !(exileGy && id == co.id) &&
        isDiscardableCard co
  allFood || allGy

private def finishActivateManaAbilityPicksCore (g : Game) (drain : TrampolineDrain) (p : PlayerId) (id : ObjectId) (oname : String)
    (mana : Array ManaType) (picks : Array CostPick) (costIds : Array ObjectId)
    (tap sacrificeSelf : Bool) (activatedIdx : Option Nat) (restriction : Option ManaSpendRestriction)
    (damageYou : Nat) (isMountain : Bool) (prevPending : Pending)
    (exileSelf : Bool := false) (powerUp : Bool := false) (exhaust : Bool := false)
    (riders : Array SpellRiderSpec := #[])
    (exileFromZone? : Option ZoneKind := none) (discardSelf : Bool := false)
    (exileSymIds : Array ObjectId := #[]) (extraEffect? : Option Effect := none)
    (removeIndestructible : Bool := false) (removePlusOnesCount : Nat := 0)
    (crewIds : Array ObjectId := #[]) (putSelfCounterOnSource? : Option CounterKind := none)
    (crewPower? : Option Nat := none)
    (keepUntilEot : Bool := false)
    (wasPaused : Bool := true)
    (untap : Bool := false) : Game × Bool := Id.run do
  let abortNow (g0 : Game) : Game × Bool :=
    abortDepartedManaAbilityContCore g0 drain p prevPending (wasPaused := wasPaused)
  let sacOrExileSelf := sacrificeSelf || exileSelf
  let discOrExileHand := discardSelf || exileFromZone? == some .hand
  if g.over || !g.stillInGame p then
    return abortNow g
  if wasPaused then
    let tapPrePaid := manaSourceTapPaidSinceCkpt g p id
    let untapPrePaid := manaSourceUntapPaidSinceCkpt g p id
    let srcPayable : Bool :=
      let needTap := tap && !tapPrePaid
      let needUntap := untap && !untapPrePaid
      let needBfCounter := removeIndestructible || removePlusOnesCount > 0 || putSelfCounterOnSource?.isSome
      if discOrExileHand then
        match g.findObject? id with
        | some cur => cur.zone == .hand cur.owner && cur.owner == p && isDiscardableCard cur
        | none => false
      else if exileFromZone? == some .graveyard then
        match g.findObject? id with
        | some cur => cur.zone == .graveyard cur.owner && cur.owner == p && isDiscardableCard cur
        | none => false
      else if !needTap && !needUntap && !sacOrExileSelf && !needBfCounter then true
      else
        match g.findObject? id with
        | some cur =>
          let tapUntapOk :=
            if needTap && needUntap then g.canPayBothTapAndUntapSelf cur
            else if needTap then !cur.status.tapped
            else if needUntap then g.canUntapSelfForCost cur
            else true
          cur.isOnBattlefield && g.controlledBy cur p && tapUntapOk &&
            (!removeIndestructible || cur.status.indestructibleCounters > 0) &&
            cur.status.plusOnePlusOne ≥ removePlusOnesCount
        | none => false
    if !srcPayable then
      return abortNow g
    let mut crewPow : Int := 0
    for cid in crewIds do
      match g.findObject? cid with
      | some co =>
        if !co.isOnBattlefield || !g.controlledBy co p || !g.isCreature co || co.status.tapped then
          return abortNow g
        crewPow := crewPow + g.effectiveCrewPowerInt co id
      | none => return abortNow g
    if let some crewN := crewPower? then
      if crewPow < Int.ofNat crewN then
        return abortNow g
    let mut checkRest := costIds
    for pick in picks do
      let need := manaPickSliceCount g pick checkRest
      let slice := checkRest.extract 0 need
      if slice.size != need then
        return abortNow g
      if pick == .custom .forage then
        if !manaForageSliceOk g p id sacOrExileSelf (exileFromZone? == some .graveyard) slice then
          return abortNow g
      else
        for cid in slice do
          let ok :=
            match g.findObject? cid with
            | some co =>
              g.costPickAllows p (some id) pick co
                (tapSource := tap) (sacrificeOrExileSource := sacOrExileSelf)
                (discardOrExileHandSource := discOrExileHand)
                (exileGraveyardSource := exileFromZone? == some .graveyard)
                (untapSource := untap)
            | none => false
          if !ok then
            return abortNow g
      checkRest := checkRest.extract need checkRest.size
    for cid in exileSymIds do
      match g.findObject? cid with
      | some co =>
        if co.zone != .graveyard p || !isDiscardableCard co then
          return abortNow g
      | none => return abortNow g
  let mut g := g
  let counterPlan : SourceCounterPlan := {
    removeIndestructible
    removePlusOnes? := if removePlusOnesCount > 0 then some removePlusOnesCount else none
    logZeroPlusOnes := false
    crewPower?
    crewIds
    crewSourceLabel := oname
    putSelfCounter? := putSelfCounterOnSource?
  }
  if counterPlan.hasAny then
    match g.paySourceCounterSteps p id (some id) counterPlan with
    | .done g' => g := g'
    | .failed g' _ => return abortNow g'
    | .paused g' rem =>
      g := g'.chainWork
        (.finishActivateManaAbilityPicks p id oname mana picks costIds tap sacrificeSelf
          activatedIdx restriction damageYou isMountain prevPending
          exileSelf powerUp exhaust riders exileFromZone? discardSelf exileSymIds extraEffect?
          rem.removeIndestructible (rem.removePlusOnes?.getD 0) rem.crewIds rem.putSelfCounter? rem.crewPower? keepUntilEot untap)
      return (g, false)
  let mut rest := costIds
  for i in [0:picks.size] do
    if g.over || !g.stillInGame p then
      return abortNow g
    let some pick := picks[i]? | continue
    let need := manaPickSliceCount g pick rest
    let slice := rest.extract 0 need
    rest := rest.extract need rest.size
    if i > 0 then
      if pick == .custom .forage then
        if !manaForageSliceOk g p id sacOrExileSelf (exileFromZone? == some .graveyard) slice then
          return abortNow g
      else
        for cid in slice do
          let ok :=
            match g.findObject? cid with
            | some co =>
              g.costPickAllows p (some id) pick co
                (tapSource := tap) (sacrificeOrExileSource := sacOrExileSelf)
                (discardOrExileHandSource := discOrExileHand)
                (exileGraveyardSource := exileFromZone? == some .graveyard)
                (untapSource := untap)
            | none => false
          if !ok then
            return abortNow g
    let isBfSacPick := pick.isBfSacRemoval
    if (tap || untap) && !sacOrExileSelf && isBfSacPick && slice.contains id then
      let needTapHere := tap && !manaSourceTapPaidSinceCkpt g p id
      let needUntapHere := untap && !manaSourceUntapPaidSinceCkpt g p id
      if needTapHere || needUntapHere then
        if let some cur := g.findObject? id then
          if cur.isOnBattlefield && g.controlledBy cur p then
            if needUntapHere && needTapHere && cur.status.tapped then
              if !g.canPayBothTapAndUntapSelf cur then return abortNow g
              g := g.untapPermanent cur (logUntap := false) (cause := some (.costPayment .untap p (some id)))
              if let .chooseReplacement .. := g.pending then
                let remPicks := picks.extract i picks.size
                let remIds := slice ++ rest
                g := g.chainWork
                  (.finishActivateManaAbilityPicks p id oname mana remPicks remIds tap sacrificeSelf
                    activatedIdx restriction damageYou isMountain prevPending
                    exileSelf powerUp exhaust riders exileFromZone? discardSelf exileSymIds extraEffect?
                    (keepUntilEot := keepUntilEot) (untap := untap))
                return (g, false)
              match g.findObject? id with
              | some cur2 =>
                if !cur2.isOnBattlefield || !g.controlledBy cur2 p || cur2.status.tapped then
                  return abortNow g
                g := g.becomeTapped cur2 (cause := some (.costPayment .tap p (some id)))
              | none => return abortNow g
            else
              if needTapHere then
                if cur.status.tapped then return abortNow g
                g := g.becomeTapped cur (cause := some (.costPayment .tap p (some id)))
              if needUntapHere then
                match g.findObject? id with
                | some cur2 =>
                  if !g.canUntapSelfForCost cur2 then return abortNow g
                  g := g.untapPermanent cur2 (logUntap := false) (cause := some (.costPayment .untap p (some id)))
                  if let .chooseReplacement .. := g.pending then
                    let remPicks := picks.extract i picks.size
                    let remIds := slice ++ rest
                    g := g.chainWork
                      (.finishActivateManaAbilityPicks p id oname mana remPicks remIds tap sacrificeSelf
                        activatedIdx restriction damageYou isMountain prevPending
                        exileSelf powerUp exhaust riders exileFromZone? discardSelf exileSymIds extraEffect?
                        (keepUntilEot := keepUntilEot) (untap := untap))
                    return (g, false)
                | none => return abortNow g
    let (g', pickPaid) := g.payCostPickItemsCheckedCore p (some id) (some id) pick slice
    g := g'
    if let .chooseReplacement .. := g.pending then
      let remPicks := picks.extract (i + 1) picks.size
      g := g.chainWork
        (.finishActivateManaAbilityPicks p id oname mana remPicks rest tap sacrificeSelf
          activatedIdx restriction damageYou isMountain prevPending
          exileSelf powerUp exhaust riders exileFromZone? discardSelf exileSymIds extraEffect?
          (keepUntilEot := keepUntilEot) (untap := untap))
      return (g, false)
    if !pickPaid then
      return abortNow g
  for j in [0:exileSymIds.size] do
    if g.over || !g.stillInGame p then
      return abortNow g
    let some cid := exileSymIds[j]? | continue
    match g.findObject? cid with
    | some card =>
      if card.zone != .graveyard p || !isDiscardableCard card then
        return abortNow g
      let msg := s!"{g.playerName p} exiles {g.name card} from their graveyard"
      g := (g.move cid .exile none (cause := some (.costPayment .exile p (some id)))).1
      if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
        let remSyms := exileSymIds.extract (j + 1) exileSymIds.size
        g := g.chainWork (.finishPostStep (.logExiledIfInExile cid msg))
        g := g.chainWork
          (.finishActivateManaAbilityPicks p id oname mana #[] #[] tap sacrificeSelf
            activatedIdx restriction damageYou isMountain prevPending
            exileSelf powerUp exhaust riders exileFromZone? discardSelf remSyms extraEffect?
            false 0 #[] none none keepUntilEot untap)
        return (g, false)
      if (g.followMovedToZone? cid (· == .exile)).isSome then
        g := g.logMsg msg
    | none =>
      return abortNow g
  if g.over || !g.stillInGame p then
    return abortNow g
  let tapNeeded := tap && !manaSourceTapPaidSinceCkpt g p id
  let untapNeeded := untap && !manaSourceUntapPaidSinceCkpt g p id
  if tapNeeded || untapNeeded then
    match g.findObject? id with
    | some cur =>
      if !cur.isOnBattlefield || !g.controlledBy cur p then
        return abortNow g
      if untapNeeded && tapNeeded && cur.status.tapped then
        if !g.canPayBothTapAndUntapSelf cur then
          return abortNow g
        g := g.untapPermanent cur (logUntap := false) (cause := some (.costPayment .untap p (some id)))
        if let .chooseReplacement .. := g.pending then
          g := g.chainWork
            (.finishActivateManaAbilityPicks p id oname mana #[] #[] tap sacrificeSelf
              activatedIdx restriction damageYou isMountain prevPending
              exileSelf powerUp exhaust riders exileFromZone? discardSelf #[] extraEffect?
              false 0 #[] none none keepUntilEot untap)
          return (g, false)
        match g.findObject? id with
        | some cur2 =>
          if !cur2.isOnBattlefield || !g.controlledBy cur2 p || cur2.status.tapped then
            return abortNow g
          g := g.becomeTapped cur2 (cause := some (.costPayment .tap p (some id)))
        | none => return abortNow g
      else
        if tapNeeded then
          if cur.status.tapped then
            return abortNow g
          g := g.becomeTapped cur (cause := some (.costPayment .tap p (some id)))
        if untapNeeded then
          match g.findObject? id with
          | some cur2 =>
            if !g.canUntapSelfForCost cur2 then
              return abortNow g
            g := g.untapPermanent cur2 (logUntap := false) (cause := some (.costPayment .untap p (some id)))
            if let .chooseReplacement .. := g.pending then
              g := g.chainWork
                (.finishActivateManaAbilityPicks p id oname mana #[] #[] tap sacrificeSelf
                  activatedIdx restriction damageYou isMountain prevPending
                  exileSelf powerUp exhaust riders exileFromZone? discardSelf #[] extraEffect?
                  false 0 #[] none none keepUntilEot untap)
              return (g, false)
          | none => return abortNow g
    | none =>
      return abortNow g
  let srcSnap : EventObject :=
    match g.findObject? id with
    | some src => g.snapshot src
    | none => (g.lastKnownBefore? id).getD default
  let remKind? : Option SourceRemovalKind :=
    if sacrificeSelf then some .sacrificeBf
    else if exileSelf then some .exileBf
    else if exileFromZone? == some .hand then some .exileHand
    else if exileFromZone? == some .graveyard then some .exileGraveyard
    else if discardSelf then some (.discardHand false)
    else none
  if let some remKind := remKind? then
    let (g', ok) := g.paySourceZoneRemoval p id (some id) remKind
    if !ok then
      return abortNow g'
    g := g'
    if let .chooseReplacement .. := g.pending then
      g := g.chainWork
        (.finishActivateManaAbilityPostSac p id oname srcSnap mana tap activatedIdx
          restriction damageYou isMountain prevPending powerUp exhaust riders extraEffect? keepUntilEot untap)
      return (g, false)
  return (g.finishActivateManaAbilityPostSacWith drain p id oname srcSnap mana tap activatedIdx
    restriction damageYou isMountain prevPending powerUp exhaust riders
    (extraEffect? := extraEffect?) (keepUntilEot := keepUntilEot) (wasPaused := wasPaused)
    (untap := untap), false)

/-- Execute the remaining `picks`, `exileSymIds`, `{T}`/`{Q}`, and self-removal steps
of a mana ability before `finishActivateManaAbilityPostSacWith`, chaining
continuations if any cost step pauses on `Pending.chooseReplacement`. -/
def finishActivateManaAbilityPicksWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (id : ObjectId) (oname : String)
    (mana : Array ManaType) (picks : Array CostPick) (costIds : Array ObjectId)
    (tap sacrificeSelf : Bool) (activatedIdx : Option Nat) (restriction : Option ManaSpendRestriction)
    (damageYou : Nat) (isMountain : Bool) (prevPending : Pending)
    (exileSelf : Bool := false) (powerUp : Bool := false) (exhaust : Bool := false)
    (riders : Array SpellRiderSpec := #[])
    (exileFromZone? : Option ZoneKind := none) (discardSelf : Bool := false)
    (exileSymIds : Array ObjectId := #[]) (extraEffect? : Option Effect := none)
    (removeIndestructible : Bool := false) (removePlusOnesCount : Nat := 0)
    (crewIds : Array ObjectId := #[]) (putSelfCounterOnSource? : Option CounterKind := none)
    (crewPower? : Option Nat := none)
    (keepUntilEot : Bool := false)
    (wasPaused : Bool := true)
    (untap : Bool := false) : Game :=
  (finishActivateManaAbilityPicksCore g drain p id oname mana picks costIds tap sacrificeSelf
    activatedIdx restriction damageYou isMountain prevPending
    (exileSelf := exileSelf) (powerUp := powerUp) (exhaust := exhaust) (riders := riders)
    (exileFromZone? := exileFromZone?) (discardSelf := discardSelf)
    (exileSymIds := exileSymIds) (extraEffect? := extraEffect?)
    (removeIndestructible := removeIndestructible) (removePlusOnesCount := removePlusOnesCount)
    (crewIds := crewIds) (putSelfCounterOnSource? := putSelfCounterOnSource?)
    (crewPower? := crewPower?) (keepUntilEot := keepUntilEot)
    (wasPaused := wasPaused) (untap := untap)).1

/-- Validate tap/untap/summoning-sickness, battlefield/non-battlefield proposal
reservations, activation rules (when `checkFull` is true), and
story/indestructible counter reservations for `d` on `o` (CR 107.6 / 302.6 / 602.5a / 605.3).
Shared by `activateManaAbilityWith` and `tapForManaWith`'s error-reporting fallback. -/
private def validateManaAbilityCostReservations (g : Game) (p : PlayerId) (o : GameObject)
    (d : ManaAbilityDef) (sinceIdx : Nat) (propBfRemReserved : Array ObjectId)
    (propNonBfReserved : Array ObjectId := #[]) (checkFull : Bool := true) :
    Except String Unit := do
  let id := o.id
  let oname := g.name o
  if d.tap && !d.untap && o.status.tapped then
    throw s!"{oname} is already tapped"
  if d.tap then
    if let some prop := g.proposedSpell then
      if prop.tapSource && prop.sourceId == some id &&
          !g.sourceTappedForCost id (some prop.spellId) sinceIdx then
        throw s!"{oname} is needed to pay \{T}"
      if prop.teamworkCreatures.contains id then
        throw s!"{oname} is already chosen to tap for teamwork"
  if d.untap then
    if !d.tap && !o.status.tapped then
      throw s!"{oname} is already untapped (CR 107.6)"
    if g.hostCantBecomeUntapped o then
      throw s!"{oname} can't become untapped"
    if o.status.stun > 0 && g.cantRemoveCounterFrom o .stun then
      throw s!"{oname}'s stun counter can't be removed to pay \{Q}"
    if d.tap && o.status.tapped && o.status.stun > 0 then
      throw s!"{oname} can't both untap and tap while it has a stun counter (CR 122.1d)"
    if let some prop := g.proposedSpell then
      if prop.untapSource && prop.sourceId == some id && o.status.stun == 0 &&
          !prop.untapSourcePaid then
        throw s!"{oname} is needed to pay \{Q}"
  if (d.tap || d.untap) && g.hasSummoningSickness o && !(g.isCreature o && g.activatesAsThoughHaste p) then
    throw s!"{oname} has summoning sickness (CR 302.6)"
  if d.exertSelf && !o.isOnBattlefield then
    throw s!"{oname} isn't on the battlefield and can't be exerted (CR 701.43c)"
  if checkFull && d.sacrificeSelf && g.cantSacrificeObject p o then
    throw s!"You can't sacrifice {oname}"
  if (d.sacrificeSelf || d.exileSelf) && propBfRemReserved.contains id then
    throw s!"{oname} is needed on the battlefield for the proposed spell or ability"
  if checkFull && (d.discardSelf || d.exileSelfFromHand) && propNonBfReserved.contains id then
    throw s!"{oname} is needed in your hand for the proposed spell or ability"
  if checkFull && d.exileSelfFromGraveyard && propNonBfReserved.contains id then
    throw s!"{oname} is needed in your graveyard for the proposed spell or ability"
  if checkFull then
    g.validateActivationRules p o d.ability d.activatedIdx (isMana := true)
  if d.removeStoryCounter then
    if checkFull && o.status.story == 0 then
      throw s!"{oname} doesn't have a story counter to remove"
    if let some prop := g.proposedSpell then
      if prop.sourceId == some id && prop.activation.any (·.cost.removeStoryCounter) &&
          !g.sourceCounterCostPaidFor id (some prop.spellId) .removeCounters (some .story) sinceIdx &&
          o.status.story ≤ 1 then
        throw s!"{oname}'s story counter is needed for the proposed ability"
  if d.removeIndestructibleCounter then
    if checkFull && o.status.indestructibleCounters == 0 then
      throw s!"{oname} doesn't have an indestructible counter to remove"
    if let some prop := g.proposedSpell then
      if prop.sourceId == some id && prop.activation.any (·.cost.removeIndestructibleCounter) &&
          !g.sourceCounterCostPaidFor id (some prop.spellId) .removeCounters (some .indestructible) sinceIdx &&
          o.status.indestructibleCounters ≤ 1 then
        throw s!"{oname}'s indestructible counter is needed for the proposed ability"
  if d.removeChargeCounter then
    if checkFull && o.status.charge == 0 then
      throw s!"{oname} doesn't have a charge counter to remove"
    if let some prop := g.proposedSpell then
      if prop.sourceId == some id && prop.activation.any (·.cost.removesCounterFromSelf .charge) &&
          !g.sourceCounterCostPaidFor id (some prop.spellId) .removeCounters (some .charge) sinceIdx &&
          o.status.charge ≤ 1 then
        throw s!"{oname}'s charge counter is needed for the proposed ability"

  if checkFull then
    for (k, n) in d.payPlayerCounters do
      if !g.canPayPlayerCounters p k n then
        throw s!"{g.playerName p} cannot pay {k.countersPhrase n}"
    if let some k := d.putSelfCounterOnSource? then
      if g.cantPutCountersOn o k 1 then
        throw s!"Counters can't be put on {oname}"

private structure ManaAbilityModeResolved where
  restriction : Option ManaSpendRestriction
  riders : Array SpellRiderSpec
  damageYou : Nat
  extraEffect? : Option Effect
  removePlusOnesCount : Nat
  keepUntilEot : Bool

@[noinline] private def resolveManaAbilityMode (g : Game) (p : PlayerId) (o : GameObject)
    (oname : String) (d : ManaAbilityDef) (mana : Array ManaType)
    (costPaidIds : Array ObjectId := #[]) (tapXCount : Option Nat := none) :
    Except String ManaAbilityModeResolved := do
  let maxX := if d.removeAnyNumberPlusOne && o.isOnBattlefield then o.status.plusOnePlusOne else 0
  let findModeX (mode : Effect) : Option (Nat × ManaAbilityMode) :=
    if d.removeAnyNumberPlusOne then
      (List.range (maxX + 1)).findSome? fun x =>
        let m := evalActivatedManaMode g o p mode (chosenX := x)
        if m.output?.any (·.allows mana) then some (x, m) else none
    else
      let m := evalActivatedManaMode g o p mode (chosenX := tapXCount.getD 0)
      if m.output?.any (·.allows mana) then some (0, m) else none
  if !d.modeChoices.isEmpty then
    let rawModes := d.ability.allModes
    if !mana.isEmpty then
      match rawModes.findSome? findModeX with
      | some (x, m) =>
        return { restriction := m.restriction, riders := m.riders, damageYou := m.damageYou,
                 extraEffect? := none, removePlusOnesCount := x, keepUntilEot := m.keepUntilEndOfTurn }
      | none => throw s!"{oname}'s mana ability can't add that mana"
    else
      match d.modeChoices.find? (·.output?.isNone) with
      | some m =>
        return { restriction := none, riders := #[], damageYou := 0,
                 extraEffect? := some m.effect, removePlusOnesCount := 0, keepUntilEot := false }
      | none =>
        match rawModes.findSome? findModeX with
        | some (x, m) =>
          return { restriction := m.restriction, riders := m.riders, damageYou := m.damageYou,
                   extraEffect? := none, removePlusOnesCount := x, keepUntilEot := m.keepUntilEndOfTurn }
        | none => throw s!"{oname}'s mana ability can't add that mana"
  else if let some eff := d.extraEffect? then
    if !d.output.allows mana then
      throw s!"{oname}'s mana ability can't add that mana"
    return { restriction := d.restriction, riders := d.riders, damageYou := d.damageYou,
             extraEffect? := some eff, removePlusOnesCount := 0, keepUntilEot := d.keepUntilEndOfTurn }
  else if d.removeAnyNumberPlusOne then
    match findModeX d.ability.effect with
    | some (x, m) =>
      return { restriction := m.restriction, riders := m.riders, damageYou := m.damageYou,
               extraEffect? := none, removePlusOnesCount := x, keepUntilEot := m.keepUntilEndOfTurn }
    | none => throw s!"{oname}'s mana ability can't add that mana"
  else
    let out :=
      match tapXCount with
      | some x =>
        ((evalActivatedManaMode g o p d.ability.effect (chosenX := x) (costPaidIds := costPaidIds)).output?).getD (.fixed #[])
      | none =>
        if costPaidIds.isEmpty then d.output
        else ((evalActivatedManaMode g o p d.ability.effect (chosenX := 0) (costPaidIds := costPaidIds)).output?).getD d.output
    if !out.allows mana then
      throw s!"{oname}'s mana ability can't add that mana"
    return { restriction := d.restriction, riders := d.riders, damageYou := d.damageYou,
             extraEffect? := none, removePlusOnesCount := 0, keepUntilEot := d.keepUntilEndOfTurn }

@[noinline] private def validateManaAbilityPickIds (g : Game) (p : PlayerId) (id : ObjectId)
    (oname : String) (d : ManaAbilityDef) (costIds : Array ObjectId)
    (propTapReserved propUntapReserved propBfRemReserved propNonBfReserved : Array ObjectId) :
    Except String (Array ObjectId × Array ObjectId × Array ObjectId × Array ObjectId) := do
  let sacOrExileSelf := d.sacrificeSelf || d.exileSelf
  let discOrExileHand := d.discardSelf || d.exileSelfFromHand
  let exileGy := d.exileSelfFromGraveyard
  if !g.costPicksPayable p (some id) d.picks
      (tapSource := d.tap) (sacrificeOrExileSource := sacOrExileSelf)
      (discardOrExileHandSource := discOrExileHand)
      (exileGraveyardSource := exileGy)
      (untapSource := d.untap) then
    throw s!"{oname}'s ability has a cost that can't be paid"
  if costIds.toList.eraseDups.length != costIds.size then
    throw s!"Choose what to {String.intercalate " and " (d.picks.map (·.phrase)).toList}"
  let mut checkRest := costIds
  let mut consumed : Nat := 0
  for pick in d.picks do
    let need := manaPickSliceCount g pick checkRest
    if checkRest.size < need then
      throw s!"Choose what to {String.intercalate " and " (d.picks.map (·.phrase)).toList}"
    let slice := checkRest.extract 0 need
    let isTapPick := pick.isTapPick
    let isUntapPick := pick.isUntapPick
    let isBfRemPick := pick.isBfSacRemoval
    let isNonBfRemPick := pick.isNonBfRemoval
    if pick == .custom .forage then
      if !manaForageSliceOk g p id sacOrExileSelf exileGy slice then
        throw "To forage, exile three cards from your graveyard or sacrifice a Food (CR 701.61a)"
    if let some minMv := pick.collectEvidenceMinMv? then
      let totalMv := slice.foldl (fun s cid => s + ((g.findObject? cid).map g.objectManaValue).getD 0) 0
      if totalMv < minMv || (minMv > 0 && slice.isEmpty) then
        throw s!"Collect evidence {minMv} requires cards with total mana value {minMv} or greater (got {totalMv}; CR 701.59a)"
    for cid in slice do
      let some co := g.findObject? cid | throw "no such object"
      if !g.costPickAllows p (some id) pick co
          (tapSource := d.tap) (sacrificeOrExileSource := sacOrExileSelf)
          (discardOrExileHandSource := discOrExileHand)
          (exileGraveyardSource := exileGy)
          (untapSource := d.untap) then
        throw s!"{g.name co} can't be used to {pick.phrase}"
      if isTapPick && propTapReserved.contains cid then
        throw s!"{g.name co} is already reserved to tap for the proposed spell or ability"
      if isUntapPick && co.status.stun == 0 && propUntapReserved.contains cid then
        throw s!"{g.name co} is already reserved to untap for the proposed ability"
      if isBfRemPick && co.isOnBattlefield && propBfRemReserved.contains cid then
        throw s!"{g.name co} is needed on the battlefield for the proposed spell or ability"
      if isNonBfRemPick && !co.isOnBattlefield && propNonBfReserved.contains cid then
        throw s!"{g.name co} is needed for the proposed ability"
    consumed := consumed + need
    checkRest := checkRest.extract need checkRest.size
  let pickIds := costIds.extract 0 consumed
  let extraCostIds := checkRest
  if d.crewPower?.isNone && d.exileManaSymbols?.isNone && d.tapObjectsXPred?.isNone && !extraCostIds.isEmpty then
    throw s!"Choose what to {String.intercalate " and " (d.picks.map (·.phrase)).toList}"
  let (crewIds, exileSymIds, tapXIds) ←
    match d.crewPower?, d.exileManaSymbols?, d.tapObjectsXPred? with
    | some _, none, _ => pure (extraCostIds, #[], #[])
    | none, some _, _ => pure (#[], extraCostIds, #[])
    | none, none, some _ => pure (#[], #[], extraCostIds)
    | some _, some _, _ =>
      let mut cs : Array ObjectId := #[]
      let mut es : Array ObjectId := #[]
      for cid in extraCostIds do
        let some co := g.findObject? cid | throw "no such object"
        if co.zone == .graveyard p then
          es := es.push cid
        else
          cs := cs.push cid
      pure (cs, es, #[])
    | none, none, none => pure (#[], #[], #[])
  if let some crewN := d.crewPower? then
    let mut crewPow : Int := 0
    for cid in crewIds do
      let some co := g.findObject? cid | throw "no such object"
      if ((d.crewExcludesSelf || d.tap) && cid == id) || !co.isOnBattlefield || !g.controlledBy co p ||
          !g.isCreature co || co.status.tapped then
        throw s!"{g.name co} can't be tapped to pay {oname}'s crew cost"
      if propTapReserved.contains cid then
        throw s!"{g.name co} is already reserved to tap for the proposed spell or ability"
      crewPow := crewPow + g.effectiveCrewPowerInt co id
    if crewPow < Int.ofNat crewN then
      throw s!"Tap creatures with total power {crewN} or more to activate {oname}"
  if let some (col?, minSyms, pred) := d.exileManaSymbols? then
    let mut symTotal : Nat := 0
    for cid in exileSymIds do
      let some co := g.findObject? cid | throw "no such object"
      if (d.exileSelfFromGraveyard && cid == id) || !g.exileManaSymbolsCardOk p id col? pred co then
        throw s!"{g.name co} can't be exiled to pay {oname}'s ability cost"
      if propNonBfReserved.contains cid then
        throw s!"{g.name co} is needed in your graveyard for the proposed spell or ability"
      symTotal := symTotal + g.manaSymbolsCountFor co col?
    if (minSyms > 0 && exileSymIds.isEmpty) || symTotal < minSyms then
      throw s!"Exile cards from your graveyard with at least {minSyms} matching mana symbols to activate {oname}"
  if let some tapPred := d.tapObjectsXPred? then
    let env : EvalEnv := { controller := p, sourceId := some id }
    for cid in tapXIds do
      let some co := g.findObject? cid | throw "no such object"
      if (d.tap && cid == id) || !co.isOnBattlefield || !g.controlledBy co p ||
          co.status.tapped || !EvalExpr.evalObjectPred g env (.live co) tapPred then
        throw s!"{g.name co} can't be tapped to pay {oname}'s ability cost"
      if propTapReserved.contains cid then
        throw s!"{g.name co} is already reserved to tap for the proposed spell or ability"
  return (pickIds, crewIds, exileSymIds, tapXIds)

@[noinline] private def runActivateManaAbilityBody (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (id : ObjectId) (oname : String) (d : ManaAbilityDef)
    (mana : Array ManaType) (pickIds crewIds exileSymIds tapXIds : Array ObjectId)
    (spentUnits? : Option (Array ManaUnit)) (extraManaLife : Nat) (res : ManaAbilityModeResolved)
    (isMountain : Bool) (prevPending : Pending) : Except String Game := do
  let mut g := g
  if (d.isForecast || d.revealSelf) && (g.findObject? id).any (fun o => o.zone == .hand o.owner) then
    g := (g.record (GameEvent.revealed g.turnNumber p #[id]
      (cause := some (.gameRule .abilityActivated)))).logMsg
      s!"{g.playerName p} reveals {oname} from their hand"
    if d.isForecast && !g.hasActiveForecastReveal id then
      g := g.createEffect (.gameRule (.cardRevealedInHand id) (.untilLeaveHandOrNonUpkeep id))
        (cause := some (.gameRule .abilityActivated))
  if let some spentUnits := spentUnits? then
    g := g.record (GameEvent.manaSpent g.turnNumber p spentUnits (some id)
      (cause := some (.costPayment .mana p (some id))))
  g ← g.payLifeCost p (d.payLife + extraManaLife) (forObject := some id)
  for (k, n) in d.payPlayerCounters do
    g ← g.payPlayerCountersCost p k n (forObject := some id)
  for cid in tapXIds do
    match g.findObject? cid with
    | some cur =>
      if !cur.isOnBattlefield || !g.controlledBy cur p || cur.status.tapped then
        throw s!"{g.name cur} can't be tapped to pay {oname}'s ability cost"
      g := g.becomeTapped cur (cause := some (.costPayment .tap p (some id)))
      g := g.logMsg s!"{g.playerName p} taps {g.name cur} for {oname}"
    | none => throw "no such object"
  let remPlusOnes := if d.removeAnyNumberPlusOne then res.removePlusOnesCount else 0
  let counterPlan : SourceCounterPlan := {
    removeStory := d.removeStoryCounter
    removeIndestructible := d.removeIndestructibleCounter
    removeCharge := d.removeChargeCounter
    removePlusOnes? := if remPlusOnes > 0 then some remPlusOnes else none
    logZeroPlusOnes := false
    crewPower? := d.crewPower?
    crewIds
    crewSourceLabel := oname
    exertSelf := d.exertSelf
    putSelfCounter? := d.putSelfCounterOnSource?
  }
  if counterPlan.hasAny then
    match g.paySourceCounterSteps p id (some id) counterPlan with
    | .done g' => g := g'
    | .failed _ err => throw err
    | .paused g' rem =>
      g := g'.chainWork
        (.finishActivateManaAbilityPicks p id oname mana d.picks pickIds d.tap d.sacrificeSelf
          d.activatedIdx res.restriction res.damageYou isMountain prevPending
          d.exileSelf d.isPowerUp d.isExhaust res.riders d.exileFromZone? d.discardSelf exileSymIds res.extraEffect?
          rem.removeIndestructible (rem.removePlusOnes?.getD 0) rem.crewIds rem.putSelfCounter? rem.crewPower? res.keepUntilEot d.untap)
      return g
  let (gAfter, cleanSyncAbort) :=
    finishActivateManaAbilityPicksCore g drain p id oname mana d.picks pickIds d.tap d.sacrificeSelf
      d.activatedIdx res.restriction res.damageYou isMountain prevPending
      (exileSelf := d.exileSelf) (powerUp := d.isPowerUp) (exhaust := d.isExhaust) (riders := res.riders)
      (exileFromZone? := d.exileFromZone?) (discardSelf := d.discardSelf)
      (exileSymIds := exileSymIds) (extraEffect? := res.extraEffect?)
      (keepUntilEot := res.keepUntilEot) (wasPaused := false) (untap := d.untap)
  if cleanSyncAbort then
    throw s!"{oname}'s ability has a cost that can't be paid"
  return gAfter

/-- Activate mana ability `idx` of `id` (CR 605.3), adding `mana`, paying
choice costs with `costIds` in order. The mana is added immediately; the
ability doesn't use the stack (CR 605.3b). -/
def activateManaAbilityWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (id : ObjectId) (idx : Nat)
    (mana : Array ManaType) (costIds : Array ObjectId := #[]) : Except String Game := do
  if !g.canActivateManaAbility p then
    throw "You can't activate a mana ability now (CR 605.3a)"
  let some o := g.findObject? id | throw "no such object"
  let oname := g.name o
  let some d := (g.manaAbilityDefs o)[idx]? | throw s!"{oname} has no such mana ability"
  if d.hasUnmodeledCostItem then
    throw s!"{oname}'s ability has a cost that can't be paid"
  g.validateActivationZone p o d.ability (isMana := true)
  let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
  let propTapReserved : Array ObjectId :=
    match g.proposedSpell with
    | some prop => g.proposedTapReservedIds prop sinceIdx
    | none => #[]
  let propUntapReserved : Array ObjectId :=
    match g.proposedSpell with
    | some prop => g.proposedUntapReservedIds prop sinceIdx
    | none => #[]
  let propBfRemReserved : Array ObjectId :=
    match g.proposedSpell with
    | some prop => g.proposedBattlefieldRemovalReservedIds prop sinceIdx
    | none => #[]
  let propNonBfReserved : Array ObjectId :=
    match g.proposedSpell with
    | some prop => proposedNonBfRemovalReservedIds prop
    | none => #[]
  validateManaAbilityCostReservations g p o d sinceIdx propBfRemReserved propNonBfReserved (checkFull := true)
  let (pickIds, crewIds, exileSymIds, tapXIds) ←
    validateManaAbilityPickIds g p id oname d costIds propTapReserved propUntapReserved propBfRemReserved propNonBfReserved
  let tapXCount := if d.tapObjectsXPred?.isSome then some tapXIds.size else none
  let res ← resolveManaAbilityMode g p o oname d mana (costPaidIds := pickIds) (tapXCount := tapXCount)
  if d.removeAnyNumberPlusOne && res.removePlusOnesCount > 0 then
    if o.status.plusOnePlusOne < res.removePlusOnesCount then
      throw s!"{oname} doesn't have {res.removePlusOnesCount} +1/+1 counters"
    if let some prop := g.proposedSpell then
      if prop.sourceId == some id && prop.removePlusOneX &&
          !g.sourceCounterCostPaidFor id (some prop.spellId) .removeCounters (some .plusOnePlusOne) sinceIdx then
        let req := ((g.findObject? prop.spellId).bind (·.chosenX)).getD 0
        if o.status.plusOnePlusOne < res.removePlusOnesCount + req then
          throw s!"{oname}'s +1/+1 counters are needed for the proposed ability"
  let some pl := g.findPlayer? p | throw "Unknown player"
  let effCost := g.manaAbilityEffectiveCost p o d
  if effCost.containsX then
    throw s!"{pl.name} cannot pay {effCost}"
  let abSpend := g.withSpendAsAnyColor p
    { ManaSpend.forAbility (g.types o) (g.supertypes o) (g.subtypes o) (sourceOnBattlefield := o.isOnBattlefield) (sourceIsColorless := (g.colors o).isColorless) with
      spendAsAnyColor := d.ability.spendManaAsAnyColor } (forSource? := some id)
  let (spentUnits?, extraManaLife) ←
    if effCost.includesManaPayment then
      match pl.manaPool.payUnits? effCost abSpend with
      | some (_, spentUnits) => pure (some spentUnits, 0)
      | none =>
        if g.costHasLifePayableSymbol p effCost then
          let availLife :=
            if pl.life > Int.ofNat d.payLife then (pl.life - Int.ofNat d.payLife).toNat else 0
          let mut found? : Option (Option (Array ManaUnit) × Nat) := none
          for (extraLife, mc) in g.manaCostLifeVariants p effCost availLife do
            if found?.isNone && (extraLife == 0 || g.canPayLife p (d.payLife + extraLife)) then
              if !mc.includesManaPayment then
                found? := some (none, extraLife)
              else if let some (_, spentUnits) := pl.manaPool.payUnits? mc abSpend then
                found? := some (some spentUnits, extraLife)
          match found? with
          | some res => pure res
          | none => throw s!"{pl.name} cannot pay {effCost}"
        else
          throw s!"{pl.name} cannot pay {effCost}"
    else pure (none, 0)
  if !g.canPayLife p (d.payLife + extraManaLife) then
    throw s!"{pl.name} cannot pay {d.payLife + extraManaLife} life"
  let preTasks := g.tasks
  let prevPending := g.pending
  let isMountain := o.isOnBattlefield && g.hasSubtype o .mountain && d.tap && !mana.isEmpty
  let needsManaCkpt :=
    d.untap || !d.picks.isEmpty || d.removesSource || d.removeStoryCounter ||
      d.removeIndestructibleCounter || d.removeChargeCounter || d.removeAnyNumberPlusOne ||
      d.putSelfCounterOnSource?.isSome || !crewIds.isEmpty || !exileSymIds.isEmpty || !tapXIds.isEmpty ||
      d.isForecast || d.revealSelf
  let hadOuterCkpt := g.hasProposalScope
  let prevTaskBase := g.taskInsertBase
  let (g, stop, _) ← g.withProtectedTaskPrefixM fun g => do
    let mut g := g
    if needsManaCkpt then
      g := g.pushProposalScope p (.manaAbility prevPending)
    if hadOuterCkpt then
      g := g.change (.beginProposalAction (.manaAbility (some id)))
    let g1 ← runActivateManaAbilityBody { g with taskInsertBase := some g.tasks.size }
      drain p id oname d mana pickIds crewIds exileSymIds tapXIds spentUnits? extraManaLife res isMountain prevPending
    let g2 := { g1 with taskInsertBase := prevTaskBase.map (Game.remapTaskInsertBase preTasks g1.tasks) }
    return (g2, ())
  if !g.over && g.pending == .none && g.afterRandom == .none && !g.sbaPaused then
    return drain g stop
  else
    return g

/-- Tap `id` for `mana` with the best currently usable mana ability that can add
it (CR 605.3). Abilities that need other choices use `activateManaAbilityWith`. -/
def tapForManaWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (id : ObjectId) (mana : ManaType) : Except String Game := do
  let some o := g.findObject? id | throw "no such object"
  let defs := g.manaAbilityDefs o
  let some i :=
    g.manaAbilityIndexForWithDefs o defs mana true (prop? := g.proposedSpell) <|>
      g.manaAbilityIndexForWithDefs o defs mana false (prop? := g.proposedSpell)
    | do
      if let some d := defs.find? (fun d =>
          g.manaAbilityDefUsable p o d && d.picks.isEmpty &&
          !d.fromHand && !d.fromGraveyard && !d.hasExtraInteractiveCost &&
          d.modeChoices.isEmpty && d.extraEffect?.isNone &&
          (d.output.withType mana).isSome) then
        if !g.canActivateManaAbility p then
          throw "You can't activate a mana ability now (CR 605.3a)"
        let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
        let propBfRemReserved : Array ObjectId :=
          match g.proposedSpell with
          | some prop => g.proposedBattlefieldRemovalReservedIds prop sinceIdx
          | none => #[]
        validateManaAbilityCostReservations g p o d sinceIdx propBfRemReserved (checkFull := false)
        let effCost := g.manaAbilityEffectiveCost p o d
        if effCost.includesManaPayment || effCost.containsX then
          throw s!"{g.playerName p} cannot pay {effCost}"
      if defs.any (fun d =>
          d.ability.condition? == some ActivatedAbility.condEnteredThisTurnOrControlBasicLand &&
          (d.output.withType mana).isSome) && !g.canUseEnteredOrBasicAdd o then
        throw s!"{g.nameWithToken o}'s colored mana ability can be activated only if this land entered this turn or if you control a basic land"
      throw s!"{g.nameWithToken o} cannot produce {mana}"
  let some d := defs[i]? | throw s!"{g.nameWithToken o} cannot produce {mana}"
  let some added := d.output.withType mana | throw s!"{g.nameWithToken o} cannot produce {mana}"
  g.activateManaAbilityWith drain p id i added

/-- Channel special mana ability: pay `amount` life to add `amount` `{C}` (CR 605.3). -/
def payLifeForColorlessMana (g : Game) (p : PlayerId) (amount : Nat := 1) : Except String Game := do
  if amount == 0 then
    throw "Must pay at least 1 life"
  if !g.canActivateManaAbility p then
    throw "You can't activate a mana ability now (CR 605.3a)"
  if !g.playerCanPayLifeForColorlessAsManaAbility p then
    throw "You don't have an active effect allowing you to pay life for {C}"
  if !g.canPayLife p amount then
    throw s!"{g.playerName p} cannot pay {amount} life"
  let g ← g.payLifeCost p amount (cause := some (.costPayment .life p none))
  let units : Array ManaUnit := Array.replicate amount { mana := .colorless }
  let g := g.addManaUnits p units (cause := some (.gameRule .abilityActivated))
  return g.logMsg s!"{g.playerName p} pays {amount} life to add {amount} \{C}"

end Game
end Mtg.Engine
