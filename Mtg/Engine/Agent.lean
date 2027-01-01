import Mtg.Engine.Game

/-!
# Demonstration agent

A deterministic heuristic used by `Mtg.Demo` and compile-time smoke tests
to exercise the engine without a human at the console.
-/

namespace Mtg.Engine.Agent

open Mtg.Engine
open Mtg.Engine.Game

/-- Convert a planned `(source, choice)` into its concrete engine `Action`. -/
private def actionOfTapChoice (src : GameObject) (ch : TapManaChoice) : Action :=
  match ch.singleTapType? with
  | some t => .tapForMana src.id t
  | none => .activateManaAbility src.id ch.abilityIdx ch.actionMana #[]

/-- During CR 601.2g, tap sources until the locked-in cost is payable, then pay.
Only mana that can be spent on the pending payment is considered (CR 106.6).
Noncreatures are tapped before creatures when both help. Colorless is
preferred when it can be spent; otherwise colors meet unmet requirements. -/
def chooseManaPayment (g : Game) (p : PlayerId) : Option Action :=
  match g.proposedSpell with
  | none => some .pay
  | some prop =>
    let spend := g.proposedManaSpend prop
    if (g.findPlayer? p).any (·.manaPool.canPay prop.cost (spend := spend)) then
      some .pay
    else
      match g.preferredManaTapChoice p prop with
      | some (src, ch) => some (actionOfTapChoice src ch)
      | none =>
        if prop.waterbendActive && prop.waterbendGenericCap > 0 && prop.cost.genericCount > 0 then
          let wbCand? := (g.permanentsOf p).find? fun o =>
            !o.status.tapped && (g.isArtifact o || g.isCreature o) &&
              !(prop.tapSource && prop.sourceId == some o.id) &&
              !prop.teamworkCreatures.contains o.id
          match wbCand? with
          | some o => some (.choosePermanents #[o.id])
          | none => some .pay
        else if prop.kind == .activatedAbility && prop.activation.any (·.convokeCreatures) &&
            (prop.cost.convokePayOne (ColorSet.ofList Color.all)).isSome then
          let convCand? := (g.permanentsOf p).find? fun o =>
            !o.status.tapped && g.isCreature o &&
              !(prop.tapSource && prop.sourceId == some o.id)
          match convCand? with
          | some o => some (.choosePermanents #[o.id])
          | none => some .pay
        else some .pay

/-- Pay `cost` from the pool if possible; otherwise tap the best usable mana source
that preserves payability of `cost` (including colored, hybrid, and `.combination`
multi-mana abilities), or decline if `cost` cannot be paid. -/
def payManaOrTapFirstSource (g : Game) (p : PlayerId) (cost : ManaCost) : Option Action :=
  let pool := (g.findPlayer? p).map (·.manaPool) |>.getD ManaPool.empty
  if pool.canPay cost (g.withSpendAsAnyColor p {}) then
    some .payGeneric
  else
    match g.planStandaloneManaPayment p cost with
    | some plan =>
      match plan.steps[0]? with
      | some (src, ch) => some (actionOfTapChoice src ch)
      | none => some .payGeneric
    | none => some .decline

/-- Pay `{n}` from the pool if possible; otherwise tap the first mana source. -/
def payGenericOrTapFirstSource (g : Game) (p : PlayerId) (n : Nat) : Option Action :=
  payManaOrTapFirstSource g p (ManaCost.ofGeneric n)

/-- Choose attackers during the declare-attackers step, satisfying goad,
must-attack, flying/attack-tax, and Tomik planeswalker restrictions. -/
private def chooseAttackers (g : Game) (p : PlayerId) : Option Action :=
  let defaultDest := g.opponent p
  let opps := (g.livingOpponents p).filter (fun pl => !g.playerCantAttackTarget p pl.id)
  let freeOpps := opps.filter (fun pl => g.attackTaxPerCreature pl.id == 0)
  let legalPwFor (plId : PlayerId) (usedTomik : Array ObjectId) : Option GameObject :=
    (g.permanentsOf plId).find? fun pw =>
      g.isPlaneswalker pw &&
        !(g.cantAttackJace p pw) &&
        !(g.planeswalkerAttackedByOneAtMost pw && usedTomik.contains pw.id)
  let pickDestFor (o : GameObject) (usedTomik : Array ObjectId) :
      Option (PlayerId × Option ObjectId) :=
    let reqPw? := (g.requiredAttackObjects o).findSome? fun pwId =>
      match g.findObject? pwId with
      | some pw =>
        let pwCtrl := (g.controllerOf pw).getD pw.owner
        if pw.isOnBattlefield && g.isPlaneswalker pw && g.isLivingOpponentOf p pwCtrl &&
            !g.playerCantAttackTarget p pwCtrl true && !g.cantAttackJace p pw &&
            !(g.planeswalkerAttackedByOneAtMost pw && usedTomik.contains pw.id) then
          some (pwCtrl, some pw.id)
        else none
      | none => none
    if reqPw?.isSome then reqPw?
    else
    let maxSat :=
      if o.status.goadedBy.isEmpty then 0
      else
        freeOpps.foldl (fun best pl =>
          if g.hasFlying o && g.leftoverFlyingRestriction pl.id then best
          else max best (o.status.goadedBy.filter (· != pl.id)).size) 0
    let okPlayer (d : PlayerId) : Bool :=
      !(g.hasFlying o && g.leftoverFlyingRestriction d) &&
        (o.status.goadedBy.isEmpty ||
          (o.status.goadedBy.filter (· != d)).size >= maxSat)
    if maxSat > 0 then
      if freeOpps.any (·.id == defaultDest) && okPlayer defaultDest then
        some (defaultDest, none)
      else
        (freeOpps.find? (fun pl => okPlayer pl.id)).orElse
          (fun _ => opps.find? (fun pl => okPlayer pl.id))
          |>.map (fun pl => (pl.id, none))
    else if freeOpps.any (·.id == defaultDest) && okPlayer defaultDest then
      some (defaultDest, none)
    else
      match freeOpps.find? (fun pl => okPlayer pl.id) with
      | some pl => some (pl.id, none)
      | none =>
        match opps.findSome? (fun pl => (legalPwFor pl.id usedTomik).map (fun pw => (pl.id, some pw.id))) with
        | some res => some res
        | none =>
          if opps.any (·.id == defaultDest) && okPlayer defaultDest then
            some (defaultDest, none)
          else
            (opps.find? (fun pl => okPlayer pl.id)).map (fun pl => (pl.id, none))
  let allCands := g.battlefield.filter g.canAttack
  let ordered :=
    allCands.filter g.mustAttackIfAble ++
      allCands.filter (fun o => !g.mustAttackIfAble o)
  let (chosen, _, _) := ordered.foldl
    (fun (acc : Array (GameObject × PlayerId × Option ObjectId) × Nat × Array ObjectId) o =>
      let (cur, usedTax, usedTomik) := acc
      match pickDestFor o usedTomik with
      | none => acc
      | some (d, pw?) =>
        let addTax := if pw?.isSome then 0 else g.attackTaxPerCreature d
        let nextTax := usedTax + addTax
        if nextTax == 0 || (g.findPlayer? p).any (·.manaPool.canPay (ManaCost.ofGeneric nextTax)) then
          let nextTomik :=
            match pw?.bind g.findObject? with
            | some pw =>
              if g.planeswalkerAttackedByOneAtMost pw then usedTomik.push pw.id
              else usedTomik
            | none => usedTomik
          (cur.push (o, d, pw?), nextTax, nextTomik)
        else acc) (#[], 0, #[])
  let ids := chosen.map (·.1.id)
  let pws := chosen.map (·.2.2)
  if pws.all (·.isNone) && chosen.all (·.2.1 == defaultDest) then
    some (.declareAttackers ids)
  else if pws.all (·.isNone) then
    some (.declareAttackers ids (each := chosen.map (some ·.2.1)))
  else
    some (.declareAttackers ids (each := chosen.map (some ·.2.1)) (planeswalkers := pws))

/-- Sort untapped crew candidates: non-mana creatures first, then highest
`effectiveCrewPower` (CR 702.122a). -/
private def orderedCrewCands (g : Game) (p : PlayerId) (vehicleId : ObjectId)
    (excludeSelf : Bool) (tapSource : Bool) : Array GameObject :=
  let manaSrcs := g.manaSources p
  let filterExclSelf := excludeSelf || tapSource
  ((g.creaturesControlledBy p).filter (fun c =>
    (!filterExclSelf || c.id != vehicleId) && !c.status.tapped)).qsort
    (fun a b =>
      let aNonMana := !manaSrcs.any (·.1.id == a.id)
      let bNonMana := !manaSrcs.any (·.1.id == b.id)
      if aNonMana != bNonMana then aNonMana
      else g.effectiveCrewPower a vehicleId > g.effectiveCrewPower b vehicleId)

/-- Greedily pick tap-pick exclusions for `allPicks` given `crewExcl`, or `none`
when `allPicks` cannot be paid. -/
private def greedyTapExclForPicks (g : Game) (p : PlayerId) (sid? : Option ObjectId)
    (allPicks : Array CostPick) (tapSource sacSrc discSrc : Bool)
    (crewExcl : Array ObjectId) (sacReservedIds : Array ObjectId := #[])
    (untapSource : Bool := false) :
    Option (Array ObjectId) := Id.run do
  let mut usedPicks : Array ObjectId := #[]
  let mut tExcl : Array ObjectId := #[]
  let mut i : Nat := 0
  for pick in allPicks do
    match g.firstPayableCostPickSlice? p sid? (allPicks.extract i allPicks.size)
        (tapSource := tapSource)
        (sacrificeOrExileSource := sacSrc)
        (discardOrExileHandSource := discSrc)
        (used := usedPicks)
        (preTappedIds := crewExcl)
        (sacReservedIds := sacReservedIds)
        (untapSource := untapSource) with
    | some chosen =>
      let sizeOk :=
        match pick with
        | .custom .forage => chosen.size == 1 || chosen.size == 3
        | _ => chosen.size == pick.count
      if !sizeOk then
        return none
      usedPicks := usedPicks ++ chosen
      if pick.isTapPick then
        tExcl := tExcl ++ chosen
    | none =>
      return none
    i := i + 1
  return some tExcl

@[noinline] private def chooseXCostForX (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (x : Nat) : ManaCost :=
  match prop.kind, prop.activation, prop.sourceId.bind g.findObject? with
  | .activatedAbility, some ab, src =>
    g.activationManaCost p ab (source := src) (chosenX := some x)
  | .spell, _, _ =>
    match g.findObject? prop.spellId with
    | none => prop.cost.substituteX x
    | some spell =>
      let baseFace := g.baseCard spell
      let upcomingAddGen : Nat :=
        if !baseFace.announcesAdditionalCost ||
            prop.additionalGeneric > 0 || prop.needsBehold.isSome ||
            prop.needsSacrificeOther || prop.needsDiscardCard ||
            !g.additionalCostChoosesGeneric p prop then
          0
        else
          match g.additionalChoiceCostFor? spell baseFace with
          | some branches => (branches.findSome? CostSpec.soleGenericMana?).getD 0
          | none => 0
      (prop.effectiveFaceAndCost g spell
        (extraIncrease := ManaCost.ofGeneric upcomingAddGen)
        (chosenX? := some x)).2
  | _, _, _ => prop.cost.substituteX x

@[noinline] private def chooseXPickInfo (g : Game) (p : PlayerId) (prop : ProposedSpell) :
    Option ObjectId × Array CostPick × Bool × Bool × Array ObjectId × Option Nat :=
  match prop.kind with
  | .activatedAbility =>
    let picks :=
      match prop.activation with
      | some ab =>
        costPicksWithSacrificeOther (costPicksOf ab)
          (prop.needsSacrificeOther || ab.cost.sacrificeAnotherCreatureOrArtifact)
      | none =>
        if prop.needsSacrificeOther then #[.sacrificeAnotherCreatureOrArtifact] else #[]
    let sSrc :=
      prop.sacrificeSource ||
        prop.activation.any (fun ab =>
          ab.cost.sacrificeSource || ab.cost.exileSourceFromBattlefield)
    let dSrc :=
      prop.discardSource ||
        prop.activation.any (fun ab =>
          ab.cost.discardSource || ab.cost.exileSourceFromHand)
    let cr? : Option Nat :=
      if prop.choiceCostPaid then none
      else prop.activation.bind (fun ab => ab.cost.crewPower?)
    (prop.sourceId, picks, sSrc, dSrc, #[], cr?)
  | .spell =>
    let spellObj := (g.findObject? prop.spellId).getD prop.original
    let spellFace := g.baseCard spellObj
    let unchosenAdd :=
      spellFace.announcesAdditionalCost &&
        prop.additionalGeneric == 0 && prop.needsBehold.isNone &&
        !prop.needsSacrificeOther && !prop.needsDiscardCard &&
        !g.additionalCostChoosesGeneric p prop
    let choiceBranches := (g.additionalChoiceCostFor? spellObj spellFace).getD #[]
    let choiceHasBehold := choiceBranches.any fun cs =>
      cs.items.any fun | .behold _ => true | _ => false
    let choiceHasSac := choiceBranches.any fun cs =>
      cs.items.any fun | .sacrifice .. => true | _ => false
    let choiceHasDisc := choiceBranches.any fun cs =>
      cs.items.any fun | .discard .. => true | _ => false
    let willSacOther :=
      prop.needsSacrificeOther ||
        (unchosenAdd && !choiceHasBehold && choiceHasSac)
    let willDiscCard :=
      prop.needsDiscardCard ||
        (unchosenAdd && !choiceHasBehold && !choiceHasSac && choiceHasDisc)
    let sacPick : Array CostPick :=
      if !willSacOther then #[]
      else
        match g.spellSacrificeCostPredFor? spellObj spellFace with
        | some pred => #[.custom (.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, pred])))]
        | none => #[.sacrificeAnotherCreatureOrArtifact]
    let discPick : Array CostPick :=
      (if willDiscCard then #[.discardACard] else #[]) ++
        (if prop.needsJumpStartDiscard then #[.discardACard] else #[])
    (some prop.spellId, sacPick ++ discPick, false, false,
      prop.sneakAttacker.toArray ++ prop.beamMeUpCreature.toArray, none)
  | .turnFaceUp | .unlockDoor _ =>
    let picks :=
      (if prop.needsSacrificeOther then #[.sacrificeAnotherCreatureOrArtifact] else #[]) ++
        (if prop.needsDiscardCard then #[.discardACard] else #[])
    (prop.sourceId, picks, false, false, #[], none)

@[noinline] private def chooseXForExtraExcl (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (baseExcl extraExcl : Array ObjectId) : Nat :=
  g.maxAffordableX p prop.cost
    (spend := g.proposedManaSpend prop)
    (excludeIds := baseExcl ++ extraExcl)
    (costForX? := some (chooseXCostForX g p prop))
    (prop? := some prop)

@[noinline] private def chooseXEvalForCrew (g gPicks : Game) (p : PlayerId)
    (prop : ProposedSpell) (baseExcl : Array ObjectId) (upperX : Nat)
    (sid? : Option ObjectId) (allPicks : Array CostPick) (sacSrc discSrc : Bool)
    (sacReservedIds crewExcl : Array ObjectId) (best? : Option Nat) : Option Nat :=
  let updateBest (b? : Option Nat) (cand : Nat) : Option Nat :=
    match b? with
    | none => some cand
    | some b => some (max b cand)
  let canBeatBest (b? : Option Nat) (curExcl : Array ObjectId) : Bool :=
    match b? with
    | none => true
    | some b => b < upperX && chooseXForExtraExcl g p prop baseExcl curExcl > b
  if !canBeatBest best? crewExcl then best?
  else
    let untapSrc := prop.untapSource && !prop.untapSourcePaid
    let best1? :=
      match greedyTapExclForPicks gPicks p sid? allPicks prop.tapSource sacSrc discSrc
          crewExcl sacReservedIds (untapSource := untapSrc) with
      | some tExcl => updateBest best? (chooseXForExtraExcl g p prop baseExcl (crewExcl ++ tExcl))
      | none => best?
    if best1? == some upperX then best1?
    else
      gPicks.searchDisjointPicks p allPicks
        { sourceId := sid?
          tapSource := prop.tapSource
          untapSource := untapSrc
          sacrificeOrExileSource := sacSrc
          discardOrExileHandSource := discSrc
          preTappedIds := crewExcl
          bfSacReservedIds := sacReservedIds
          stopWhenNoRemainingTapPicks := true }
        best1? (fun b? => b? == some upperX)
        (fun _ tapExcl _ curBest? =>
          updateBest curBest? (chooseXForExtraExcl g p prop baseExcl (crewExcl ++ tapExcl)))
        (canContinue := fun tapExcl curBest? => canBeatBest curBest? (crewExcl ++ tapExcl))

@[noinline] private def chooseXManaBound (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (baseExcl : Array ObjectId) : Option Nat :=
  if !prop.cost.containsX then none
  else
    let upperX := chooseXForExtraExcl g p prop baseExcl #[]
    let (sid?, allPicks, sacSrc, discSrc, sacReservedIds, crewN?) := chooseXPickInfo g p prop
    if allPicks.isEmpty && crewN?.isNone then
      some upperX
    else
      let gPicks := if prop.kind == .spell then g.probeAfterUnpaidSneak prop else g
      let evalForCrew (crewExcl : Array ObjectId) (best? : Option Nat) : Option Nat :=
        chooseXEvalForCrew g gPicks p prop baseExcl upperX sid? allPicks sacSrc discSrc
          sacReservedIds crewExcl best?
      let canBeatBest (b? : Option Nat) (curExcl : Array ObjectId) : Bool :=
        match b? with
        | none => true
        | some b => b < upperX && chooseXForExtraExcl g p prop baseExcl curExcl > b
      let bestX? : Option Nat :=
        match crewN?, sid? with
        | some n, some sid =>
          let exclSelf := (prop.activation.map (fun a => crewExcludesSelf a.cost)).getD true
          let cands := orderedCrewCands g p sid exclSelf prop.tapSource
          let initBest? :=
            match g.firstPayableCrewSelection? p sid n allPicks
                (tapSource := prop.tapSource)
                (sacrificeOrExileSource := sacSrc)
                (discardOrExileHandSource := discSrc)
                (orderedCands? := some cands)
                (disjointFromAllPicks := false)
                (excludeSelf := exclSelf)
                (untapSource := prop.untapSource && !prop.untapSourcePaid) with
            | some picked => evalForCrew picked none
            | none => none
          if initBest? == some upperX then initBest?
          else
            g.searchCrewSelections p sid n initBest? (fun b? => b? == some upperX)
              (fun picked curBest? => evalForCrew picked curBest?)
              (orderedCands? := some cands)
              (excludeSelf := exclSelf)
              (tapSource := prop.tapSource)
              (canContinue := fun picked curBest? => canBeatBest curBest? picked)
        | _, _ => evalForCrew #[] none
      some (bestX?.getD 0)

@[noinline] private def chooseXNonManaBounds (g : Game) (prop : ProposedSpell) : Array Nat :=
  let minusLoyaltyBound? : Option Nat :=
    if prop.loyaltyX && prop.activation.bind (·.cost.loyalty) == some .minusX then
      let loyalty := ((prop.sourceId.bind g.findObject?).map (·.status.loyaltyCounters)).getD 0
      some (loyalty - 1)
    else none
  let plusLoyaltyBound? : Option Nat :=
    if prop.loyaltyX && prop.activation.bind (·.cost.loyalty) == some .plusX then
      match prop.sourceId.bind g.findObject? with
      | some src =>
        if g.cantHaveCountersPutOn src .loyalty then some 0
        else g.maxCountersHeadroom src .loyalty
      | none => none
    else none
  let plusOneBound? : Option Nat :=
    if prop.removePlusOneX then
      some (((prop.sourceId.bind g.findObject?).map (·.status.plusOnePlusOne)).getD 0)
    else none
  let filterPlusOneBound? : Option Nat :=
    prop.activation.bind (·.cost.removeOneOrMoreFilterPlusOne?) |>.map fun pred =>
      let env : EvalEnv := { controller := prop.caster, sourceId := prop.sourceId }
      (g.permanentsOf prop.caster).foldl (fun acc perm =>
        if EvalExpr.evalObjectPred g env (.live perm) pred && !g.cantRemoveCounterFrom perm .plusOnePlusOne then
          acc + perm.status.plusOnePlusOne
        else acc) 0
  let maxMvBound? : Option Nat :=
    if prop.kind == .spell then
      prop.maxCastManaValue?.bind fun mx =>
        (g.findObject? prop.spellId).map fun sp =>
          let mc := (g.baseCard sp).manaCost
          let baseMv := (mc.substituteX 0).manaValue
          let xCount := (mc.symbols.filter (· == .x)).size
          if baseMv > mx || xCount == 0 then 0
          else (mx - baseMv) / xCount
    else none
  let maxXBound? : Option Nat :=
    if prop.kind == .spell then
      (g.findObject? prop.spellId).bind (g.maxXForSpell? prop.caster)
    else none
  let discardXBound? : Option Nat :=
    if prop.kind == .spell then
      (g.findObject? prop.spellId).bind fun sp =>
        (g.baseCard sp).additionalCosts.findSome? fun ac =>
          if !ac.optional && !ac.repeatable then
            ac.cost.items.findSome? fun
              | .discard (.count .chosenX) .hand =>
                some (g.discardableHandIdsMatching prop.caster none).size
              | .discard (.count .chosenX) (.matching pred) =>
                some (g.discardableHandIdsMatching prop.caster (some pred)).size
              | _ => none
          else none
    else none
  #[minusLoyaltyBound?, plusLoyaltyBound?, plusOneBound?, filterPlusOneBound?, maxMvBound?, maxXBound?, discardXBound?].filterMap id

/-- Choose `{X}` during CR 107.3a / 601.2b, honoring mana affordability (via
`ManaSolver.maxAffordableX`), crew/tap-pick reservation (via shared
`ActivationCosts.searchCrewSelections` / `searchDisjointPicks` using
`effectiveCrewPower`), loyalty, +1/+1 counter, and max-MV caps. -/
@[noinline] private def chooseX (g : Game) (p : PlayerId) : Option Action :=
  match g.proposedSpell with
  | none => some (.chooseX 0)
  | some prop =>
    let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
    let baseExcl := g.proposedTapReservedIds prop sinceIdx
    let manaBound? := chooseXManaBound g p prop baseExcl
    let bounds :=
      match manaBound? with
      | some mb => #[mb] ++ chooseXNonManaBounds g prop
      | none => chooseXNonManaBounds g prop
    match bounds[0]? with
    | some b0 => some (.chooseX (bounds.foldl min b0))
    | none =>
      if prop.loyaltyX && prop.activation.bind (·.cost.loyalty) == some .plusX then
        some (.chooseX 1)
      else
        some (.chooseX (chooseXForExtraExcl g p prop baseExcl #[]))

/-- Choose how to respond to a pending ward cost (CR 702.21a). -/
private def chooseWard (g : Game) (p : PlayerId) (cost : CostSpec)
    (chosen : Array ObjectId) : Option Action :=
  let env : EvalEnv := { controller := p }
  let pickDiscard? (zone : DiscardCostTarget) : Option Action :=
    match zone with
    | .hand => (g.discardableHandIds p).back?.map .discard
    | .matching pred =>
      ((g.discardableHandIds p).find? fun id =>
        (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) pred).map .discard
    | _ => none
  let pickSingle (c : CostSpec) : Option Action :=
    if c.isManaOnly && c.mana.includesManaPayment then
      payManaOrTapFirstSource g p c.mana
    else
      match c.items.toList with
      | [.discard _ zone] => pickDiscard? zone
      | [.sacrifice (.count (.const n)) (.filter pred)] =>
        let need := if n > 0 then n.toNat else 1
        let perms := (g.permanentsOf p).filter fun o =>
          !chosen.contains o.id && EvalExpr.evalObjectPred g env (.live o) pred
        if chosen.isEmpty && perms.size < need then some .decline
        else
          match perms[0]? with
          | some o => some (.sacrifice o.id)
          | none => some .decline
      | [.putCounters _ .poison .payer] => some .pay
      | [.payLife (.const n)] =>
        if (g.findPlayer? p).any (·.life >= n) && !g.lifeLocked p && !g.lifeCantChange p then
          some .pay
        else some .decline
      | _ =>
        match c.collectEvidenceExpr? with
        | some ceExpr =>
          let minMv := (EvalExpr.evalValue g env ceExpr).toNat
          if minMv == 0 then some (.choosePermanents #[])
          else
            let pick : CostPick :=
              .custom (.exile (.totalManaValueAtLeast (.const (Int.ofNat minMv)))
                .yourGraveyard (.filter (.isKind .card)) true)
            match g.firstPayableCostPickSlice? p none #[pick] with
            | some ids => some (.choosePermanents ids)
            | none => some .decline
        | none => none
  match cost.items.toList with
  | [.or choices] =>
    let discardAct? := choices.findSome? fun ch =>
      match ch.items.toList with
      | [.discard _ zone] => pickDiscard? zone
      | _ => none
    let manaAct? := choices.findSome? fun ch =>
      if ch.isManaOnly && ch.mana.includesManaPayment then
        payManaOrTapFirstSource g p ch.mana
      else none
    (discardAct? <|> manaAct? <|> choices.findSome? pickSingle).orElse (fun _ => some .decline)
  | _ =>
    (pickSingle cost).orElse (fun _ => some .decline)

/-- Choose whether to pay an announced alternative cast cost (Morph / Impending)
at CR 601.2b, preferring front-face when affordable and falling back to the
alternative cost when only the alternative cost is affordable. -/
private def chooseAlternativeCast (g : Game) (actor p : PlayerId)
    (choice : AlternativeCastChoice) : Option Action :=
  let nonManaOk (g0 : Game) (pr : ProposedSpell) : Bool :=
    let gSneak := g0.probeAfterUnpaidSneak pr
    let sacOk :=
      !pr.needsSacrificeOther ||
        !(gSneak.sacrificeCreatureOrArtifactChoices p (pr.sourceId.getD pr.spellId)).isEmpty
    let discOk := gSneak.proposalDiscardPayable p pr
    let beholdOk :=
      match pr.needsBehold with
      | none => true
      | some st =>
        (g0.permanentsOf p).any (g0.hasSubtype · st) ||
          (g0.findPlayer? p).any (fun pl => pl.hand.any (fun id =>
            (g0.findObject? id).any (fun card => isDiscardableCard card && g0.hasSubtype card st)))
    sacOk && discOk && beholdOk
  match g.apply actor (.announceAlternativeCast false) with
  | .error _ => some (.announceAlternativeCast true)
  | .ok _ =>
    let preferAlt :=
      match g.proposedSpell with
      | none => false
      | some prop =>
        let spell := (g.findObject? prop.spellId).getD prop.original
        let preSpell : GameObject :=
          { spell with
            id := prop.original.id
            zone := prop.original.zone
            exiledBy := prop.original.exiledBy
            controller := some p }
        let rawFace := g.baseCard spell
        let frontAdditionalOk :=
          if choice == .morph then
            g.canPayAnnouncedAdditionalFromSources p preSpell
              (origPerm := prop.origPerm)
              (explicitAltCost := prop.sneakAttacker.isSome || prop.beamMeUpCreature.isSome)
              (flashback := some (GameEvent.castWithFlashback g.events prop.spellId))
              (useImplicitPermissions := false)
              (fromHand := prop.original.zone == .hand p)
              (faceOverride? := some rawFace)
              (castFromZone := some prop.original.zone.kind)
          else nonManaOk g prop
        let frontTargetsOk :=
          if choice == .cleave then
            g.castFaceHasLegalTarget p rawFace (sourceId := some spell.id)
              (allowOverload := false) (allowCleave := false)
          else true
        let frontAffordable :=
          frontTargetsOk &&
          (!prop.origPerm.any (·.payLifeEqualManaValue) || g.canPayLife p prop.payLife) &&
          g.canPaySpellCostFromSources p spell prop.cost
            (fromHand := prop.original.zone == .hand p) (prop? := some prop) &&
          frontAdditionalOk
        let altAffordable :=
          match g.apply actor (.announceAlternativeCast true) with
          | .error _ => false
          | .ok gAlt =>
            match gAlt.proposedSpell with
            | none => true
            | some propAlt =>
              let spellAlt := (gAlt.findObject? propAlt.spellId).getD propAlt.original
              if choice == .emerge then
                let emOpts := g.proposalEmergeOptions prop spell rawFace
                emOpts.any fun opt =>
                  let sacs := g.eligibleEmergeSacrifices p prop.spellId opt.fromQuality?
                  sacs.any fun sac =>
                    let propProbe : ProposedSpell :=
                      { propAlt with
                        emergeCost? := some opt
                        altCostSpec? := some opt.cost
                        emergeSacrificeId? := some sac.id }
                    let (_, reducedCost) := propProbe.effectiveFaceAndCost gAlt spellAlt
                    nonManaOk gAlt propProbe &&
                      gAlt.canPaySpellCostFromSources p spellAlt reducedCost
                        (fromHand := propAlt.original.zone == .hand p) (prop? := some propProbe)
              else if choice == .moreThanMeetsTheEye && !propAlt.moreThanMeetsTheEyeCostOptions.isEmpty then
                (List.range propAlt.moreThanMeetsTheEyeCostOptions.size).any fun idx =>
                  match gAlt.apply actor (.chooseMode idx) with
                  | .error _ => false
                  | .ok gOpt =>
                    match gOpt.proposedSpell with
                    | none => true
                    | some propOpt =>
                      let spellOpt := (gOpt.findObject? propOpt.spellId).getD propOpt.original
                      nonManaOk gOpt propOpt &&
                        (propOpt.payLife == 0 || gOpt.canPayLife p propOpt.payLife) &&
                        gOpt.canPaySpellCostFromSources p spellOpt propOpt.cost
                          (fromHand := propOpt.original.zone == .hand p) (prop? := some propOpt)
              else if choice == .costSpec && !propAlt.staticAltCostOptions.isEmpty then
                (List.range propAlt.staticAltCostOptions.size).any fun idx =>
                  match gAlt.apply actor (.chooseMode idx) with
                  | .error _ => false
                  | .ok gOpt =>
                    match gOpt.proposedSpell with
                    | none => true
                    | some propOpt =>
                      let spellOpt := (gOpt.findObject? propOpt.spellId).getD propOpt.original
                      nonManaOk gOpt propOpt &&
                        (propOpt.payLife == 0 || gOpt.canPayLife p propOpt.payLife) &&
                        gOpt.canPaySpellCostFromSources p spellOpt propOpt.cost
                          (fromHand := propOpt.original.zone == .hand p) (prop? := some propOpt)
              else
                nonManaOk gAlt propAlt &&
                  (propAlt.payLife == 0 || gAlt.canPayLife p propAlt.payLife) &&
                  gAlt.canPaySpellCostFromSources p spellAlt propAlt.cost
                    (fromHand := propAlt.original.zone == .hand p) (prop? := some propAlt)
        !frontAffordable && altAffordable
    some (.announceAlternativeCast preferAlt)

/-- During CR 601.2b, announce a legal mode for the proposed modal spell. -/
private def chooseSpellMode (g : Game) (p : PlayerId) : Option Action :=
  match g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
  | none => some .pass
  | some spell =>
    let chosen := g.chosenModesOf spell
    let minModes := g.minModesFor p (g.baseCard spell)
    if !chosen.isEmpty && chosen.size ≥ minModes then some .decline
    else
      match g.defaultMode p spell with
      | some i => some (.chooseMode i)
      | none =>
        if minModes == 0 then some .decline else some .pass

/-- During CR 601.2b, announce a mode of a modal activated ability. -/
private def chooseAbilityMode (g : Game) (p : PlayerId) : Option Action :=
  match g.proposedSpell with
  | none => some .pass
  | some prop =>
    match g.defaultAbilityMode p prop.abilityModes prop.sourceId with
    | some idx => some (.chooseMode idx)
    | none => some .pass

/-- Proposals reversed for `p` since the last rules event, pass, stack change,
or priority handoff (the current priority window, CR 117 / 734.1). -/
private def reversedProposalsInWindow (g : Game) (p : PlayerId) : Array ReversedProposalKey := Id.run do
  let mut out : Array ReversedProposalKey := #[]
  for h : rev in [0:g.events.size] do
    have hrev : rev < g.events.size := h.upper
    let i := g.events.size - 1 - rev
    match g.events[i]'(by omega) with
    | .rules .. => break
    | .engine _ c _ =>
      match c with
      | .proposalReversed caster key =>
        if caster == p && !out.contains key then
          out := out.push key
      | .logMsg _ | .sbaChecked
      | .pushTask _ | .popTask | .insertTask .. | .setTasks _
      | .pending .none | .clearProposalScope | .proposedSpell none => pure ()
      | .priority q =>
        if q != p then break
      | _ => break
  return out

/-- During CR 601.2c / 603.3d, announce a legal target for the current instance
of the word “target” on the proposed spell, activated ability, or triggered ability. -/
private def chooseSpellTarget (g : Game) (p : PlayerId) : Option Action :=
  match g.objectAwaitingTargets with
  | none => some .pass
  | some spell =>
    let spec := g.targetSpecOf spell
    let curPos := g.currentTargetSlot spell
    let (minN, maxN) := g.announcedTargetBounds spell
    if !spec.isMultiSlot && maxN == 0 then
      some .decline
    else
    let reqCount : Nat :=
      if !spec.isMultiSlot then minN
      else
        let (grpStart, grpEnd) := spec.instanceGroupBounds curPos
        ((List.range grpEnd).drop grpStart).filter (!spec.isOptionalPos ·) |>.length
    let abilityCtrl := (g.stackEntry? spell.id).map (·.controller) |>.getD p
    let legal := g.legalProposedTargets abilityCtrl spell
    let affordableSingle? : Option Target :=
      match g.proposedSpell with
      | some prop =>
        if prop.spellId != spell.id then none
        else
          let already := (g.stackEntry? spell.id).map (·.targets) |>.getD #[]
          let affordable : Array Target :=
            match prop.kind, prop.activation, prop.sourceId.bind g.findObject? with
            | .activatedAbility, some ab, some src =>
              let hasActTargetMod :=
                g.hasAnyAbilityTargetCostIncrease ||
                  !(ab.costReductions.filter (·.mentionsTarget)).isEmpty ||
                  g.hasAnyAbilityTargetCostReduction
              if !hasActTargetMod then #[]
              else
                let excl := if ab.cost.tap then #[src.id] else #[]
                legal.filter fun tgt =>
                  let tgts := already.push tgt
                  let inc := g.abilityTargetGenericIncreaseForGroup abilityCtrl src ab tgts
                  let red := g.abilityTargetGenericReductionForGroup abilityCtrl src ab tgts
                  let mc := (g.activationManaCost abilityCtrl ab (some src)
                    (chosenX := spell.chosenX) (extraIncrease := inc)).reduceGeneric red
                  g.canPayAbilityCostFromSources abilityCtrl src ab mc (excludeIds := excl)
            | .spell, _, _ =>
              if !g.hasAnySpellTargetCostIncrease then #[]
              else
                legal.filter fun tgt =>
                  let inc := g.spellTargetGenericIncreaseFor abilityCtrl spell prop.original.zone.kind tgt
                  let (_, mc) := prop.effectiveFaceAndCost g spell (extraIncrease := ManaCost.ofGeneric inc)
                  g.canPaySpellCostFromSources abilityCtrl spell mc
            | _, _, _ => #[]
          if affordable.isEmpty || affordable.size == legal.size then none
          else
            let fresh := affordable.filter (fun t => !already.contains t)
            let pool := if fresh.isEmpty then affordable else fresh
            match g.preferredTarget abilityCtrl (g.targetPreferenceOf spell) pool with
            | some t => if affordable.contains t then some t else pool[0]?
            | none => pool[0]?
      | none => none
    if reqCount > 1 && legal.size >= reqCount then
      let selfSource := spell.sourceId.orElse (fun _ => if spell.zone == .stack then some spell.id else none)
      let gc? := (spec.slotAtPos curPos).groupConstraint?
      let isUntaxed (tgt : Target) : Bool :=
        match g.proposedSpell with
        | some prop =>
          if prop.spellId != spell.id then true
          else
            match prop.kind, prop.activation, prop.sourceId.bind g.findObject? with
            | .activatedAbility, some ab, some src =>
              !g.hasAnyAbilityTargetCostIncrease ||
                g.abilityTargetGenericIncreaseFor abilityCtrl src ab tgt == 0
            | .spell, _, _ =>
              !g.hasAnySpellTargetCostIncrease ||
                g.spellTargetGenericIncreaseFor abilityCtrl spell prop.original.zone.kind tgt == 0
            | _, _, _ => true
        | none => true
      let untaxed := legal.filter isUntaxed
      let orderedLegal :=
        if untaxed.isEmpty || untaxed.size == legal.size then legal
        else untaxed ++ legal.filter (fun t => !isUntaxed t)
      let picked :=
        (g.findValidTargetsForCount abilityCtrl selfSource orderedLegal reqCount gc?).getD
          (orderedLegal.extract 0 reqCount)
      some (.targets picked)
    else
      match affordableSingle? <|> g.defaultTarget abilityCtrl spell with
      | some t => some (.target t)
      | none =>
        if g.canSkipCurrentOptionalSlot spell then some .decline
        else if g.canFinishOptionalTargets spell then some .decline
        else if spec.allowsZero then some .decline
        else
          match spell.triggeredAbility with
          | some ab =>
            if ab.allowsZeroTargets || spell.abilityEffect.any (·.allowsZeroTargets) then
              some .decline
            else some .pass
          | none =>
            if (g.currentSpellEffect spell).any (·.allowsZeroTargets) ||
                spell.abilityEffect.any (·.allowsZeroTargets) then
              some .decline
            else some .pass

/-- Choose a spell or adventure to cast when the agent has priority. -/
private def chooseCast (g : Game) (p : PlayerId) : Option Action :=
  let reversed := reversedProposalsInWindow g p
  let selectBestPerm (o : GameObject) (face : CardDef)
      (asAdventure : Bool := false) (asOmen : Bool := false) : Option PlayPermission :=
    g.selectPlayPermission? p o { face? := some face, asAdventure, asOmen, timingMode := .preferLegal }
  let candidates := g.handObjects p ++ g.exiledPlayable p
  let playable := candidates.filter (fun o =>
    !reversed.contains (.spell o.id false false) &&
    let evalO := Game.unmaskExiledForPlay o
    let rawFace := g.playBaseCard o
    let mv := g.faceManaValue o (some rawFace)
    let perm? := selectBestPerm o rawFace
    let normalManaOk :=
      (!perm?.any (·.payLifeEqualManaValue) || g.canPayLife p mv) &&
      (g.spellCandidateManaCosts p evalO rawFace (origPerm := perm?) (useImplicitPermissions := false)).any
        (fun mc => g.canPaySpellCostFromSources p evalO mc (fromHand := o.zone == .hand p)) &&
      g.canPayAnnouncedAdditionalFromSources p evalO (origPerm := perm?)
        (useImplicitPermissions := false) (fromHand := o.zone == .hand p)
    let frontCleanAltOk : Bool :=
      if o.zone == .hand p then true
      else if o.zone == .exile then
        let perms := g.playPermissionsFor p o
        perms.any (·.isCleanAlt) ||
          (perms.isEmpty && g.mayCastExiledBySource p o &&
            (g.exiledBySourcePlayPermission? p o).all (·.isCleanAlt))
      else true
    let staticAltOk :=
      frontCleanAltOk &&
        (g.spellStaticAltCostOptions p evalO rawFace (origZoneKind := o.zone.kind)).any fun opt =>
          g.canPayStaticAltCostNonMana p evalO.id opt.cost &&
            let altFace := { rawFace with manaCost := opt.cost.mana }
            (g.spellCandidateManaCosts p evalO altFace
              (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)).any
              (fun mc => g.canPaySpellCostFromSources p evalO mc (fromHand := o.zone == .hand p)) &&
            g.canPayAnnouncedAdditionalFromSources p evalO
              (explicitAltCost := true) (flashback := some false)
              (useImplicitPermissions := false) (fromHand := o.zone == .hand p)
              (faceOverride? := some altFace)
    g.canCastFrontFace p o &&
      (normalManaOk || staticAltOk))
  let morphOnlyPlayable := candidates.filter (fun o =>
    !reversed.contains (.spell o.id false false) &&
    !playable.any (·.id == o.id) &&
      (g.canCastAndPayMorphFaceDown p o || g.canCastAndPayImpending p o ||
        g.canCastAndPayMoreThanMeetsTheEye p o))
  let adventurePlayable := candidates.filter (fun o =>
    !reversed.contains (.spell o.id true false) &&
    g.canCastAdventure p o &&
      match (g.playBaseCard o).adventure with
      | some adv =>
        let face := adv.toCardDef
        let advObj :=
          { o with
            id := noSourceSentinelId
            controller := some p
            printed := face
            adventurerCard := some o.printed
            status := { o.status with faceDown := false } }
        let perm? := selectBestPerm o face (asAdventure := true)
        let normalManaOk :=
          (!perm?.any (·.payLifeEqualManaValue) || g.canPayLife p face.manaValue) &&
          (g.spellCandidateManaCosts p o face (origPerm := perm?) (useImplicitPermissions := false)).any
            (fun mc => g.canPaySpellCostFromSources p advObj mc (fromHand := o.zone == .hand p)) &&
          g.canPayAnnouncedAdditionalFromSources p o (origPerm := perm?)
            (useImplicitPermissions := false) (fromHand := o.zone == .hand p)
            (faceOverride? := some face)
        let cleanAltOk : Bool :=
          if o.zone == .hand p then true
          else if o.zone == .exile then
            let perms := (g.playPermissionsFor p o).filter (!·.fromAdventure)
            perms.any (·.isCleanAlt) ||
              (perms.isEmpty && g.mayCastExiledBySource p o &&
                (g.exiledBySourcePlayPermission? p o).all (·.isCleanAlt))
          else true
        let staticAltOk :=
          cleanAltOk &&
            (g.spellStaticAltCostOptions p advObj face (origZoneKind := o.zone.kind)).any fun opt =>
              !opt.isSelfAlt &&
                g.canPayStaticAltCostNonMana p o.id opt.cost &&
                  let altFace := { face with manaCost := opt.cost.mana }
                  (g.spellCandidateManaCosts p advObj altFace
                    (flashback := some false) (explicitAltCost := true)
                    (useImplicitPermissions := false)).any
                    (fun mc => g.canPaySpellCostFromSources p advObj mc (fromHand := o.zone == .hand p)) &&
                  g.canPayAnnouncedAdditionalFromSources p o
                    (explicitAltCost := true) (flashback := some false)
                    (useImplicitPermissions := false) (fromHand := o.zone == .hand p)
                    (faceOverride? := some altFace)
        normalManaOk || staticAltOk
      | none => false)
  let omenPlayable := candidates.filter (fun o =>
    !reversed.contains (.spell o.id false true) &&
    g.canCastOmen p o &&
      match (g.playBaseCard o).omenFace with
      | some om =>
        let face := om.toCardDef
        let omenObj :=
          { o with
            id := noSourceSentinelId
            controller := some p
            printed := face
            adventurerCard := some o.printed
            status := { o.status with faceDown := false } }
        let perm? := selectBestPerm o face (asOmen := true)
        let normalManaOk :=
          (!perm?.any (·.payLifeEqualManaValue) || g.canPayLife p face.manaValue) &&
          (g.spellCandidateManaCosts p o face (origPerm := perm?) (useImplicitPermissions := false)).any
            (fun mc => g.canPaySpellCostFromSources p omenObj mc (fromHand := o.zone == .hand p)) &&
          g.canPayAnnouncedAdditionalFromSources p o (origPerm := perm?)
            (useImplicitPermissions := false) (fromHand := o.zone == .hand p)
            (faceOverride? := some face)
        let cleanAltOk : Bool :=
          if o.zone == .hand p then true
          else if o.zone == .exile then
            let perms := (g.playPermissionsFor p o).filter (!·.asAdventureOnly)
            perms.any (·.isCleanAlt) ||
              (perms.isEmpty && g.mayCastExiledBySource p o &&
                (g.exiledBySourcePlayPermission? p o).all (·.isCleanAlt))
          else true
        let staticAltOk :=
          cleanAltOk &&
            (g.spellStaticAltCostOptions p omenObj face (origZoneKind := o.zone.kind)).any fun opt =>
              !opt.isSelfAlt &&
                g.canPayStaticAltCostNonMana p o.id opt.cost &&
                  let altFace := { face with manaCost := opt.cost.mana }
                  (g.spellCandidateManaCosts p omenObj altFace
                    (flashback := some false) (explicitAltCost := true)
                    (useImplicitPermissions := false)).any
                    (fun mc => g.canPaySpellCostFromSources p omenObj mc (fromHand := o.zone == .hand p)) &&
                  g.canPayAnnouncedAdditionalFromSources p o
                    (explicitAltCost := true) (flashback := some false)
                    (useImplicitPermissions := false) (fromHand := o.zone == .hand p)
                    (faceOverride? := some altFace)
        normalManaOk || staticAltOk
      | none => false)
  let oppHasCreature := !(g.creaturesControlledBy (g.opponent p)).isEmpty
  let ownCreature := (g.creaturesControlledBy p).back?
  let spellKind (o : GameObject) (k : SpellCastKind) : Bool :=
    (g.playBaseCard o).hasCastKind k
  let adventureKind (o : GameObject) (k : SpellCastKind) : Bool :=
    (g.playBaseCard o).adventure.any (fun a => a.hasCastKind k)
  let modeKind (o : GameObject) (k : SpellCastKind) : Bool :=
    (g.playBaseCard o).hasModeCastKind k
  let hasLegalSpec (ts : TargetSpec) : Bool :=
    !(g.legalTargetsForSpec p ts).isEmpty
  let adventureRemoval :=
    if oppHasCreature then
      adventurePlayable.find? (fun o =>
        adventureKind o .creatureDamage || adventureKind o .burn)
    else
      adventurePlayable.find? (fun o => adventureKind o .burn)
  let burn := playable.find? (fun o => spellKind o .burn)
  let creatureDamage :=
    if oppHasCreature then
      playable.find? (fun o => spellKind o .creatureDamage)
    else none
  let fight := playable.find? (fun o => spellKind o .fight)
  let draw := playable.find? (fun o =>
    (spellKind o .draw || modeKind o .draw) &&
      match (g.playBaseCard o).spellEffect with
      | some e =>
        match e.body with
        | .seq #[.player (.drawCards .you (.const cards)), .life (.lose .you (.const life))] =>
          (g.findPlayer? p).any (fun pl => pl.life > life && pl.library.size >= cards.toNat)
        | _ => true
      | none => true)
  let removal := playable.find? (fun o =>
    (oppHasCreature && (spellKind o .destroyCreature || modeKind o .destroyCreature)) ||
    (hasLegalSpec .creatureWithFlying &&
      (spellKind o .destroyFlying || modeKind o .destroyFlying)) ||
    (hasLegalSpec .creature &&
      (spellKind o .destroyCreature || modeKind o .destroyCreature)) ||
    (hasLegalSpec .artifactOrLand && spellKind o .destroyArtifactOrLand))
  let massPump := playable.find? (fun o =>
    spellKind o .massPump || modeKind o .massPump)
  let creature := (playable.filter (fun o => g.isCreature (Game.unmaskExiledForPlay o)) ++ morphOnlyPlayable)[0]?
  let artifact := playable.find? (fun o =>
    let eo := Game.unmaskExiledForPlay o
    g.isArtifact eo &&
      (!(g.playBaseCard o).allActivatedAbilities.isEmpty || g.isEquipment eo))
  let pump :=
    if ownCreature.isSome then
      playable.find? (fun o =>
        spellKind o .pump ||
          (g.playBaseCard o).modes.any (fun e =>
            e.castKind == .pump && !(g.legalTargetsForSpec p e.effectiveTargetSpec).isEmpty))
    else none
  let aura :=
    if ownCreature.isSome then
      playable.find? (fun o => g.isAura (Game.unmaskExiledForPlay o))
    else none
  let extraLandAdventure :=
    adventurePlayable.find? (fun o => adventureKind o .extraLand)
  let isSpellCounter (o : GameObject) : Bool :=
    (g.playBaseCard o).spellEffect.any (fun e => e.targetSpec.targetsStackSpell) ||
      (g.playBaseCard o).modes.any (fun e => e.targetSpec.targetsStackSpell)
  let hasOppSpellTarget (o : GameObject) : Bool :=
    if !(g.playBaseCard o).modes.isEmpty then
      (g.playBaseCard o).modes.any (g.effectHasOppSpellTarget p)
    else
      (g.playBaseCard o).spellEffect.any (g.effectHasOppSpellTarget p)
  let counter :=
    playable.find? (fun o =>
      (spellKind o .counter || modeKind o .counter) &&
        if isSpellCounter o then hasOppSpellTarget o
        else !(g.stackSpells (fun _ => true)).isEmpty)
  if let some o := counter then some (.cast o.id)
  else if let some o := burn then some (.cast o.id)
  else if let some o := adventureRemoval then some (.castAdventure o.id)
  else if let some o := creatureDamage then some (.cast o.id)
  else if let some o := removal then some (.cast o.id)
  else if let some o := fight then some (.cast o.id)
  else if let some o := draw then some (.cast o.id)
  else if let some o := creature then some (.cast o.id)
  else if let some o := artifact then some (.cast o.id)
  else if let some o := pump then some (.cast o.id)
  else if let some o := aura then some (.cast o.id)
  else if let some o := extraLandAdventure then some (.castAdventure o.id)
  else if let some o := massPump then some (.cast o.id)
  else if let some o := omenPlayable[0]? then some (.castOmen o.id)
  else some .pass

/-- Activate a non-mana ability if the available mana and crew/pick resources
cover its cost; otherwise fall through to `chooseCast`. -/
private def chooseActivate (g : Game) (p : PlayerId) : Option Action :=
  let reversed := reversedProposalsInWindow g p
  let shouldActivate (o : GameObject) (idx : Nat) (ab : ActivatedAbility) : Bool :=
    let isTurnFaceUp := o.status.faceDown && ab.isTurnFaceUp
    let wasReversed :=
      if isTurnFaceUp then
        reversed.contains (.turnFaceUp o.id)
      else
        reversed.contains (.activatedAbility o.id (some idx)) ||
          reversed.contains (.activatedAbility o.id none)
    if wasReversed then false
    else
    let freeEquipAlt := !isTurnFaceUp && g.hasFirstEquipFree p ab (some o)
    let effAb := if freeEquipAlt then { ab with cost := CostSpec.ofMana ManaCost.zero } else ab
    let selfExcl : Array ObjectId :=
      if !isTurnFaceUp && effAb.cost.tap then #[o.id] else #[]
    let allPicks :=
      costPicksWithSacrificeOther (costPicksOf effAb) effAb.cost.sacrificeAnotherCreatureOrArtifact
    let sacSrc := effAb.cost.sacrificeSource || effAb.cost.exileSourceFromBattlefield
    let discSrc := effAb.cost.discardSource || effAb.cost.exileSourceFromHand
    let chosenMode? : Option Effect :=
      let ms := ab.allModes
      if ms.size <= 1 then none
      else (g.defaultAbilityMode p ms (some o.id)).bind (ms[·]?)
    let candidateCosts := g.abilityCandidateManaCosts p o ab isTurnFaceUp (chosenMode? := chosenMode?)
    let manaCost := candidateCosts[0]?.getD (if isTurnFaceUp then ab.cost.mana else g.activationManaCost p ab (some o))
    let actSpend : ManaSpend :=
      g.withSpendAsAnyColor p
        (if isTurnFaceUp then ManaSpend.forTurnFaceUp
         else { ManaSpend.forAbility (g.types o) (g.supertypes o) (g.subtypes o) (equip := ab.isEquip) (sourceOnBattlefield := o.isOnBattlefield) (sourceIsColorless := (g.colors o).isColorless) with
                spendAsAnyColor := ab.spendManaAsAnyColor })
        (forSource? := if isTurnFaceUp then none else some o.id)
    let costForX (x : Nat) : ManaCost :=
      if isTurnFaceUp then ab.cost.mana.substituteX x
      else g.activationManaCost p ab (some o) (chosenX := some x)
    let manaOkForExcl (excludeIds : Array ObjectId) : Bool :=
      candidateCosts.any (fun mc =>
        g.canPayAbilityCostFromSources p o effAb mc
          (isTurnFaceUp := isTurnFaceUp) (excludeIds := excludeIds)) &&
      !(ab.effect == Effect.plusOneX &&
        g.maxAffordableX p manaCost
          (spend := actSpend)
          (excludeIds := excludeIds)
          (costForX? := some costForX) == 0)
    let crewAndPicksAndManaOk : Bool :=
      if isTurnFaceUp then
        manaOkForExcl selfExcl
      else
        let checkWithCrew (crewExcl : Array ObjectId) : Bool :=
          (match greedyTapExclForPicks g p (some o.id) allPicks effAb.cost.tap sacSrc discSrc crewExcl
              (untapSource := effAb.cost.untap) with
           | some tapExcl => manaOkForExcl (selfExcl ++ crewExcl ++ tapExcl)
           | none => false) ||
            g.searchDisjointPicks p allPicks
              { sourceId := some o.id
                tapSource := effAb.cost.tap
                untapSource := effAb.cost.untap
                sacrificeOrExileSource := sacSrc
                discardOrExileHandSource := discSrc
                preTappedIds := crewExcl
                stopWhenNoRemainingTapPicks := true }
              false id
              (fun _ tapExcl _ _ => manaOkForExcl (selfExcl ++ crewExcl ++ tapExcl))
        match effAb.cost.crewPower? with
        | some n =>
          let exclSelf := crewExcludesSelf effAb.cost
          let cands := orderedCrewCands g p o.id exclSelf effAb.cost.tap
          let fastOk :=
            match g.firstPayableCrewSelection? p o.id n allPicks
                (tapSource := effAb.cost.tap)
                (sacrificeOrExileSource := sacSrc)
                (discardOrExileHandSource := discSrc)
                (orderedCands? := some cands)
                (disjointFromAllPicks := false)
                (excludeSelf := exclSelf)
                (untapSource := effAb.cost.untap) with
            | some picked => checkWithCrew picked
            | none => false
          if fastOk then true
          else
            g.searchCrewSelections p o.id n false id
              (fun picked _ => checkWithCrew picked)
              (orderedCands? := some cands)
              (excludeSelf := exclSelf)
              (tapSource := effAb.cost.tap)
        | none => checkWithCrew #[]
    g.canActivate p o ab (idx? := some idx) &&
    -- Don't pay life that would reduce the player to 0 or less.
    (effAb.cost.payLife == 0 || (g.findPlayer? p).any (·.life > (effAb.cost.payLife : Int))) &&
    -- Don't spend mana re-equipping or re-fortifying an already-attached permanent.
    !((ab.isEquip || ab.isFortify) && o.attachedTo.isSome) &&
    -- Don't activate a conditional no-op ability whose guard is already false
    -- (e.g. Great Hall of the Biblioplex's `{5}: If this land isn't a creature, ...`
    -- after it has already become a creature).
    !(ab.allModes.size <= 1 &&
      match ab.effect.body with
      | .ifCond cond _ .noop =>
        !EvalExpr.evalCondition g { controller := p, sourceId := some o.id } cond
      | _ => false) &&
    -- Don't activate Aura swap unless a legal hand Aura has strictly higher mana value
    -- (prevents wasted mana and infinite back-and-forth swap loops between Auras).
    !(ab.isAuraSwap &&
      !(g.auraSwapCandidates p o).any fun hid =>
        (g.findObject? hid).any fun hc => g.objectManaValue hc > g.objectManaValue o) &&
    -- Spend {4}{T} on Rogue's Passage only after attackers are declared.
    !(ab.effect == Effect.targetCantBeBlockedThisTurn &&
      !(g.permanentsOf p).any (fun c => g.isCreature c && c.status.attacking)) &&
    -- Don't typecycle a card you can currently afford to cast (Forecast keeps the card in hand).
    !(ab.isFromHand && !ab.isForecast &&
      ((g.canCastFrontFace p o &&
        let rawFace := g.baseCard o
        let perm? := g.playPermissionFor? p o (face? := some rawFace)
        (!perm?.any (·.payLifeEqualManaValue) || g.canPayLife p (g.objectManaValue o)) &&
        g.canPaySpellCostFromSources p o
          (g.playManaCost { o with controller := some p } rawFace
            (origPerm := perm?) (useImplicitPermissions := false)) &&
        g.canPayAnnouncedAdditionalFromSources p o
          (origPerm := perm?) (useImplicitPermissions := false)) ||
       g.canCastAndPayMorphFaceDown p o ||
       g.canCastAndPayImpending p o)) &&
    crewAndPicksAndManaOk
  let firstAbility (o : GameObject) : Option Nat :=
    let abs := g.activatedAbilitiesOf o
    (List.finRange abs.size).findSome? (fun idx =>
      if shouldActivate o idx.val abs[idx.val] then some idx.val else none)
  let gy := ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).filterMap g.findObject?
  let candidate :=
    (g.permanentsOf p).find? (fun o => (firstAbility o).isSome) <|>
      gy.find? (fun o => (firstAbility o).isSome) <|>
      (g.handObjects p).find? (fun o => (firstAbility o).isSome)
  match candidate with
  | some o =>
    match firstAbility o with
    | some idx => some (.activate o.id idx)
    | none => chooseCast g p
  | none =>
    let roomUnlock? : Option Action :=
      (g.permanentsOf p).findSome? fun o =>
        [false, true].findSome? fun rightDoor =>
          if !reversed.contains (.unlockDoor o.id rightDoor) && g.canUnlockDoor p o rightDoor then
            match g.unlockDoorManaCost? p o rightDoor with
            | some mc =>
              if g.canPayUnlockDoorCostFromSources p mc then some (.unlockDoor o.id rightDoor)
              else none
            | none => none
          else none
    match roomUnlock? with
    | some act => some act
    | none => chooseCast g p

/-- Choose legal blockers for `p`, satisfying the maximum number of `mustBeBlockedIfAble`
requirements (CR 509.1c) while otherwise declaring no blocks. -/
private def chooseBlockers (g : Game) (_p : PlayerId) : Option Action :=
  some (.declareBlockers (g.optimalMustBlockAssignments g.currentBlockersPlayer).2)

/-- Choose a single legal action for `actor`, or `none` if that player is not to act. -/
def choose (g : Game) (actor : PlayerId) : Option Action :=
  if g.over then none
  else if g.actor != some actor then none
  else
    let p := g.rawActor.getD actor
    match g.pending with
    | .declareAttackers => chooseAttackers g p
    | .declareBlockers => chooseBlockers g p
    | .activateManaAbilities _ => chooseManaPayment g p
    | .chooseMode _ =>
      match g.proposedSpell with
      | some prop =>
        if prop.kind == .activatedAbility then chooseAbilityMode g p
        else chooseSpellMode g p
      | none => some .pass
    | .chooseX _ => chooseX g p
    | .chooseTargets _ => chooseSpellTarget g p
    | .declareMulligan _ => some .keep
    | .putOnBottom _ n => some (.putOnBottom ((g.discardableHandIds p).extract 0 n))
    | .scry _ n _ => some (.scry (g.scryLookedIds p n) #[])
    | .surveil _ n _ => some (.surveil (g.scryLookedIds p n) #[])
    | .fateseal _ opp n _ => some (.fateseal (g.scryLookedIds opp n) #[])
    | .chooseAdditionalCost _ =>
      match g.proposedSpell with
      | some prop =>
        let branches :=
          match g.findObject? prop.spellId with
          | some spell => (g.additionalChoiceCostFor? spell (g.baseCard spell)).getD #[]
          | none => #[]
        if branches.any Game.isManaAdditionalBranch then
          some (.chooseAdditionalCost (g.additionalCostChoosesGeneric p prop))
        else
          (branches.findIdx? (g.additionalCostBranchPayable p prop)).map .chooseMode
      | none => some .pass
    | .assignCombatDamage _ _ => some (.assignCombatDamage #[])
    | .chooseLegend q name ids =>
      let liveIds := g.validLegendChoiceIds q name ids
      let pool := if liveIds.isEmpty then ids else liveIds
      if h : 0 < pool.size then some (.keepLegend (defaultLegendToKeep g pool h))
      else none
    | .chooseTriggerToStack q =>
      some (.stackTriggers (defaultTriggerSourceIds g q))
    | .payWard _ _ cost chosen => chooseWard g p cost chosen
    | .chooseRepeatableCost _ _ => some (.announceRepeatableCost 0)
    | .chooseAlternativeCast _ choice => chooseAlternativeCast g actor p choice
    | .chooseKicker _ => some (.announceKicker false)
    | .chooseGift _ => some (.announceGift none)
    | .chooseTeamwork _ => some (.announceTeamwork false)
    | .resolutionChoice _ choice =>
      match choice with
      | .chooseBool _ (some cost) _ .payManaForAgent _ sourceId guard =>
        if cost.mana.includesManaPayment then
          if g.canPayResolutionNonManaCost p cost sourceId guard 1 then
            payManaOrTapFirstSource g p cost.mana
          else some .decline
        else some (g.defaultChoiceAction p choice (forAgent := true))
      | .chooseBool _ _ _ _ (.colorLifeSubstitute _ lifeAmt _) _ _ =>
        match g.proposedSpell with
        | some prop =>
          let spend := g.proposedManaSpend prop
          let pool := (g.findPlayer? p).map (·.manaPool) |>.getD ManaPool.empty
          let canPayMana :=
            g.canPayFromSources pool prop.cost (g.manaSources p).toList (spend := spend)
          if !canPayMana && g.canPayLife p (prop.payLife + lifeAmt) then some .accept
          else some .decline
        | none => some .decline
      | .chooseOption (.staticAltCost options) =>
        let rank (opt : StaticAltCostOption) : Nat × Nat × Nat :=
          let nonMana := (opt.cost.items.filter (fun | .mana _ => false | _ => true)).size
          (opt.cost.mana.manaValue, opt.cost.payLife, nonMana)
        let affordableIdxs : Array (Nat × (Nat × Nat × Nat)) :=
          (List.finRange options.size).foldl (fun acc i =>
            match g.apply actor (.chooseMode i.val) with
            | .error _ => acc
            | .ok gOpt =>
              let ok : Bool :=
                match gOpt.proposedSpell with
                | none => true
                | some propOpt =>
                  let spellOpt := (gOpt.findObject? propOpt.spellId).getD propOpt.original
                  (propOpt.payLife == 0 || gOpt.canPayLife p propOpt.payLife) &&
                    gOpt.canPaySpellCostFromSources p spellOpt propOpt.cost
                      (fromHand := propOpt.original.zone == .hand p) (prop? := some propOpt)
              if ok then acc.push (i.val, rank (options[i.val]'i.isLt)) else acc) #[]
        match affordableIdxs[0]? with
        | some first =>
          let best := affordableIdxs.foldl (fun b cur =>
            if cur.2.1 < b.2.1 ||
                (cur.2.1 == b.2.1 && (cur.2.2.1 < b.2.2.1 || (cur.2.2.1 == b.2.2.1 && cur.2.2.2 < b.2.2.2))) then cur
            else b) first
          some (.chooseMode best.1)
        | none => some (g.defaultChoiceAction p choice (forAgent := true))
      | .chooseObjects spec =>
        match g.topInterp?.bind (fun st => st.stack.back?) with
        | some (.onObjectsChoice (.auraSwapPick srcId _) none) =>
          let srcMv := ((g.findObject? srcId).map g.objectManaValue).getD 0
          let best? : Option (ObjectId × Nat) :=
            (g.liveObjectCandidates p spec).foldl (fun best? hid =>
              match g.findObject? hid with
              | some hc =>
                let mv := g.objectManaValue hc
                if mv > srcMv then
                  match best? with
                  | none => some (hid, mv)
                  | some (_, bestMv) => if mv > bestMv then some (hid, mv) else best?
                else best?
              | none => best?) none
          match best? with
          | some (hid, _) => some (.choosePermanents #[hid])
          | none => some .decline
        | _ => some (g.defaultChoiceAction p choice (forAgent := true))
      | _ => some (g.defaultChoiceAction p choice (forAgent := true))
    | .chooseReplacement _ choices =>
      (g.defaultReplacementId p choices (payLifeIfSafe := true)).map Action.chooseReplacement
    | .chooseProliferate _ _ =>
      let own := (g.permanentsOf p).filter (·.status.hasCounters) |>.map (Target.permanent ·.id)
      let opps :=
        (g.livingOpponents p).filter (fun pl =>
          g.teamPoison pl.id > 0 || pl.counters.any (fun (_, c) => c > 0)) |>.map (Target.player ·.id)
      some (.targets (own ++ opps))
    | .chooseTimeTravel _ _ =>
      let suspRemove :=
        ((g.zoneObjects .exile).filter fun o =>
          o.owner == p && g.isSuspendedCard o && g.canTimeTravelRemove p o).map (·.id)
      let (permAdd, permRemove) :=
        (g.permanentsOf p).foldl (fun (adds, rems) o =>
          if o.status.time > 0 then
            let isImpendingNonCreature :=
              (g.evalLayer6Fast o).kw.any (fun | .impending _ _ => true | _ => false) && !g.isCreature o
            if isImpendingNonCreature then
              if g.canTimeTravelRemove p o then (adds, rems.push o.id) else (adds, rems)
            else
              if g.canTimeTravelAdd p o then (adds.push o.id, rems) else (adds, rems)
          else (adds, rems)) (#[], #[])
      some (.timeTravel permAdd (suspRemove ++ permRemove))
    | .resolveRandom _ => none
    | .none =>
      let gyObjs := ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).filterMap g.findObject?
      let libTopObjs :=
        match (g.findPlayer? p).bind (·.library.back?) |>.bind g.findObject? with
        | some o => #[o]
        | none => #[]
      let lands :=
        (g.handObjects p ++ g.exiledPlayable p ++ gyObjs ++ libTopObjs).filter (g.mayPlayLand p)
      if g.canPlayLand p then
        match lands[0]? with
        | some land => some (.playLand land.id)
        | none =>
          let backLands :=
            (g.handObjects p ++ g.exiledPlayable p ++ gyObjs ++ libTopObjs).filter (g.canPlayBackFaceLand p)
          match backLands[0]? with
          | some land => some (.playBackFaceLand land.id)
          | none => chooseActivate g p
      else
        chooseActivate g p

/-- Apply the heuristic once. Returns `none` if no actor or the action failed. -/
def step (g : Game) : Except String Game := do
  match g.actor with
  | none => throw "No player has an action"
  | some p =>
    match choose g p with
    | none => g.apply p .pass
    | some a => g.apply p a

/-- Run the heuristic until the game ends or `fuel` actions have been taken,
threading a non-zero `rng`. -/
def playWithRng (g : Game) (fuel : Nat) (rng : Rng) (hrng : rng.state ≠ 0) : Game :=
  let resolved := g.resolvePendingRandom rng hrng
  let rng1 := resolved.1
  let hrng1 : rng1.state ≠ 0 := g.resolvePendingRandom_ne_zero rng hrng
  let g := resolved.2
  match fuel with
  | 0 => g.logMsg "Stopped: action limit reached"
  | n + 1 =>
    if g.over then g
    else if !g.playersReceivePriority && g.pending == .none then
      -- Untap, or a cleanup with no CR 514.3a exception: recover by advancing.
      playWithRng (g.advanceStep) n rng1 hrng1
    else
      match step g with
      | .ok g' =>
        let resolved' := g'.resolvePendingRandom rng1 hrng1
        playWithRng resolved'.2 n resolved'.1 (g'.resolvePendingRandom_ne_zero rng1 hrng1)
      | .error e => g.logMsg s!"Agent error: {e}"

/-- Run the heuristic until the game ends or `fuel` actions have been taken. -/
def play (g : Game) (fuel : Nat := 400) (seed : UInt64 := 1) : Game :=
  playWithRng g fuel (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed)

end Mtg.Engine.Agent
