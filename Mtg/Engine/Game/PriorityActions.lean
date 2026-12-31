import Mtg.Engine.Game.Activation
import Mtg.Engine.Game.Decisions
import Mtg.Engine.Game.ManaSolver.Reachability

/-!
# Passing, paying, and conceding

`pay` while a cost is proposed, announcing optional additional generic
costs, `pass` (CR 117.3d), and `concede` (CR 104.3a).
-/

namespace Mtg.Engine
namespace Game

/-- Pay the locked-in cost (CR 601.2h / 602.2b). Spells and abilities that still
need an artifact or creature sacrificed, or a card discarded, wait for
that action. -/
def finishProposedSpell (g : Game) : Except String Game := do
  let some prop := g.proposedSpell | throw "No spell or ability is waiting to be paid for"
  -- CR 702.132a: After both players finish activating mana abilities and before
  -- the caster begins paying the total cost, the chosen assisting player may pay
  -- any amount of the generic mana in the spell's total cost.
  if prop.kind == .spell then
    if !prop.assistPaymentDone then
      if let some helper := prop.assistedBy? then
        if g.stillInGame helper then
          if let some spell := g.findObject? prop.spellId then
            let cap := g.assistMaxGeneric prop spell
            if cap > 0 then
              return (g.change (.pending (.resolutionChoice helper
                (.chooseOption (.assistPay cap))))).logMsg
                s!"{g.playerName helper} may pay up to {cap} generic mana to assist (CR 702.132a)"
    return (← g.payAndFinishProposedSpell prop)
  let spend := g.proposedManaSpend prop
  if !(g.findPlayer? prop.caster).any (fun pl => pl.manaPool.canPay prop.cost spend) ||
      !g.sourceStillPayable prop ||
      !g.canPayLife prop.caster prop.payLife then
    return (← g.reverseProposedSpell? (resumeContinuation := true))
  if prop.needsSacrificeOther then
    let excludeId := prop.sourceId.getD prop.spellId
    if (g.sacrificeCreatureOrArtifactChoices prop.caster excludeId).isEmpty then
      return (← g.reverseProposedSpell? (resumeContinuation := true))
  if !g.proposalDiscardPayable prop.caster prop then
    return (← g.reverseProposedSpell? (resumeContinuation := true))
  let g ← g.withProposalActionM .costAction fun g0 => do
    let paid ← g0.payCost prop.caster prop.cost spend (forObject := some prop.spellId)
      (forSource? := prop.sourceId) (isSpellCast := prop.kind == .spell)
    if prop.kind == .activatedAbility then pure paid
    else paid.payLifeCost prop.caster prop.payLife (forObject := some prop.spellId)
  if prop.kind == .turnFaceUp && !prop.needsSacrificeOther && !prop.needsDiscardCard && !prop.needsJumpStartDiscard then
    return g.completeTurnFaceUp prop.caster prop.spellId
  if let .unlockDoor rightDoor := prop.kind then
    if !prop.needsSacrificeOther && !prop.needsDiscardCard && !prop.needsJumpStartDiscard then
      return g.completeUnlockDoor prop.caster prop.spellId rightDoor
  if prop.kind == .activatedAbility then
    return (← g.beginActivationPayment prop)
  g.finishProposedSpellCosts .teamwork (!prop.resolutionCast)

/-- Pay the proposed spell or ability (CR 601.2h / 602.2b). If the cost
cannot be paid, the action is reversed (CR 734.1). -/
def pay (g : Game) (p : PlayerId) : Except String Game := do
  match g.pending with
  | .activateManaAbilities caster =>
    if caster != p then
      throw s!"Only {g.playerName caster} may pay (CR 601.2h)"
    g.finishProposedSpell
  | .resolutionChoice q (.chooseOption .assistManaWindow) =>
    if q != p then
      throw s!"Only {g.playerName q} may finish activating mana abilities for assist (CR 702.132a)"
    let g := (g.change (.pending .none)).logMsg
      s!"{g.playerName p} finishes activating mana abilities (CR 702.132a)"
    return g.advanceProposalWindow .afterPhyrexian
  | .resolutionChoice q (.chooseOption (.payBlockTax declarer assignments tax remTaxes restQueue)) =>
    if q != p then
      throw s!"Only {g.playerName q} may pay this blocking tax (CR 509.1f)"
    g.payBlockTaxForPlayer p declarer assignments tax remTaxes restQueue
  | .chooseMode _ =>
    throw "Choose a mode first (CR 601.2b)"
  | .chooseX _ =>
    throw "Choose a value for X first (CR 107.3a / 601.2b)"
  | .chooseTargets _ =>
    throw "Choose a target first (CR 601.2c)"
  | .chooseAdditionalCost _ =>
    throw "Choose an additional cost first (CR 601.2b)"
  | .chooseAlternativeCast _ _ =>
    throw "Choose whether to pay the alternative cost first (CR 601.2b)"
  | .payWard q spellId cost _ =>
    if p != q then
      throw s!"Only {g.playerName q} may pay ward"
    match cost.solePoisonCounters? with
    | some n =>
      let (g, _) := g.withFreshTaskScope fun g =>
        let g := g.record
          (GameEvent.poisoned g.turnNumber p n (cause := .costPayment .ward p (some spellId)))
        let phrase :=
          if n == 1 then "a poison counter" else s!"{englishNumber n} poison counters"
        (g.logMsg s!"{g.playerName p} gets {phrase} (ward)", ())
      return g.finishWardAndDrain
    | none =>
      match cost.items.toList with
      | [.payLife (.const n)] =>
        if n < 0 then throw "Invalid ward life cost"
        let g ← g.withFreshTaskScopeM fun g =>
          g.payLifeCost p n.toNat
            (forObject := some spellId)
            (cause := some (.costPayment .ward p (some spellId)))
        return g.finishWardAndDrain
      | _ =>
        match cost.collectEvidenceExpr? with
        | some ceExpr =>
          let minMv := (EvalExpr.evalValue g { controller := p } ceExpr).toNat
          if minMv == 0 then g.payWardCollectEvidence p #[]
          else throw s!"Choose cards from your graveyard with total mana value {minMv} or greater (choosePermanents) to collect evidence {minMv} (CR 701.59a)"
        | none => throw "No spell or ability is waiting to be paid for (CR 601.2h)"
  | _ => throw "No spell or ability is waiting to be paid for (CR 601.2h)"

/-- True when an additional-cost choice branch is a pure mana payment
(generic or colored, e.g. `"or pay {2}"` / `"or pay {B}"`). -/
def isManaAdditionalBranch (cs : CostSpec) : Bool :=
  cs.isManaOnly && (cs.mana.includesManaPayment || cs.soleGenericMana?.isSome)

/-- True when `announceAdditionalCostBranch` knows how to announce and collect
payment for `branch` (mana, forage, behold, blight, pay-life, sacrifice,
discard, choose-object, reveal, or any `CostPick`-based cost such as exile). -/
def isSupportedAdditionalBranch (branch : CostSpec) : Bool :=
  isManaAdditionalBranch branch ||
  branch.items.contains .forage ||
  branch.items.any (fun
    | .behold .. | .blight .. | .payLife .. | .sacrifice .. | .discard ..
    | .chooseObject .. | .reveal .. => true
    | _ => false) ||
  !(costPicksOfCostSpec branch).isEmpty

/-- True when `branch` of a spell's mandatory additional-cost choice is both
supported by `announceAdditionalCostBranch` and currently payable by `p`
(CR 601.2b). Returns `false` for unsupported branch kinds so agents never pick
a branch the engine would reject. -/
def additionalCostBranchPayable (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (branch : CostSpec) : Bool :=
  let gSneak := g.probeAfterUnpaidSneak prop
  let env : EvalEnv := { controller := p, sourceId := some prop.spellId }
  if isManaAdditionalBranch branch then true
  else if branch.items.contains .forage then
    gSneak.costPicksPayable p (some prop.spellId) #[.custom .forage]
  else if let some (quality, cnt) := branch.items.findSome? (fun
      | .behold sub cnt _ => some (sub, cnt) | _ => none) then
    g.beholdCandidateCount p quality (some prop.spellId) ≥ cnt
  else if let some amtExpr := branch.items.findSome? (fun
      | .blight amtExpr => some amtExpr | _ => none) then
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    n == 0 || !(gSneak.blightCandidates p (some prop.spellId) n).isEmpty
  else if let some amtExpr := branch.items.findSome? (fun
      | .payLife amtExpr => some amtExpr | _ => none) then
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    n == 0 || g.canPayLife p n
  else if let some sacPred? := branch.items.findSome? (fun
      | .sacrifice _ (.filter pred) => some (some pred)
      | .sacrifice .. => some none
      | _ => none) then
    !(gSneak.sacrificeOtherChoicesWithPred p prop.spellId sacPred?).isEmpty
  else if let some discPred? := branch.items.findSome? (fun
      | .discard _ .hand => some none
      | .discard _ (.matching pred) => some (some pred)
      | _ => none) then
    (gSneak.discardableHandIdsMatching p discPred?).size ≥
      (if prop.needsJumpStartDiscard then 2 else 1)
  else if let some (cnt, filters) := branch.items.findSome? (fun
      | .chooseObject cnt filters => some (cnt, filters) | _ => none) then
    let need := g.costCountSpecNeed env cnt
    need == 0 || (g.chooseObjectCostCandidates p prop.spellId filters).size ≥ need
  else if let some (cnt, pred) := branch.items.findSome? (fun
      | .reveal cnt pred => some (cnt, pred) | _ => none) then
    let need := g.costCountSpecNeed env cnt
    need == 0 || (g.revealHandCostCandidates p prop.spellId pred).size ≥ need
  else
    let picks := costPicksOfCostSpec branch
    !picks.isEmpty && gSneak.costPicksPayable p (some prop.spellId) picks

/-- Prefer paying extra generic mana when a mana additional-cost branch exists
and no non-mana additional-cost option is currently payable. Returns `false`
when the spell has no mana branch (e.g. Dusk Mangler, Monstrous Emergence,
Lethal Throwdown, Demand Answers). -/
def additionalCostChoosesGeneric (g : Game) (p : PlayerId) (prop : ProposedSpell) :
    Bool :=
  match g.findObject? prop.spellId with
  | none => true
  | some spell =>
    let face := g.baseCard spell
    let gSneak := g.probeAfterUnpaidSneak prop
    match g.additionalChoiceCostFor? spell face with
    | none => (gSneak.sacrificeCreatureOrArtifactChoices p prop.spellId).isEmpty
    | some branches =>
      if !branches.any isManaAdditionalBranch then false
      else
        !(branches.any fun cs =>
          !isManaAdditionalBranch cs && g.additionalCostBranchPayable p prop cs)

/-- Announce a specific 0-based branch `branchIdx` of a pending mandatory
additional-cost choice (CR 601.2b), supporting two-branch and multi-branch
choices (mana, forage, behold, blight, pay-life, sacrifice, discard,
choose-object, reveal, and `CostPick`-based costs such as exile). -/
def announceAdditionalCostBranch (g : Game) (p : PlayerId) (branchIdx : Nat) :
    Except String Game := do
  match g.pending with
  | .chooseAdditionalCost q =>
    if p != q then
      throw s!"Only {g.playerName q} may choose an additional cost (CR 601.2b)"
    let some prop := g.proposedSpell
      | throw "No spell is waiting for an additional cost (CR 601.2b)"
    let some spell := g.findObject? prop.spellId
      | throw "The spell left the stack"
    let baseFace := g.baseCard spell
    let some branches := g.additionalChoiceCostFor? spell baseFace
      | throw "That spell has no alternative additional cost"
    let some branch := branches[branchIdx]?
      | throw "Invalid additional cost choice (CR 601.2b)"
    let gSneak := g.probeAfterUnpaidSneak prop
    let env : EvalEnv := { controller := p, sourceId := some prop.spellId }
    if isManaAdditionalBranch branch then
      match branch.soleGenericMana? with
      | some n =>
        let g := g.record (GameEvent.announced g.turnNumber spell.id
          (costs := #[.genericMana n]))
        let prop' : ProposedSpell :=
          { prop with
            additionalGeneric := n
            additionalChoiceMana := ManaCost.empty
            needsForage := false
            needsBehold := none
            needsBlight := 0
            needsSacrificeOther := false
            sacrificeOtherPred? := none
            additionalChoiceCostSpec? := none
            needsDiscardCard := false
            discardCardPred? := none }
        let (_, newCost) := prop'.effectiveFaceAndCost g spell
        let g := g.changeProposals #[
          .cost newCost,
          .additionalGeneric n,
          .additionalChoiceMana ManaCost.empty,
          .needsForage false,
          .needsBehold none,
          .needsBlight 0,
          .needsSacrificeOther false,
          .sacrificeOtherPred none,
          .additionalChoiceCostSpec none,
          .needsDiscardCard false,
          .discardCardPred none ]
          |>.logMsg
            s!"{g.playerName p} chooses to pay \{{n}} as an additional cost (CR 601.2b)"
        return g.afterAdditionalCostAnnounced
      | none =>
        let extraMc := branch.mana
        let prop' : ProposedSpell :=
          { prop with
            additionalGeneric := 0
            additionalChoiceMana := extraMc
            needsForage := false
            needsBehold := none
            needsBlight := 0
            needsSacrificeOther := false
            sacrificeOtherPred? := none
            additionalChoiceCostSpec? := none
            needsDiscardCard := false
            discardCardPred? := none }
        let (_, newCost) := prop'.effectiveFaceAndCost g spell
        let g := g.changeProposals #[
          .cost newCost,
          .additionalGeneric 0,
          .additionalChoiceMana extraMc,
          .needsForage false,
          .needsBehold none,
          .needsBlight 0,
          .needsSacrificeOther false,
          .sacrificeOtherPred none,
          .additionalChoiceCostSpec none,
          .needsDiscardCard false,
          .discardCardPred none ]
          |>.logMsg s!"{g.playerName p} chooses to pay {extraMc} as an additional cost (CR 601.2b)"
        return g.afterAdditionalCostAnnounced
    else if branch.items.contains .forage then
      if !gSneak.costPicksPayable p (some prop.spellId) #[.custom .forage] then
        throw s!"{g.name spell} requires foraging (exile three cards from your graveyard or sacrifice a Food)"
      let g := g.changeProposals #[
        .additionalGeneric 0,
        .additionalChoiceMana ManaCost.empty,
        .needsForage true,
        .needsBehold none,
        .needsBlight 0,
        .needsSacrificeOther false,
        .sacrificeOtherPred none,
        .additionalChoiceCostSpec none,
        .needsDiscardCard false,
        .discardCardPred none ]
        |>.logMsg s!"{g.playerName p} chooses to forage as an additional cost (CR 601.2b / 701.61)"
      return g.afterAdditionalCostAnnounced
    else if let some (quality, cnt, ex) := branch.items.findSome? (fun
        | .behold quality cnt ex => some (quality, cnt, ex) | _ => none) then
      if g.beholdCandidateCount p quality (some prop.spellId) < cnt then
        throw s!"{g.name spell} requires beholding {cnt} {quality}(s)"
      let g := g.changeProposals #[
        .additionalGeneric 0,
        .additionalChoiceMana ManaCost.empty,
        .needsForage false,
        .needsBehold (some quality),
        .needsBeholdCount cnt,
        .needsBeholdExile ex,
        .needsBeholdChosen #[],
        .needsBlight 0,
        .needsSacrificeOther false,
        .sacrificeOtherPred none,
        .additionalChoiceCostSpec none,
        .needsDiscardCard false,
        .discardCardPred none ]
        |>.logMsg
          s!"{g.playerName p} chooses to behold a {quality} as an additional cost (CR 601.2b)"
      return g.afterAdditionalCostAnnounced
    else if let some amtExpr := branch.items.findSome? (fun
        | .blight amtExpr => some amtExpr | _ => none) then
      let n := (EvalExpr.evalValue g env amtExpr).toNat
      if n > 0 && (gSneak.blightCandidates p (some prop.spellId) n).isEmpty then
        throw s!"{g.name spell} requires blighting {n} (no creature can receive -1/-1 counters)"
      let g := g.changeProposals #[
        .additionalGeneric 0,
        .additionalChoiceMana ManaCost.empty,
        .needsForage false,
        .needsBehold none,
        .needsBlight n,
        .needsSacrificeOther false,
        .sacrificeOtherPred none,
        .additionalChoiceCostSpec none,
        .needsDiscardCard false,
        .discardCardPred none ]
        |>.logMsg
          s!"{g.playerName p} chooses to blight {n} as an additional cost (CR 601.2b / 701.68)"
      return g.afterAdditionalCostAnnounced
    else if let some amtExpr := branch.items.findSome? (fun
        | .payLife amtExpr => some amtExpr | _ => none) then
      let n := (EvalExpr.evalValue g env amtExpr).toNat
      if n > 0 && !g.canPayLife p n then
        throw s!"{g.name spell} requires paying {n} life"
      let g := g.changeProposals #[
        .additionalGeneric 0,
        .additionalChoiceMana ManaCost.empty,
        .needsForage false,
        .payLife (prop.payLife + n),
        .needsBehold none,
        .needsBlight 0,
        .needsSacrificeOther false,
        .sacrificeOtherPred none,
        .additionalChoiceCostSpec none,
        .needsDiscardCard false,
        .discardCardPred none ]
        |>.logMsg
          s!"{g.playerName p} chooses to pay {n} life as an additional cost (CR 601.2b)"
      return g.afterAdditionalCostAnnounced
    else if let some sacPred? := branch.items.findSome? (fun
        | .sacrifice _ (.filter pred) => some (some pred)
        | .sacrifice .. => some none
        | _ => none) then
      let phrase := branch.toInlinePhrase
      let what :=
        if phrase.startsWith "sacrifice " then (phrase.drop 10).copy
        else if !phrase.isEmpty then phrase
        else "an artifact or creature"
      if (gSneak.sacrificeOtherChoicesWithPred p prop.spellId sacPred?).isEmpty then
        throw s!"{g.name spell} requires sacrificing {what}"
      let g := g.changeProposals #[
        .additionalGeneric 0,
        .additionalChoiceMana ManaCost.empty,
        .needsForage false,
        .needsBehold none,
        .needsBlight 0,
        .needsSacrificeOther true,
        .sacrificeOtherPred sacPred?,
        .additionalChoiceCostSpec none,
        .needsDiscardCard false,
        .discardCardPred none ]
        |>.logMsg
          s!"{g.playerName p} chooses to sacrifice {what} (CR 601.2b)"
      return g.afterAdditionalCostAnnounced
    else if let some discPred? := branch.items.findSome? (fun
        | .discard _ .hand => some none
        | .discard _ (.matching pred) => some (some pred)
        | _ => none) then
      if (gSneak.discardableHandIdsMatching p discPred?).size < (if prop.needsJumpStartDiscard then 2 else 1) then
        throw s!"{g.name spell} requires discarding a card"
      let g := g.changeProposals #[
        .additionalGeneric 0,
        .additionalChoiceMana ManaCost.empty,
        .needsForage false,
        .needsBehold none,
        .needsBlight 0,
        .needsSacrificeOther false,
        .sacrificeOtherPred none,
        .additionalChoiceCostSpec none,
        .needsDiscardCard true,
        .discardCardPred discPred? ]
        |>.logMsg
          s!"{g.playerName p} chooses to discard a card as an additional cost (CR 601.2b)"
      return g.afterAdditionalCostAnnounced
    else if let some (cnt, filters) := branch.items.findSome? (fun
        | .chooseObject cnt filters => some (cnt, filters) | _ => none) then
      let need := g.costCountSpecNeed env cnt
      if need > 0 && (g.chooseObjectCostCandidates p prop.spellId filters).size < need then
        throw s!"{g.name spell} requires {branch.toInlinePhrase}"
      let g := g.changeProposals #[
        .additionalGeneric 0,
        .additionalChoiceMana ManaCost.empty,
        .needsForage false,
        .needsBehold none,
        .needsBlight 0,
        .needsSacrificeOther false,
        .sacrificeOtherPred none,
        .additionalChoiceCostSpec (some branch),
        .chooseObjectCostDone false,
        .needsDiscardCard false,
        .discardCardPred none ]
        |>.logMsg
          s!"{g.playerName p} chooses to {branch.toInlinePhrase} as an additional cost (CR 601.2b)"
      return g.afterAdditionalCostAnnounced
    else if let some (cnt, pred) := branch.items.findSome? (fun
        | .reveal cnt pred => some (cnt, pred) | _ => none) then
      let need := g.costCountSpecNeed env cnt
      if need > 0 && (g.revealHandCostCandidates p prop.spellId pred).size < need then
        throw s!"{g.name spell} requires {branch.toInlinePhrase}"
      let g := g.changeProposals #[
        .additionalGeneric 0,
        .additionalChoiceMana ManaCost.empty,
        .needsForage false,
        .needsBehold none,
        .needsBlight 0,
        .needsSacrificeOther false,
        .sacrificeOtherPred none,
        .additionalChoiceCostSpec (some branch),
        .chooseObjectCostDone false,
        .needsDiscardCard false,
        .discardCardPred none ]
        |>.logMsg
          s!"{g.playerName p} chooses to {branch.toInlinePhrase} as an additional cost (CR 601.2b)"
      return g.afterAdditionalCostAnnounced
    else
      let picks := costPicksOfCostSpec branch
      if picks.isEmpty then
        throw "That spell has no alternative additional cost"
      if !gSneak.costPicksPayable p (some prop.spellId) picks then
        throw s!"{g.name spell} requires {branch.toInlinePhrase}"
      let g := g.changeProposals #[
        .additionalGeneric 0,
        .additionalChoiceMana ManaCost.empty,
        .needsForage false,
        .needsBehold none,
        .needsBlight 0,
        .needsSacrificeOther false,
        .sacrificeOtherPred none,
        .additionalChoiceCostSpec (some branch),
        .needsDiscardCard false,
        .discardCardPred none ]
        |>.logMsg
          s!"{g.playerName p} chooses to {branch.toInlinePhrase} as an additional cost (CR 601.2b)"
      return g.afterAdditionalCostAnnounced
  | _ => throw "Not time to choose an additional cost (CR 601.2b)"

/-- Announce whether to pay extra mana (`payGeneric = true`) or the non-mana
option (`payGeneric = false`) as an additional cost (CR 601.2b), before targets
(CR 601.2c). Rejects `payGeneric = true` when the spell has no mana branch; for
multi-branch non-mana choices (e.g. Dusk Mangler), use `Action.chooseMode idx`
to select a specific branch. -/
def announceAdditionalCost (g : Game) (p : PlayerId) (payGeneric : Bool) :
    Except String Game := do
  match g.pending with
  | .chooseAdditionalCost q =>
    if p != q then
      throw s!"Only {g.playerName q} may choose an additional cost (CR 601.2b)"
    let some prop := g.proposedSpell
      | throw "No spell is waiting for an additional cost (CR 601.2b)"
    let some spell := g.findObject? prop.spellId
      | throw "The spell left the stack"
    let some branches := g.additionalChoiceCostFor? spell (g.baseCard spell)
      | throw "That spell has no alternative additional cost"
    if payGeneric then
      match branches.findIdx? isManaAdditionalBranch with
      | some idx => g.announceAdditionalCostBranch p idx
      | none => throw "That spell has no extra-mana additional cost option (CR 601.2b)"
    else
      let nonManaIdx? : Option Nat :=
        branches.findIdx? (fun cs => !isManaAdditionalBranch cs && g.additionalCostBranchPayable p prop cs)
          <|> branches.findIdx? (fun cs => !isManaAdditionalBranch cs && isSupportedAdditionalBranch cs)
      match nonManaIdx? with
      | some idx => g.announceAdditionalCostBranch p idx
      | none => throw "That spell has no alternative additional cost"
  | _ => throw "Not time to choose an additional cost (CR 601.2b)"

def pass (g : Game) (p : PlayerId) : Except String Game := do
  if g.over then
    throw "The game is over"
  if g.pending != .none then
    throw "A required choice is still pending"
  if !g.playersReceivePriority then
    throw "No player receives priority right now (CR 117.3a / 514.3)"
  if g.priority != p then
    throw "You don't have priority"
  let g := g.logMsg s!"{g.playerName p} passes priority"
  let g := g.change (.consecutivePasses (g.consecutivePasses + 1))
  if g.consecutivePasses ≥ g.livingPlayers.size then
    let g := g.change (.consecutivePasses 0)
    if !g.stack.isEmpty then
      let g := g.resolveTop
      return (g.ensureControlOwner g.activePlayer).runUntilIdleOrPrompt 0
    else
      return g.advanceStep
  else
    return g.change (.priority (g.nextLiving p))

def concede (g : Game) (p : PlayerId) : Game :=
  if !g.stillInGame p then g
  else
    let pName := g.playerName p
    let mates :=
      g.players.filter (fun m => m.id != p && g.stillInGame m.id && g.areTeammates p m.id) |>.map (·.id)
    let g := g.record (GameEvent.playerLost g.turnNumber p .conceded (cause := some (.gameRule .playerLeftGame)))
    let g := g.logMsg s!"{pName} concedes (CR 104.3a)"
    let g :=
      mates.foldl (fun acc mid =>
        let mName := acc.playerName mid
        let acc := acc.record (GameEvent.playerLost acc.turnNumber mid .conceded
          (cause := some (.gameRule .playerLeftGame)))
        acc.logMsg s!"{mName} concedes with their team (CR 810.8a)") g
    match g.decideGameIfFinished with
    | some finished => finished.completeActiveResolutions
    | none =>
      let wasPregame :=
        g.pregameRandom != .none || !g.mulliganToDeclare.isEmpty ||
          !g.willMulligan.isEmpty || !g.mulliganToBottom.isEmpty ||
          g.awaitingOpeningBegin ||
          match g.pending with
          | .declareMulligan _ => true
          | .resolutionChoice _ (.chooseOption (.chooseCommanderColor ..)) => true
          | _ => false
      let savedPriority := g.queuedPriorityRecipient?
      let wasIdlePriority := g.pending == .none && savedPriority.isNone && g.tasks.isEmpty
      let wasAssigningCombatDamage : Option Bool :=
        match g.pending with
        | .assignCombatDamage _ fa => some fa
        | _ => none
      let midResolutionOrBatch :=
        g.currentBatch.isSome || !g.continuations.isEmpty ||
          g.tasks.any (fun
            | .work _ | .interp _ | .sbaFixpoint _ | .driver .finishResolution => true
            | _ => false)
      g.runConcedeTail {
        remaining := #[p] ++ mates
        wasPregame
        midResolutionOrBatch
        wasIdlePriority
        savedPriority
        wasAssigningCombatDamage
      }

/-- Maximum generic cost reduction a legal target of spell `face` can provide
(mirroring `Casting.lockInTargetCostReduction`, CR 601.2c,f). -/
def maxSpellTargetGenericReduction (g : Game) (p : PlayerId) (o : GameObject)
    (face : CardDef) : Nat :=
  let tcs := g.evalLayer3 o
  let spellObj : GameObject :=
    { o with
      zone := .stack
      controller := some p
      printed := face
      status := { o.status with faceDown := (face.name == "") } }
  let faceStatics := g.staticAbilities spellObj
  let hasTargetRed := faceStatics.any fun
    | .costModifier cond? .thisSpell (.reduceGeneric amt) =>
      cond?.any Condition.mentionsTarget || amt.mentionsTarget
    | _ => false
  let spellPredMentionsTargets (pr : ObjectPred) : Bool :=
    let fold : ExprFold Bool := {
      shortCircuit := id
      onObjectPred := fun op acc => acc || match op with | .targets _ => true | _ => false
    }
    fold.foldObjectPred false pr
  let hasBfSpellTargetRed := g.battlefieldAndEmblems.any fun bObj =>
    (g.staticAbilities bObj).any fun
      | .costModifier _ (.spells _ sp ..) (.reduceGeneric _) => spellPredMentionsTargets sp
      | _ => false
  if !hasTargetRed && !hasBfSpellTargetRed then 0
  else
    let tgts : Array Target :=
      if face.isModal then
        face.modes.foldl (fun acc e =>
          let m := g.expandEachOpponentEffect p (if tcs.isEmpty then e else TextChange.applyEffect tcs e)
            (sourceId := some o.id)
          if g.modeIsChoosable p m (some o.id) then
            acc ++ g.legalTargets p m (some o.id)
          else acc) #[]
      else
        g.legalTargetsForFace p face none tcs (some o.id)
    tgts.foldl (fun best tgt =>
      match tgt with
      | .permanent _ =>
        let spellEnv : EvalEnv :=
          { controller := p
            sourceId := some o.id
            targetSlots := #[#[tgt]] }
        let selfRed := faceStatics.foldl (fun acc ab =>
          match ab with
          | .costModifier cond? .thisSpell (.reduceGeneric amt) =>
            if (cond?.any Condition.mentionsTarget || amt.mentionsTarget) &&
                cond?.all (EvalExpr.evalCondition g spellEnv) then
              acc + (EvalExpr.evalValue g spellEnv amt).toNat
            else acc
          | _ => acc) 0
        let bfRed :=
          if !hasBfSpellTargetRed then 0
          else
            let probeG : Game := { g with stack := g.stack.push { objectId := spellObj.id, controller := p, targets := #[tgt] } }
            probeG.battlefieldAndEmblems.foldl (fun acc bObj =>
              let bCtrl := (probeG.controllerOf bObj).getD bObj.owner
              if !probeG.stillInGame bCtrl then acc
              else
                let bEnv : EvalEnv := { controller := bCtrl, sourceId := some bObj.id }
                (probeG.staticAbilities bObj).foldl (fun acc sab =>
                  match sab with
                  | .costModifier cond? (.spells casterFilter spellPred nth? notFrom? activeZones fromZone? duringYourTurnOnly _ secondFromZone? exceptCtrlTurn) (.reduceGeneric amt) =>
                    let fromZOk :=
                      match fromZone?, secondFromZone? with
                      | none, none => true
                      | some z1, none => o.zone.kind == z1
                      | none, some z2 => o.zone.kind == z2
                      | some z1, some z2 => o.zone.kind == z1 || o.zone.kind == z2
                    if spellPredMentionsTargets spellPred &&
                        activeZones.contains bObj.zone.kind &&
                        EvalExpr.matchesPlayerFilter probeG bEnv casterFilter p &&
                        (!duringYourTurnOnly || probeG.isOnActiveTeam bCtrl) &&
                        (!exceptCtrlTurn || !probeG.isOnActiveTeam p) &&
                        notFrom?.all (fun zk => o.zone.kind != zk) &&
                        fromZOk &&
                        nth?.all (fun n => probeG.countMatchingSpellsCastThisTurn p bEnv spellPred + 1 == n) &&
                        cond?.all (EvalExpr.evalCondition probeG bEnv) &&
                        EvalExpr.evalObjectPred probeG bEnv (.live spellObj) spellPred then
                      acc + (EvalExpr.evalValue probeG bEnv amt).toNat
                    else acc
                  | _ => acc) acc) 0
        max best (selfRed + bfRed)
      | _ => best) 0

/-- Whether any active battlefield permanent or emblem has a static ability that
increases the generic cost of activated abilities based on their targets (CR 601.2f). -/
def hasAnyAbilityTargetCostIncrease (g : Game) : Bool :=
  g.battlefieldAndEmblems.any fun perm =>
    (g.staticAbilities perm).any fun
      | .costModifier _ (.abilities _ _ _ (some _) none _) (.increaseGeneric _) => true
      | _ => false

/-- Whether any active battlefield permanent or emblem has a static ability that
reduces the generic cost of activated abilities based on their targets (CR 601.2f). -/
def hasAnyAbilityTargetCostReduction (g : Game) : Bool :=
  g.battlefieldAndEmblems.any fun perm =>
    (g.staticAbilities perm).any fun
      | .costModifier _ (.abilities _ _ _ (some _) _ _) (.reduceGeneric _) => true
      | _ => false

/-- Target-based generic cost increase from battlefield/emblem statics when player `p`
activates `ab` on `o` with target group `targets` (mirrors `Casting.lockInTargetCostReduction`, CR 601.2f). -/
def abilityTargetGenericIncreaseForGroup (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (targets : Array Target) : Nat :=
  let permTargetObjs : Array GameObject :=
    targets.filterMap fun
      | .permanent oid => g.findObject? oid
      | _ => none
  if permTargetObjs.isEmpty then 0
  else
    g.battlefieldAndEmblems.foldl (fun acc bObj =>
      let bCtrl := (g.controllerOf bObj).getD bObj.owner
      if !g.stillInGame bCtrl then acc
      else
        let bEnv : EvalEnv := { controller := bCtrl, sourceId := some bObj.id }
        (g.staticAbilities bObj).foldl (fun acc sab =>
          match sab with
          | .costModifier cond? (.abilities act tag? sc (some tgtPred) none yourTurnOnly) (.increaseGeneric amt) =>
            let tagOk := match tag? with
              | none => true
              | some t => ab.tag? == some t || (match t with | .equip _ => ab.isEquip | _ => false)
            let srcOk := sc.zones.zones.contains o.zone.kind && EvalExpr.evalObjectPred g bEnv (.live o) sc.pred
            let tgtOk := permTargetObjs.any (fun tgtO => EvalExpr.evalObjectPred g bEnv (.live tgtO) tgtPred)
            let turnOk := !yourTurnOnly || g.isOnActiveTeam bCtrl
            if tagOk && srcOk && tgtOk && turnOk &&
                EvalExpr.matchesPlayerFilter g bEnv act p &&
                cond?.all (EvalExpr.evalCondition g bEnv) then
              acc + (EvalExpr.evalValue g bEnv amt).toNat
            else acc
          | _ => acc) acc) 0

/-- Target-based generic cost increase for a single target `tgt` (CR 601.2f). -/
def abilityTargetGenericIncreaseFor (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (tgt : Target) : Nat :=
  g.abilityTargetGenericIncreaseForGroup p o ab #[tgt]

/-- Target-based generic cost reduction (`nActTarget + nEquip + nBfTargetAct`) when
player `p` activates `ab` on `o` with target group `targets` (mirrors `Casting.lockInTargetCostReduction`). -/
def abilityTargetGenericReductionForGroup (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (targets : Array Target) : Nat :=
  let targetReds := ab.costReductions.filter (·.mentionsTarget)
  let nActTarget :=
    if targetReds.isEmpty || targets.isEmpty then 0
    else EvalExpr.evalActivationCostReductions g p (some o.id) targetReds targets
  let nEquip :=
    match (targets[0]? : Option Target) with
    | some (.permanent oid) =>
      match g.findObject? oid with
      | none => 0
      | some tgtO =>
        let oEnv : EvalEnv :=
          { controller := (g.controllerOf tgtO).getD tgtO.owner, sourceId := some tgtO.id }
        (g.staticAbilities tgtO).foldl (fun acc sab =>
          match sab with
          | .costModifier cond? (.abilities act tag? sc (some tgtPred) none) (.reduceGeneric amt) =>
            let tagOk := match tag? with
              | none => true
              | some t => ab.tag? == some t || (match t with | .equip _ => ab.isEquip | _ => false)
            let srcOk := EvalExpr.evalObjectPred g oEnv (.live o) sc.pred
            if tagOk && srcOk &&
                EvalExpr.matchesPlayerFilter g oEnv act p &&
                cond?.all (EvalExpr.evalCondition g oEnv) &&
                EvalExpr.evalObjectPred g oEnv (.live tgtO) tgtPred then
              acc + (EvalExpr.evalValue g oEnv amt).toNat
            else acc
          | _ => acc) 0
    | _ => 0
  let permTargetObjs : Array GameObject :=
    targets.filterMap fun
      | .permanent oid => g.findObject? oid
      | _ => none
  let nBfTargetAct :=
    if permTargetObjs.isEmpty then 0
    else
      let (lo, hi) := g.turnEventRange g.turnNumber
      g.battlefieldAndEmblems.foldl (fun acc bObj =>
        let bCtrl := (g.controllerOf bObj).getD bObj.owner
        if !g.stillInGame bCtrl then acc
        else
          let bEnv : EvalEnv := { controller := bCtrl, sourceId := some bObj.id }
          (g.staticAbilities bObj).foldl (fun acc sab =>
            match sab with
            | .costModifier cond? (.abilities act tag? sc (some tgtPred) nth? yourTurnOnly) (.reduceGeneric amt) =>
              let isSelfEquipRule :=
                nth?.isNone && !yourTurnOnly &&
                  permTargetObjs.any (fun tObj => tObj.id == bObj.id)
              if isSelfEquipRule then acc
              else
                let tagOk := match tag? with
                  | none => true
                  | some t => ab.tag? == some t || (match t with | .equip _ => ab.isEquip | _ => false)
                let srcOk := sc.zones.zones.contains o.zone.kind && EvalExpr.evalObjectPred g bEnv (.live o) sc.pred
                let tgtOk := permTargetObjs.any (fun tgtO => EvalExpr.evalObjectPred g bEnv (.live tgtO) tgtPred)
                let turnOk := !yourTurnOnly || g.isOnActiveTeam bCtrl
                let nthOk :=
                  match nth? with
                  | none => true
                  | some n =>
                    let priorCount := Id.run do
                      let mut cnt : Nat := 0
                      for h : idx in [lo:min hi g.events.size] do
                        match (g.events[idx]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
                        | .rules (.cast (.abilityActivated aid srcSnap q (.nonMana _ isEq isPu _ _ _ _))) =>
                          if q == p &&
                              (match tag? with | none => true | some (.equip _) => isEq | some .powerUp => isPu | _ => true) &&
                              EvalExpr.evalObjectPred g bEnv (.lki srcSnap) sc.pred then
                            let prevTgts := (GameEvent.lastKnownTargetsOf? g.events aid).getD #[]
                            let prevTgtMatched := prevTgts.any fun
                              | .permanent pid =>
                                match g.findObject? pid with
                                | some po => EvalExpr.evalObjectPred g bEnv (.live po) tgtPred
                                | none => (g.lastKnownBefore? pid).any (fun eo => EvalExpr.evalObjectPred g bEnv (.lki eo) tgtPred)
                              | _ => false
                            if prevTgtMatched then cnt := cnt + 1
                        | _ => pure ()
                      return cnt
                    priorCount + 1 == n
                if tagOk && srcOk && tgtOk && turnOk && nthOk &&
                    EvalExpr.matchesPlayerFilter g bEnv act p &&
                    cond?.all (EvalExpr.evalCondition g bEnv) then
                  acc + (EvalExpr.evalValue g bEnv amt).toNat
                else acc
            | _ => acc) acc) 0
  nActTarget + nEquip + nBfTargetAct

/-- Target-based generic cost reduction for a single target `tgt` (CR 601.2f). -/
def abilityTargetGenericReductionFor (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (tgt : Target) : Nat :=
  g.abilityTargetGenericReductionForGroup p o ab #[tgt]

/-- Enumerate representative legal target groups for `spec` on activated ability `ab`
of `o` by `p` (supporting multi-slot specs such as Wayta's two-creature fight discount
and multi-target slots while bounding branching on large boards). -/
private def abilityLegalTargetGroupsForSpec (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (hasInc : Bool) (rawSpec : TargetSpec) : Array (Array Target) :=
  let spec := g.expandForEachSpec p rawSpec (sourceId := some o.id)
  let spec := g.pruneInactiveOnlyIfSpec p spec (some o.id)
  match spec.slots.toList with
  | [] => #[]
  | [slot] =>
    if slot.minCount ≤ 1 then
      (g.legalTargetsForSpec p spec (some o.id)).map fun t => #[t]
    else
      let raw := g.legalTargetsForSlot p slot (some o.id)
      let cands :=
        match slot.groupConstraint? with
        | some gc => raw.filter fun t => g.satisfiesGroupConstraint p (some o.id) gc #[t]
        | none => raw
      let minReq := slot.minCount
      if cands.size < minReq then #[]
      else
        let isOwn (t : Target) : Bool :=
          match t with
          | .permanent oid => (g.findObject? oid).any (g.controlledBy · p)
          | _ => false
        let isUntaxed (t : Target) : Bool :=
          !hasInc || g.abilityTargetGenericIncreaseForGroup p o ab #[t] == 0
        let prioritized :=
          cands.filter (fun t => isOwn t && isUntaxed t) ++
          cands.filter (fun t => !isOwn t && isUntaxed t) ++
          cands.filter (fun t => isOwn t && !isUntaxed t) ++
          cands.filter (fun t => !isOwn t && !isUntaxed t)
        Id.run do
          let mut out : Array (Array Target) := #[]
          if let some grp := g.findValidTargetsForCount p (some o.id) prioritized minReq slot.groupConstraint? then
            out := out.push grp
          if let some grp := g.findValidTargetsForCount p (some o.id) cands minReq slot.groupConstraint? then
            if !out.contains grp then out := out.push grp
          return out
  | _ =>
    let totalPos := spec.totalPositions
    let distinctGrps := spec.distinctPosGroups
    let rawConstraintGrps := spec.constraintPosGroups
    let isOwn (t : Target) : Bool :=
      match t with
      | .permanent oid => (g.findObject? oid).any (g.controlledBy · p)
      | _ => false
    let isUntaxed (t : Target) : Bool :=
      !hasInc || g.abilityTargetGenericIncreaseForGroup p o ab #[t] == 0
    let selectRepresentatives (cands : Array Target) : Array Target :=
      if cands.size ≤ 8 then
        cands.filter (fun t => isOwn t && isUntaxed t) ++
        cands.filter (fun t => !isOwn t && isUntaxed t) ++
        cands.filter (fun t => isOwn t && !isUntaxed t) ++
        cands.filter (fun t => !isOwn t && !isUntaxed t)
      else
        let ownU := (cands.filter (fun t => isOwn t && isUntaxed t)).extract 0 3
        let oppU := (cands.filter (fun t => !isOwn t && isUntaxed t)).extract 0 2
        let ownT := (cands.filter (fun t => isOwn t && !isUntaxed t)).extract 0 2
        let oppT := (cands.filter (fun t => !isOwn t && !isUntaxed t)).extract 0 1
        ownU ++ oppU ++ ownT ++ oppT
    let bucketChosen (chosen : Array (Nat × Target)) : Array (Array Target) := Id.run do
      let mut out : Array (Array Target) := Array.replicate spec.slots.size #[]
      for (pos, t) in chosen do
        let si := spec.slotIndexOfPos pos
        if h : si < out.size then
          out := out.set si ((out[si]'h).push t) h
      return out
    let rec go (fuel : Nat) (pos : Nat) (chosen : Array (Nat × Target))
        (acc : Array (Array Target)) : Array (Array Target) :=
      if acc.size ≥ 64 then acc
      else
        match fuel with
        | 0 => acc
        | fuel + 1 =>
          if pos ≥ totalPos then
            let grp := chosen.map (·.2)
            if acc.contains grp then acc else acc.push grp
          else
            let si := spec.slotIndexOfPos pos
            match spec.slots[si]? with
            | none => acc
            | some slot =>
              let priorSlots := bucketChosen chosen
              let raw := g.legalTargetsForSlot p slot (some o.id) none priorSlots
              let cands :=
                match slot.groupConstraint? with
                | some gc => raw.filter fun t => g.satisfiesGroupConstraint p (some o.id) gc #[t]
                | none => raw
              let reps := selectRepresentatives cands
              let compatible (t : Target) : Bool :=
                chosen.all (fun (j, u) =>
                  !(u == t && distinctGrps.any (fun grp => grp.contains pos && grp.contains j))) &&
                rawConstraintGrps.all (fun (gc, grp) =>
                  if !grp.contains pos then true
                  else
                    let inGrp := (chosen.filter fun (j, _) => grp.contains j).map (·.2)
                    g.satisfiesGroupConstraint p (some o.id) gc (inGrp.push t))
              let acc :=
                reps.foldl (fun a t =>
                  if a.size ≥ 64 || !compatible t then a
                  else go fuel (pos + 1) (chosen.push (pos, t)) a) acc
              if spec.isOptionalPos pos && acc.size < 64 then
                let nextPos := max (pos + 1) (spec.posRangeOfSlot si).2
                go fuel nextPos chosen acc
              else acc
    go (totalPos + 1) 0 #[] #[]

/-- Legal target groups across `modes` of activated ability `ab` on `o` for player `p`. -/
def abilityLegalTargetGroupsForModes (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (modes : Array Effect) (hasInc : Bool := false) : Array (Array Target) :=
  if ab.isEquipWorthy && ab.effect.targetSpec == .creatureYouControl then
    (g.legalTargetsForSpec p .worthyCreatureYouControl (some o.id)).map fun t => #[t]
  else
    match ab.equipSubtype? with
    | some t =>
      if ab.effect.targetSpec == .creatureYouControl then
        (g.legalTargetsForSpec p (.creatureYouControlSubtype t) (some o.id)).map fun tg => #[tg]
      else
        modes.foldl (fun acc m =>
          if g.modeIsChoosable p m (some o.id) then
            let m' := g.expandEachOpponentEffect p m (sourceId := some o.id)
            acc ++ g.abilityLegalTargetGroupsForSpec p o ab hasInc m'.effectiveTargetSpec
          else acc) #[]
    | none =>
      modes.foldl (fun acc m =>
        if g.modeIsChoosable p m (some o.id) then
          let m' := g.expandEachOpponentEffect p m (sourceId := some o.id)
          acc ++ g.abilityLegalTargetGroupsForSpec p o ab hasInc m'.effectiveTargetSpec
        else acc) #[]

/-- Legal targets across `modes` of activated ability `ab` on `o` for player `p`. -/
def abilityLegalTargetsForModes (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (modes : Array Effect) : Array Target :=
  if ab.isEquipWorthy && ab.effect.targetSpec == .creatureYouControl then
    g.legalTargetsForSpec p .worthyCreatureYouControl (some o.id)
  else
    match ab.equipSubtype? with
    | some t =>
      if ab.effect.targetSpec == .creatureYouControl then
        g.legalTargetsForSpec p (.creatureYouControlSubtype t) (some o.id)
      else
        modes.foldl (fun acc m =>
          if g.modeIsChoosable p m (some o.id) then
            acc ++ g.legalTargets p (g.expandEachOpponentEffect p m (sourceId := some o.id)) (some o.id)
          else acc) #[]
    | none =>
      modes.foldl (fun acc m =>
        if g.modeIsChoosable p m (some o.id) then
          acc ++ g.legalTargets p (g.expandEachOpponentEffect p m (sourceId := some o.id)) (some o.id)
        else acc) #[]

/-- Candidate locked-in mana costs for activating `ab` on `o` as `p`, accounting
for target-based increases (applied before reductions per CR 601.2f) and target-based
reductions across legal target groups. When `chosenMode?` is provided, only considers that mode. -/
def abilityCandidateManaCosts (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) (isTurnFaceUp : Bool := false)
    (chosenX : Option Nat := none) (chosenMode? : Option Effect := none) : Array ManaCost :=
  if isTurnFaceUp then #[ab.cost.mana]
  else
    let targetReds := ab.costReductions.filter (·.mentionsTarget)
    let hasInc := g.hasAnyAbilityTargetCostIncrease
    let hasRed := !targetReds.isEmpty || g.hasAnyAbilityTargetCostReduction
    let baseCost := g.activationManaCost p ab (some o) (chosenX := chosenX)
    if !hasInc && !hasRed then #[baseCost]
    else
      let modes := match chosenMode? with
        | some m => #[m]
        | none => ab.allModes.filter (g.modeIsChoosable p · (some o.id))
      let anyModeAllowsZero : Bool :=
        modes.isEmpty || modes.any (fun m => m.targetSpec.isEmpty || m.targetSpec.allowsZero || m.allowsZeroTargets)
      let legalGroups := g.abilityLegalTargetGroupsForModes p o ab modes (hasInc := hasInc)
      let init : Array ManaCost := if anyModeAllowsZero || legalGroups.isEmpty then #[baseCost] else #[]
      legalGroups.foldl (fun acc tgts =>
        let inc := if hasInc then g.abilityTargetGenericIncreaseForGroup p o ab tgts else 0
        let red := if hasRed then g.abilityTargetGenericReductionForGroup p o ab tgts else 0
        let mc :=
          if inc == 0 then baseCost.reduceGeneric red
          else (g.activationManaCost p ab (some o) (chosenX := chosenX) (extraIncrease := inc)).reduceGeneric red
        if acc.contains mc then acc else acc.push mc) init

/-- Maximum generic cost reduction a legal target group of activated ability `ab` on `o`
can provide (`nActTarget + nEquip + nBfTargetAct`, mirroring `Casting.lockInTargetCostReduction`,
CR 602.2b / 601.2c,f). -/
def maxAbilityTargetGenericReduction (g : Game) (p : PlayerId) (o : GameObject)
    (ab : ActivatedAbility) : Nat :=
  let targetReds := ab.costReductions.filter (·.mentionsTarget)
  if targetReds.isEmpty && !g.hasAnyAbilityTargetCostReduction then 0
  else
    (g.abilityLegalTargetGroupsForModes p o ab ab.allModes).foldl (fun best tgts =>
      max best (g.abilityTargetGenericReductionForGroup p o ab tgts)) 0

/-- Whether any active battlefield permanent or emblem has a static ability that
increases the generic cost of spells based on their targets (CR 601.2f). -/
def hasAnySpellTargetCostIncrease (g : Game) : Bool :=
  let mentionsTargets (p : ObjectPred) : Bool :=
    let fold : ExprFold Bool := {
      shortCircuit := id
      onObjectPred := fun op acc => acc || match op with | .targets _ => true | _ => false
    }
    fold.foldObjectPred false p
  g.battlefieldAndEmblems.any fun perm =>
    (g.staticAbilities perm).any fun
      | .costModifier _ (.spells _ spellPred ..) (.increaseGeneric _) => mentionsTargets spellPred
      | _ => false

/-- Evaluate a spell predicate containing `.targets` against a hypothetical spell object
`spellObj` targeting `tgt` (used for agent affordability and target selection). -/
private partial def evalHypotheticalSpellTargetPred (g : Game) (bEnv : EvalEnv)
    (spellObj : GameObject) (tgt : Target) : ObjectPred → Bool
  | .targets (.object tgtExpr) =>
    match tgt with
    | .permanent oid | .card oid => (EvalExpr.evalObjects g bEnv tgtExpr).any (·.id? == some oid)
    | .player _ => false
  | .targets (.player whoExpr) =>
    match tgt with
    | .player pid => (EvalExpr.evalPlayer g bEnv whoExpr).contains pid
    | _ => false
  | .targets (.either tgtExpr whoExpr) =>
    match tgt with
    | .permanent oid | .card oid => (EvalExpr.evalObjects g bEnv tgtExpr).any (·.id? == some oid)
    | .player pid => (EvalExpr.evalPlayer g bEnv whoExpr).contains pid
  | .all ps => ps.all (evalHypotheticalSpellTargetPred g bEnv spellObj tgt)
  | .any ps => ps.any (evalHypotheticalSpellTargetPred g bEnv spellObj tgt)
  | other => EvalExpr.evalObjectPred g bEnv (.live spellObj) other

/-- Target-based generic cost increase from battlefield/emblem statics when player `p`
casts `spellObj` targeting `tgt` (mirrors `Casting.lockInTargetCostReduction`, CR 601.2f). -/
def spellTargetGenericIncreaseFor (g : Game) (p : PlayerId) (spellObj : GameObject)
    (origZone : ZoneKind) (tgt : Target) : Nat :=
  let mentionsTargets (pr : ObjectPred) : Bool :=
    let fold : ExprFold Bool := {
      shortCircuit := id
      onObjectPred := fun op acc => acc || match op with | .targets _ => true | _ => false
    }
    fold.foldObjectPred false pr
  g.battlefieldAndEmblems.foldl (fun acc bObj =>
    let bCtrl := (g.controllerOf bObj).getD bObj.owner
    if !g.stillInGame bCtrl then acc
    else
      let bEnv : EvalEnv := { controller := bCtrl, sourceId := some bObj.id }
      (g.staticAbilities bObj).foldl (fun acc sab =>
        match sab with
        | .costModifier cond? (.spells casterFilter spellPred nth? notFrom? activeZones fromZone? duringYourTurnOnly _ secondFromZone? exceptCtrlTurn) (.increaseGeneric amt) =>
          let fromZOk :=
            match fromZone?, secondFromZone? with
            | none, none => true
            | some z1, none => origZone == z1
            | none, some z2 => origZone == z2
            | some z1, some z2 => origZone == z1 || origZone == z2
          if mentionsTargets spellPred &&
              activeZones.contains bObj.zone.kind &&
              EvalExpr.matchesPlayerFilter g bEnv casterFilter p &&
              (!duringYourTurnOnly || g.isOnActiveTeam bCtrl) &&
              (!exceptCtrlTurn || !g.isOnActiveTeam p) &&
              notFrom?.all (fun zk => origZone != zk) &&
              fromZOk &&
              nth?.all (fun n => g.countMatchingSpellsCastThisTurn p bEnv spellPred + 1 == n) &&
              cond?.all (EvalExpr.evalCondition g bEnv) &&
              evalHypotheticalSpellTargetPred g bEnv spellObj tgt spellPred then
            acc + (EvalExpr.evalValue g bEnv amt).toNat
          else acc
        | _ => acc) acc) 0

/-- Candidate locked-in mana costs for casting `card` as `face` by `p`, accounting
for target-based generic cost increases (CR 601.2f) across legal targets. -/
def spellCandidateManaCosts (g : Game) (p : PlayerId) (card : GameObject) (face : CardDef)
    (origPerm : Option PlayPermission := none) (useImplicitPermissions : Bool := true)
    (flashback : Option Bool := none) (explicitAltCost : Bool := false) :
    Array ManaCost :=
  let casterCard := { card with controller := some p }
  let spellForCaster := { casterCard with printed := face }
  let baseCost :=
    g.playManaCost casterCard face
      (origPerm := origPerm) (flashback := flashback)
      (explicitAltCost := explicitAltCost)
      (useImplicitPermissions := useImplicitPermissions)
  if !g.hasAnySpellTargetCostIncrease then #[baseCost]
  else
    let modes : Array Effect :=
      match face.modalSpec? with
      | some m =>
        if m.chooseAtResolution then #[]
        else m.modes.filter (g.modeIsChoosable p · (some card.id))
      | none =>
        match face.spellEffect with
        | some e => #[e]
        | none => #[]
    let anyModeAllowsZero : Bool :=
      modes.isEmpty || modes.any (fun m => m.targetSpec.isEmpty || m.targetSpec.allowsZero || m.allowsZeroTargets)
    if anyModeAllowsZero then #[baseCost]
    else
      let legalTgts := modes.foldl (fun acc m => acc ++ g.legalTargets p m (some card.id)) #[]
      if legalTgts.isEmpty then #[baseCost]
      else
        legalTgts.foldl (fun acc tgt =>
          let inc := g.spellTargetGenericIncreaseFor p spellForCaster card.zone.kind tgt
          let mc :=
            if inc == 0 then baseCost
            else
              g.playManaCost casterCard face
                (increase := ManaCost.ofGeneric inc)
                (origPerm := origPerm) (useImplicitPermissions := useImplicitPermissions)
          if acc.contains mc then acc else acc.push mc) #[]

/-- Whether a player with priority has a legal action that affects the game
other than passing or conceding (CR 117). Mana abilities count even when their
mana would not currently be useful, since tapping their source changes the game. -/
def hasGameStatePriorityAction (g : Game) (p : PlayerId) : Bool :=
  if !g.hasPriority p then false
  else
    let pl? := g.findPlayer? p
    let gyObjs : Array GameObject :=
      ((pl?.map (·.graveyard)).getD #[]).filterMap g.findObject?
    let allGyObjs : Array GameObject := g.zoneObjects .graveyard
    let gyPlayable : Array GameObject :=
      allGyObjs.filter (g.mayPlayFromGraveyard p)
    let libTopPlayable : Array GameObject :=
      match (pl?.bind (·.library.back?)).bind g.findObject? with
      | some o => if g.mayPlayFromLibraryTop p o then #[o] else #[]
      | none => #[]
    let handObjs := ((pl?.map (·.hand)).getD #[]).filterMap g.findObject?
    let otherHandPlayable : Array GameObject :=
      g.players.foldl (fun acc pl =>
        if pl.id == p || !g.stillInGame pl.id then acc
        else acc ++ (pl.hand.filterMap g.findObject?).filter (g.mayPlayFromOtherHand p)) #[]
    let cmdPlayable : Array GameObject :=
      g.objects.filter (g.mayPlayFromCommand p)
    let playable := handObjs ++ otherHandPlayable ++ g.exiledPlayable p ++ gyPlayable ++ libTopPlayable ++ cmdPlayable
    let canPlayLand :=
      g.canPlayLand p &&
        (playable.any (fun o => g.mayPlayLand p o || g.canPlayBackFaceLand p o) ||
          allGyObjs.any (g.canPlayBackFaceLand p) ||
          ((pl?.bind (·.library.back?)).bind g.findObject?).any (g.canPlayBackFaceLand p))
    if canPlayLand || !(g.manaSources p).isEmpty || g.hasUsableNonPlainManaAbility p ||
        g.hasUsableZeroOutputTapManaAbility p ||
        (g.playerCanPayLifeForColorlessAsManaAbility p && g.canPayLife p 1) then
      true
    else
      let perms := g.permanentsOf p
      let unblockedAttackers : Array GameObject :=
        if g.canCastForSneak p then
          perms.filter fun att =>
            g.isCreature att && att.status.attacking && !att.status.blocked
        else #[]
      let beamCreatures : Array GameObject :=
        (g.creaturesControlledBy p).filter (fun c => !g.cantBeBeamedUp c)
      let canPayManaOrPhyrexian (g0 : Game) (spellObj : GameObject) (face : CardDef) (cost : ManaCost)
          (fromHand : Bool) (castFromZone : Option ZoneKind)
          (excludeIds : Array ObjectId := #[]) : Bool :=
        if !g0.costHasLifePayableSymbol p cost then
          g0.canPaySpellCostWithConvokeImprovise p spellObj face cost
            (fromHand := fromHand) (excludeIds := excludeIds) (castFromZone := castFromZone)
        else
          let maxLife :=
            if !g0.canPayLife p 1 then 0
            else (((g0.findPlayer? p).map Player.life).getD 0).toNat
          (g0.manaCostLifeVariants p cost maxLife).any fun (lifePaid, mc) =>
            (lifePaid == 0 || g0.canPayLife p lifePaid) &&
              g0.canPaySpellCostWithConvokeImprovise p spellObj face mc
                (fromHand := fromHand) (excludeIds := excludeIds) (castFromZone := castFromZone)
      let canPayHarmonizeCost (g0 : Game) (spellObj : GameObject) (hFace : CardDef) (hCost : ManaCost)
          (targetRed : Nat) (castFromZone : Option ZoneKind) : Bool :=
        canPayManaOrPhyrexian g0 spellObj hFace (hCost.reduceGeneric targetRed) false castFromZone ||
          (perms.filter fun c => g0.isCreature c && !c.status.tapped).any fun c =>
            let pw := (g0.power c).toNat
            pw > 0 &&
              canPayManaOrPhyrexian g0 spellObj hFace (hCost.reduceGeneric (targetRed + pw))
                false castFromZone (excludeIds := #[c.id])
      let canPayAdd (g0 : Game) (spellObj : GameObject) (face : CardDef) (targetRed : Nat)
          (origPerm : Option PlayPermission := none)
          (explicitAltCost : Bool := false) (flashback : Option Bool := none)
          (fromHand : Bool := spellObj.zone == .hand p)
          (castFromZone : Option ZoneKind := none)
          (faceOverride? : Option CardDef := none) : Bool :=
        g0.canPayAnnouncedAdditionalWith p spellObj
          (fun payObj _ cost =>
            canPayManaOrPhyrexian g0 payObj face (cost.reduceGeneric targetRed)
              fromHand castFromZone)
          (origPerm := origPerm) (explicitAltCost := explicitAltCost)
          (flashback := flashback) (useImplicitPermissions := false)
          (faceOverride? := faceOverride?)
      let canCast := playable.any (fun o =>
        let evalO := unmaskExiledForPlay o
        let rawFace := g.playBaseCard o
        let grantedKws := g.staticSpellKeywordGrants p evalO ++ g.matchingNextSpellKeywords p evalO
        let kwFace := { rawFace with keywords := KeywordAbility.merge (g.currentKeywords evalO) grantedKws }
        let casterObj := { evalO with controller := some p }
        let frontOk :=
          g.canCastFrontFace p o &&
            (let targetRed := g.maxSpellTargetGenericReduction p evalO rawFace
             let payOk (cost : ManaCost) (perm? : Option PlayPermission := none)
                 (fb? : Option Bool := none) : Bool :=
               canPayManaOrPhyrexian g evalO rawFace (cost.reduceGeneric targetRed)
                 (o.zone == .hand p) (some o.zone.kind) &&
                 canPayAdd g evalO rawFace targetRed (origPerm := perm?)
                   (flashback := fb?)
                   (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind)
             if o.zone == .exile then
               let perms := (g.playPermissionsFor p o).filter fun pm =>
                 !pm.asAdventureOnly && g.playPermMatchesFace o pm (some rawFace)
               let nullPerm : Option PlayPermission :=
                 g.exiledBySourcePlayPermission? p o
               perms.any (fun pm =>
                 ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) || g.timingAllowsCast p rawFace (card? := some o)) &&
                   (!pm.payLifeEqualManaValue || g.canPayLife p (g.faceManaValue o (some rawFace))) &&
                   pm.extraCost?.all (fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
                   payOk (g.playManaCost casterObj rawFace (origPerm := some pm)
                     (useImplicitPermissions := false)) (some pm)) ||
                 (((g.playPermissionsFor p o).isEmpty || g.mayCastExiledBySource p o ||
                     g.hasSelfStaticPlayFromZone p o rawFace .exile) &&
                   g.timingAllowsCast p rawFace (card? := some o) &&
                   (nullPerm.bind (·.extraCost?)).all (fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
                   payOk (g.playManaCost casterObj rawFace (origPerm := nullPerm)
                     (useImplicitPermissions := false)) nullPerm)
             else if o.zone == .library p && !(g.libraryTopPlayPermissionsFor p o).isEmpty then
               let libPerms := g.libraryTopPlayPermissionsFor p o
               libPerms.any (fun pm =>
                 ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) || g.timingAllowsCast p rawFace (card? := some o)) &&
                   (!pm.payLifeEqualManaValue || g.canPayLife p (g.objectManaValue o)) &&
                   payOk (g.playManaCost casterObj rawFace (origPerm := some pm)
                     (useImplicitPermissions := false)) (some pm)) ||
                 (((g.isCreature o && g.controlsCastCreaturesFromTop p) ||
                     g.controlsStaticPlayFromZone p o .library) &&
                   payOk (g.playManaCost casterObj rawFace
                     (flashback := some false) (useImplicitPermissions := false))
                     (fb? := some false))
             else
               let fromGy := o.zone == .graveyard o.owner
               if fromGy then
                 (g.legalGraveyardCastOptions p o rawFace).any fun
                   | .normalStatic | .oneShotStatic .. =>
                     payOk (g.playManaCost casterObj rawFace
                       (flashback := some false) (useImplicitPermissions := false))
                       (fb? := some false)
                   | .flashback cs =>
                     let fbFace := { rawFace with manaCost := cs.mana }
                     let fbCost := g.playManaCost casterObj fbFace
                       (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                     canPayManaOrPhyrexian g o fbFace (fbCost.reduceGeneric targetRed)
                       false (some o.zone.kind) &&
                       canPayAdd g o fbFace targetRed (explicitAltCost := true) (flashback := some false)
                         (fromHand := false) (castFromZone := some o.zone.kind)
                         (faceOverride? := some fbFace)
                   | .harmonize cs =>
                     let hFace := { rawFace with manaCost := cs.mana }
                     let hCost := g.playManaCost casterObj hFace
                       (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                     canPayHarmonizeCost g o hFace hCost targetRed (some o.zone.kind) &&
                       canPayAdd g o hFace targetRed (explicitAltCost := true) (flashback := some false)
                         (fromHand := false) (castFromZone := some o.zone.kind)
                         (faceOverride? := some hFace)
                   | .escape cs | .mayhem cs | .selfGraveyardAlt cs =>
                     let escFace := { rawFace with manaCost := cs.mana }
                     let escCost := g.playManaCost casterObj escFace
                       (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                     canPayManaOrPhyrexian g o escFace (escCost.reduceGeneric targetRed)
                       false (some o.zone.kind) &&
                       canPayAdd g o escFace targetRed (explicitAltCost := true) (flashback := some false)
                         (fromHand := false) (castFromZone := some o.zone.kind)
                         (faceOverride? := some escFace)
                   | .warp cs | .blitz cs =>
                     g.canPayStaticAltCostNonMana p o.id cs &&
                       let warpFace := { rawFace with manaCost := cs.mana }
                       let warpCost := g.playManaCost casterObj warpFace
                         (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                       canPayManaOrPhyrexian g o warpFace (warpCost.reduceGeneric targetRed)
                         false (some o.zone.kind) &&
                         canPayAdd g o warpFace targetRed (explicitAltCost := true) (flashback := some false)
                           (fromHand := false) (castFromZone := some o.zone.kind)
                           (faceOverride? := some warpFace)
                   | .bestow cs =>
                     let bestowObj := { casterObj with status := { casterObj.status with bestowed := true } }
                     !(g.legalAuraTargetsOf p bestowObj).isEmpty &&
                       g.canPayStaticAltCostNonMana p o.id cs (exileGySource := true) &&
                       let bestowFace := { rawFace with manaCost := cs.mana }
                       let bestowCost := g.playManaCost bestowObj bestowFace
                         (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                       canPayManaOrPhyrexian g bestowObj bestowFace (bestowCost.reduceGeneric targetRed)
                         false (some o.zone.kind) &&
                         canPayAdd g o bestowFace targetRed (explicitAltCost := true) (flashback := some false)
                           (fromHand := false) (castFromZone := some o.zone.kind)
                           (faceOverride? := some bestowFace)
                   | .selfGraveyardExtra _ | .jumpStart =>
                     payOk (g.playManaCost casterObj rawFace
                       (flashback := some false) (useImplicitPermissions := false))
                       (fb? := some false)
                   | .disturb cs =>
                     match g.transformedBackFaceCardDef? o with
                     | none => false
                     | some backFace =>
                       let dFace := { backFace with manaCost := cs.mana }
                       let dObj := { o with printed := backFace }
                       let dCost := g.playManaCost casterObj dFace
                         (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                       canPayManaOrPhyrexian g dObj dFace (dCost.reduceGeneric targetRed)
                         false (some o.zone.kind) &&
                         canPayAdd g dObj dFace targetRed (explicitAltCost := true) (flashback := some false)
                           (fromHand := false) (castFromZone := some o.zone.kind)
                           (faceOverride? := some dFace)
               else
                 payOk (g.playManaCost casterObj rawFace
                   (flashback := some false) (useImplicitPermissions := false))
                   (fb? := some false))
        let sneakOk :=
          if unblockedAttackers.isEmpty || g.splitSecondOnStack || g.combatLocksNonManaAbilities ||
              g.opponentsCantCastOnActiveTurn p || g.cantCastSpellsThisTurn p ||
              g.cantCastCardFromZone p o then
            false
          else
            let sneakCosts := g.effectiveSneakCosts p o kwFace
            if sneakCosts.isEmpty then false
            else
              let fromGy := o.zone == .graveyard o.owner
              if (fromGy && !(g.controlsStaticPlayFromZone p o .graveyard ||
                    g.hasSelfStaticPlayFromZone p o rawFace .graveyard ||
                    g.controlsStaticPlayFromZoneAsSneak p o .graveyard ||
                    g.canCastWithJumpStart p o rawFace)) ||
                  !g.mayPlay p o || !g.graveyardCastThresholdMet p o.id rawFace then false
              else
                let sneakPerms : Array (Option PlayPermission) :=
                  if o.zone == .exile then
                    let clean := (g.playPermissionsFor p o).filter fun pm =>
                      pm.isCleanAlt &&
                        pm.prepareSource.all fun src =>
                          (g.findObject? src).any fun perm =>
                            perm.isOnBattlefield && perm.status.prepared && g.controlledBy perm p
                    let base := clean.map some
                    if g.mayCastExiledBySource p o then
                      base.push (some { player := p, anyMana := true })
                    else if base.isEmpty && (g.playPermissionsFor p o).isEmpty then #[none]
                    else base
                  else #[none]
                sneakCosts.any fun sc =>
                  let sneakFace := { rawFace with manaCost := sc }
                  unblockedAttackers.any fun att =>
                    sneakPerms.any fun perm? =>
                      (g.validateFrontFaceCast p o rawFace
                        (sneakCost := some sc) (sneakAttacker := some att.id)
                        (origPermOverride := perm?)).isOk &&
                        let gSneak := g.probeAfterSneakReturn p o.id att.id
                        let targetRed := gSneak.maxSpellTargetGenericReduction p o sneakFace
                        let cost :=
                          (gSneak.playManaCost casterObj sneakFace (origPerm := perm?)
                            (flashback := some false) (explicitAltCost := true)
                            (useImplicitPermissions := false)).reduceGeneric targetRed
                        gSneak.canPaySpellCostWithConvokeImprovise p o sneakFace cost
                          (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind) &&
                          canPayAdd gSneak o sneakFace targetRed
                            (origPerm := perm?) (explicitAltCost := true) (flashback := some false)
                            (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind)
                            (faceOverride? := some sneakFace)
        let beamMeUpOk :=
          if o.zone != .graveyard p || beamCreatures.isEmpty ||
              !(rawFace.types.contains .instant || rawFace.types.contains .sorcery) ||
              g.splitSecondOnStack || g.combatLocksNonManaAbilities ||
              g.opponentsCantCastOnActiveTurn p || g.cantCastSpellsThisTurn p ||
              g.cantCastCardFromZone p o ||
              !g.mayPlay p o || !g.graveyardCastThresholdMet p o.id rawFace then
            false
          else
            beamCreatures.any fun crea =>
              match g.effectiveBeamMeUpCostFor? p o (some crea.id) with
              | none => false
              | some bmuSpec =>
                let bmuFace := { rawFace with manaCost := bmuSpec.mana }
                (g.validateFrontFaceCast p o rawFace (sneakAttacker := some crea.id)).isOk &&
                  let gBmu := g.probeAfterSneakReturn p o.id crea.id
                  let targetRed := gBmu.maxSpellTargetGenericReduction p o bmuFace
                  let cost :=
                    (gBmu.playManaCost casterObj bmuFace
                      (flashback := some false) (explicitAltCost := true)
                      (useImplicitPermissions := false)).reduceGeneric targetRed
                  gBmu.canPaySpellCostWithConvokeImprovise p o bmuFace cost
                    (fromHand := false) (castFromZone := some o.zone.kind) &&
                    canPayAdd gBmu o bmuFace targetRed
                      (explicitAltCost := true) (flashback := some false)
                      (fromHand := false) (castFromZone := some o.zone.kind)
                      (faceOverride? := some bmuFace)
        let morphOk :=
          g.canCastMorphFaceDownWith p o fun morphObj perm? =>
            let targetRed := g.maxSpellTargetGenericReduction p morphObj morphSpellFace
            let cost :=
              (g.playManaCost morphObj morphSpellFace
                (origPerm := perm?) (flashback := some false)
                (explicitAltCost := true) (useImplicitPermissions := false)).reduceGeneric targetRed
            g.canPaySpellCostWithConvokeImprovise p morphObj morphSpellFace cost
              (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind)
        let mtmteOk :=
          g.canCastMoreThanMeetsTheEyeWith p o fun backObj altFace cs perm? =>
            let targetRed := g.maxSpellTargetGenericReduction p backObj altFace
            let cost :=
              (g.playManaCost backObj altFace
                (origPerm := perm?) (flashback := some false)
                (explicitAltCost := true) (useImplicitPermissions := false)).reduceGeneric targetRed
            let extraLife := (perm?.bind (·.extraCost?) |>.map (·.payLife)).getD 0
            g.canPayLife p (cs.payLife + extraLife) &&
              g.canPaySpellCostWithConvokeImprovise p backObj altFace cost
                (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind)
        let impendingOk :=
          g.canCastImpendingWith p o fun casterObj impFace perm? =>
            let targetRed := g.maxSpellTargetGenericReduction p o impFace
            let cost :=
              (g.playManaCost casterObj impFace
                (origPerm := perm?) (flashback := some false)
                (explicitAltCost := true) (useImplicitPermissions := false)).reduceGeneric targetRed
            g.canPaySpellCostWithConvokeImprovise p o impFace cost
              (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind) &&
              canPayAdd g o impFace targetRed
                (origPerm := perm?) (explicitAltCost := true) (flashback := some false)
                (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind)
                (faceOverride? := some impFace)
        let gyAllowsSecondAlt :=
          o.zone != .graveyard o.owner || g.controlsStaticPlayFromZone p o .graveyard
        let exileCleanAlt :=
          o.zone != .exile ||
            let perms := g.playPermissionsFor p o
            perms.any (·.isCleanAlt) ||
              (perms.isEmpty && g.mayCastExiledBySource p o &&
                (g.exiledBySourcePlayPermission? p o).all (·.isCleanAlt))
        let altCostSpecOk :=
          gyAllowsSecondAlt && exileCleanAlt && g.canCastFrontFace p o &&
            (g.spellStaticAltCostOptions p evalO rawFace (origZoneKind := o.zone.kind)).any fun opt =>
              g.canPayStaticAltCostNonMana p evalO.id opt.cost &&
                let altFace := { rawFace with manaCost := opt.cost.mana }
                let targetRed := g.maxSpellTargetGenericReduction p evalO altFace
                let cost :=
                  (g.playManaCost casterObj altFace
                    (flashback := some false) (explicitAltCost := true)
                    (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g evalO altFace cost
                  (o.zone == .hand p) (some o.zone.kind) &&
                  canPayAdd g evalO altFace targetRed (explicitAltCost := true) (flashback := some false)
                    (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind)
                    (faceOverride? := some altFace)
        let evokeOk :=
          gyAllowsSecondAlt && g.canCastFrontFace p o &&
            match spellEvokeCost? kwFace with
            | none => false
            | some cs =>
              g.canPayStaticAltCostNonMana p o.id cs &&
                let altFace := { rawFace with manaCost := cs.mana }
                let targetRed := g.maxSpellTargetGenericReduction p o altFace
                let cost :=
                  (g.playManaCost casterObj altFace
                    (flashback := some false) (explicitAltCost := true)
                    (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g o altFace cost
                  (o.zone == .hand p) (some o.zone.kind)
        let warpOk :=
          gyAllowsSecondAlt && o.zone == .hand p && g.canCastFrontFace p o &&
            (g.effectiveWarpCosts p o kwFace).any fun cs =>
              g.canPayStaticAltCostNonMana p o.id cs &&
                let altFace := { rawFace with manaCost := cs.mana }
                let targetRed := g.maxSpellTargetGenericReduction p o altFace
                let cost :=
                  (g.playManaCost casterObj altFace
                    (flashback := some false) (explicitAltCost := true)
                    (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g o altFace cost
                  true (some .hand)
        let blitzOk :=
          gyAllowsSecondAlt && o.zone == .hand p && g.canCastFrontFace p o &&
            (g.effectiveBlitzCosts p o kwFace).any fun cs =>
              g.canPayStaticAltCostNonMana p o.id cs &&
                let altFace := { rawFace with manaCost := cs.mana }
                let targetRed := g.maxSpellTargetGenericReduction p o altFace
                let cost :=
                  (g.playManaCost casterObj altFace
                    (flashback := some false) (explicitAltCost := true)
                    (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g o altFace cost
                  true (some .hand)
        let cleanAltZoneOk : Bool :=
          if o.zone == .hand p || o.zone == .command then true
          else if o.zone == .graveyard o.owner then
            g.controlsStaticPlayFromZone p o .graveyard
          else if o.zone == .exile then
            let perms := g.playPermissionsFor p o
            perms.any (·.isCleanAlt) ||
              (perms.isEmpty && g.mayCastExiledBySource p o &&
                (g.exiledBySourcePlayPermission? p o).all (·.isCleanAlt))
          else if o.zone == .library p then
            (g.libraryTopPlayPermissionsFor p o).any (·.isCleanAlt) ||
              (g.isCreature o && g.controlsCastCreaturesFromTop p) ||
              g.controlsStaticPlayFromZone p o .library
          else true
        let dashOk :=
          cleanAltZoneOk && g.canCastFrontFace p o &&
            (spellDashCosts kwFace).any fun cs =>
              g.canPayStaticAltCostNonMana p o.id cs &&
                let altFace := { rawFace with manaCost := cs.mana }
                let targetRed := g.maxSpellTargetGenericReduction p o altFace
                let cost :=
                  (g.playManaCost casterObj altFace
                    (flashback := some false) (explicitAltCost := true)
                    (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g o altFace cost
                  (o.zone == .hand p) (some o.zone.kind)
        let spectacleOk :=
          cleanAltZoneOk && g.spectacleConditionMet p && g.canCastFrontFace p o &&
            (spellSpectacleCosts kwFace).any fun cs =>
              g.canPayStaticAltCostNonMana p o.id cs &&
                let altFace := { rawFace with manaCost := cs.mana }
                let targetRed := g.maxSpellTargetGenericReduction p o altFace
                let cost :=
                  (g.playManaCost casterObj altFace
                    (flashback := some false) (explicitAltCost := true)
                    (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g o altFace cost
                  (o.zone == .hand p) (some o.zone.kind)
        let freerunningOk :=
          cleanAltZoneOk && g.freerunningConditionMet p && g.canCastFrontFace p o &&
            (spellFreerunningCosts kwFace).any fun cs =>
              g.canPayStaticAltCostNonMana p o.id cs &&
                let altFace := { rawFace with manaCost := cs.mana }
                let targetRed := g.maxSpellTargetGenericReduction p o altFace
                let cost :=
                  (g.playManaCost casterObj altFace
                    (flashback := some false) (explicitAltCost := true)
                    (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g o altFace cost
                  (o.zone == .hand p) (some o.zone.kind)
        let surgeOk :=
          cleanAltZoneOk && g.surgeConditionMet p (some o.id) && g.canCastFrontFace p o &&
            (spellSurgeCosts kwFace).any fun cs =>
              g.canPayStaticAltCostNonMana p o.id cs &&
                let altFace := { rawFace with manaCost := cs.mana }
                let targetRed := g.maxSpellTargetGenericReduction p o altFace
                let cost :=
                  (g.playManaCost casterObj altFace
                    (flashback := some false) (explicitAltCost := true)
                    (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g o altFace cost
                  (o.zone == .hand p) (some o.zone.kind)
        let prowlOk :=
          cleanAltZoneOk && g.canCastFrontFace p o &&
            let prowlSpellObj : GameObject :=
              { casterObj with
                zone := .stack
                controller := some p
                printed := rawFace
                status := { casterObj.status with faceDown := (rawFace.name == "") } }
            let stackGranted :=
              g.staticSpellKeywordGrants p prowlSpellObj ++ g.matchingNextSpellKeywords p prowlSpellObj
            let prCosts :=
              spellProwlCosts { rawFace with keywords := KeywordAbility.merge kwFace.keywords stackGranted }
            !prCosts.isEmpty &&
              g.prowlConditionMet p prowlSpellObj &&
                prCosts.any fun cs =>
                  g.canPayStaticAltCostNonMana p o.id cs &&
                    let altFace := { rawFace with manaCost := cs.mana }
                    let targetRed := g.maxSpellTargetGenericReduction p o altFace
                    let cost :=
                      (g.playManaCost casterObj altFace
                        (flashback := some false) (explicitAltCost := true)
                        (useImplicitPermissions := false)).reduceGeneric targetRed
                    canPayManaOrPhyrexian g o altFace cost
                      (o.zone == .hand p) (some o.zone.kind)
        let overloadOk :=
          gyAllowsSecondAlt && g.canCastFrontFace p o &&
            match spellOverloadCost? kwFace with
            | none => false
            | some cs =>
              let altFace := { rawFace with manaCost := cs.mana }
              let cost :=
                g.playManaCost casterObj altFace
                  (flashback := some false) (explicitAltCost := true)
                  (useImplicitPermissions := false)
              canPayManaOrPhyrexian g o altFace cost
                (o.zone == .hand p) (some o.zone.kind)
        let cleaveOk :=
          cleanAltZoneOk && g.canCastFrontFace p o &&
            match spellCleaveCost? kwFace with
            | none => false
            | some cs =>
              let altFace := { rawFace with manaCost := cs.mana }
              let cost :=
                g.playManaCost casterObj altFace
                  (flashback := some false) (explicitAltCost := true)
                  (useImplicitPermissions := false)
              canPayManaOrPhyrexian g o altFace cost
                (o.zone == .hand p) (some o.zone.kind)
        let webSlingingOk :=
          gyAllowsSecondAlt && g.canCastFrontFace p o &&
            !(g.creaturesControlledBy p).isEmpty &&
            match spellWebSlingingCost? kwFace with
            | none => false
            | some cs =>
              let altFace := { rawFace with manaCost := cs.mana }
              let targetRed := g.maxSpellTargetGenericReduction p o altFace
              let cost :=
                (g.playManaCost casterObj altFace
                  (flashback := some false) (explicitAltCost := true)
                  (useImplicitPermissions := false)).reduceGeneric targetRed
              canPayManaOrPhyrexian g o altFace cost
                (o.zone == .hand p) (some o.zone.kind)
        let bestowOk :=
          gyAllowsSecondAlt && g.canCastFrontFace p o &&
            match spellBestowCost? kwFace with
            | none => false
            | some cs =>
              let bestowObj := { casterObj with status := { casterObj.status with bestowed := true } }
              !(g.legalAuraTargetsOf p bestowObj).isEmpty &&
                g.canPayStaticAltCostNonMana p o.id cs &&
                let altFace := { rawFace with manaCost := cs.mana }
                let targetRed := g.maxSpellTargetGenericReduction p bestowObj altFace
                let cost :=
                  (g.playManaCost bestowObj altFace
                    (flashback := some false) (explicitAltCost := true)
                    (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g bestowObj altFace cost
                  (o.zone == .hand p) (some o.zone.kind)
        let mutateOk :=
          gyAllowsSecondAlt && g.canCastFrontFace p o &&
            !(g.legalMutateTargetsOf p casterObj).isEmpty &&
            (spellMutateCosts kwFace).any fun cs =>
              g.canPayStaticAltCostNonMana p o.id cs &&
                let altFace := { rawFace with manaCost := cs.mana }
                let targetRed := g.maxSpellTargetGenericReduction p casterObj altFace
                let cost :=
                  (g.playManaCost casterObj altFace
                    (flashback := some false) (explicitAltCost := true)
                    (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g casterObj altFace cost
                  (o.zone == .hand p) (some o.zone.kind)
        let optSacOk :=
          g.canCastFrontFace p o &&
            match optionalSacrificeAnyPred? rawFace with
            | none => false
            | some pred =>
              let env : EvalEnv := { controller := p, sourceId := some o.id }
              let sacCnt :=
                ((g.permanentsOf p).filter fun perm =>
                  perm.id != o.id && !g.cantSacrificeObject p perm &&
                    EvalExpr.evalObjectPred g env (.live perm) pred).size
              sacCnt > 0 &&
                let targetRed := g.maxSpellTargetGenericReduction p o rawFace + sacCnt * 2
                let cost := (g.playManaCost casterObj rawFace).reduceGeneric targetRed
                canPayManaOrPhyrexian g o rawFace cost
                  (o.zone == .hand p) (some o.zone.kind)
        let emergeOk :=
          cleanAltZoneOk && g.canCastFrontFace p o &&
            let emergeSpellObj : GameObject :=
              { casterObj with
                zone := .stack
                controller := some p
                printed := rawFace
                status := { casterObj.status with faceDown := (rawFace.name == "") } }
            let stackGranted :=
              g.staticSpellKeywordGrants p emergeSpellObj ++ g.matchingNextSpellKeywords p emergeSpellObj
            let emOpts :=
              spellEmergeOptions { rawFace with keywords := KeywordAbility.merge kwFace.keywords stackGranted }
            emOpts.any fun opt =>
              let sacCands := g.eligibleEmergeSacrifices p o.id opt.fromQuality?
              !sacCands.isEmpty &&
                g.canPayStaticAltCostNonMana p o.id opt.cost &&
                  let altFace := { rawFace with manaCost := opt.cost.mana }
                  let targetRed := g.maxSpellTargetGenericReduction p o altFace
                  sacCands.any fun sac =>
                    let cost :=
                      (g.playManaCost casterObj altFace
                        (flashback := some false) (explicitAltCost := true)
                        (useImplicitPermissions := false)
                        (extraGenericReduction := g.objectManaValue sac)).reduceGeneric targetRed
                    canPayManaOrPhyrexian g o altFace cost
                      (o.zone == .hand p) (some o.zone.kind)
        let offeringOk :=
          g.canCastFrontFace p o &&
            let offSpellObj : GameObject :=
              { casterObj with
                zone := .stack
                controller := some p
                printed := rawFace
                status := { casterObj.status with faceDown := (rawFace.name == "") } }
            let stackGranted :=
              g.staticSpellKeywordGrants p offSpellObj ++ g.matchingNextSpellKeywords p offSpellObj
            let quals :=
              KeywordAbility.offeringQualities (KeywordAbility.merge kwFace.keywords stackGranted)
            quals.any fun qual =>
              let sacCands := g.eligibleOfferingSacrifices p o.id qual
              let targetRed := g.maxSpellTargetGenericReduction p o rawFace
              sacCands.any fun sac =>
                let sacMc := (g.copiableValues sac).manaCost
                let cost :=
                  (g.playManaCost casterObj rawFace
                    (offeringReduction? := some sacMc)).reduceGeneric targetRed
                canPayManaOrPhyrexian g o rawFace cost
                  (o.zone == .hand p) (some o.zone.kind)
        frontOk || sneakOk || beamMeUpOk || morphOk || mtmteOk || impendingOk || altCostSpecOk || evokeOk || warpOk || blitzOk || dashOk || spectacleOk || freerunningOk || surgeOk || prowlOk || emergeOk || offeringOk || overloadOk || cleaveOk || webSlingingOk || bestowOk || mutateOk || optSacOk)
      if canCast then true
      else
        let subfaceFreerunningOk (o faceObj : GameObject) (face : CardDef)
            (isAdv : Bool := false) (isOmen : Bool := false) : Bool :=
          let cleanOk : Bool :=
            if o.zone == .hand p || o.zone == .command then true
            else if o.zone == .graveyard o.owner then
              g.controlsStaticPlayFromZone p faceObj .graveyard
            else if o.zone == .exile then
              let perms0 := g.playPermissionsFor p o
              let perms :=
                if isAdv then perms0.filter (!·.fromAdventure)
                else if isOmen then perms0.filter (!·.asAdventureOnly)
                else perms0
              perms.any (·.isCleanAlt) ||
                (perms.isEmpty && g.mayCastExiledBySource p o &&
                  (g.exiledBySourcePlayPermission? p o).all (·.isCleanAlt))
            else if o.zone == .library p then
              (g.libraryTopPlayPermissionsFor p o).any (·.isCleanAlt) ||
                (g.isCreature faceObj && g.controlsCastCreaturesFromTop p) ||
                g.controlsStaticPlayFromZone p faceObj .library
            else true
          cleanOk &&
            let frMet := g.freerunningConditionMet p
            let sgMet := g.surgeConditionMet p (some o.id)
            let grantedKws := g.staticSpellKeywordGrants p faceObj ++ g.matchingNextSpellKeywords p faceObj
            let kwFace := { face with keywords := KeywordAbility.merge face.keywords grantedKws }
            let prSpellObj : GameObject :=
              { faceObj with
                zone := .stack
                controller := some p
                printed := face
                status := { faceObj.status with faceDown := (face.name == "") } }
            let prStackGranted :=
              g.staticSpellKeywordGrants p prSpellObj ++ g.matchingNextSpellKeywords p prSpellObj
            let prCosts :=
              spellProwlCosts { face with keywords := KeywordAbility.merge kwFace.keywords prStackGranted }
            let prMet := !prCosts.isEmpty && g.prowlConditionMet p prSpellObj
            let altCosts :=
              (if frMet then spellFreerunningCosts kwFace else #[]) ++
              (if sgMet then spellSurgeCosts kwFace else #[]) ++
              (if prMet then prCosts else #[])
            let emOpts :=
              spellEmergeOptions { face with keywords := KeywordAbility.merge kwFace.keywords prStackGranted }
            let subEmergeOk :=
              emOpts.any fun opt =>
                let sacCands := g.eligibleEmergeSacrifices p o.id opt.fromQuality?
                !sacCands.isEmpty &&
                  g.canPayStaticAltCostNonMana p o.id opt.cost &&
                    let altFace := { face with manaCost := opt.cost.mana }
                    let targetRed := g.maxSpellTargetGenericReduction p faceObj altFace
                    sacCands.any fun sac =>
                      let cost :=
                        (g.playManaCost faceObj altFace
                          (flashback := some false) (explicitAltCost := true)
                          (useImplicitPermissions := false)
                          (extraGenericReduction := g.objectManaValue sac)).reduceGeneric targetRed
                      canPayManaOrPhyrexian g faceObj altFace cost
                        (o.zone == .hand p) (some o.zone.kind)
            let staticAltCosts :=
              (g.spellStaticAltCostOptions p faceObj face (origZoneKind := o.zone.kind)).filterMap fun opt =>
                if (!isAdv && !isOmen) || !opt.isSelfAlt then some opt.cost else none
            let subStaticAltOk :=
              staticAltCosts.any fun cs =>
                g.canPayStaticAltCostNonMana p o.id cs &&
                  let altFace := { face with manaCost := cs.mana }
                  let targetRed := g.maxSpellTargetGenericReduction p faceObj altFace
                  let cost :=
                    (g.playManaCost faceObj altFace
                      (flashback := some false) (explicitAltCost := true)
                      (useImplicitPermissions := false)).reduceGeneric targetRed
                  canPayManaOrPhyrexian g faceObj altFace cost
                    (o.zone == .hand p) (some o.zone.kind) &&
                    canPayAdd g o altFace targetRed (explicitAltCost := true) (flashback := some false)
                      (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind)
                      (faceOverride? := some altFace)
            subEmergeOk || subStaticAltOk || altCosts.any fun cs =>
                g.canPayStaticAltCostNonMana p o.id cs &&
                  let altFace := { face with manaCost := cs.mana }
                  let targetRed := g.maxSpellTargetGenericReduction p faceObj altFace
                  let cost :=
                    (g.playManaCost faceObj altFace
                      (flashback := some false) (explicitAltCost := true)
                      (useImplicitPermissions := false)).reduceGeneric targetRed
                  canPayManaOrPhyrexian g faceObj altFace cost
                    (o.zone == .hand p) (some o.zone.kind)
        let canCastAdventure := playable.any (fun o =>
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
              if subfaceFreerunningOk o advObj face (isAdv := true) then true else
              let casterObj := { o with controller := some p }
              let targetRed := g.maxSpellTargetGenericReduction p casterObj face
              let payAdv (cost : ManaCost) (perm? : Option PlayPermission := none)
                  (fb? : Option Bool := none) : Bool :=
                g.canPaySpellCostWithConvokeImprovise p advObj face (cost.reduceGeneric targetRed)
                  (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind) &&
                  canPayAdd g o face targetRed (origPerm := perm?)
                    (flashback := fb?)
                    (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind)
                    (faceOverride? := some face)
              if o.zone == .exile then
                let advPerms := (g.playPermissionsFor p o).filter fun pm =>
                  !pm.fromAdventure && g.playPermMatchesFace o pm (some face)
                let nullPerm : Option PlayPermission :=
                  g.exiledBySourcePlayPermission? p o
                advPerms.any (fun pm =>
                  ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) || g.timingAllowsCast p face (card? := some o)) &&
                    (!pm.payLifeEqualManaValue || g.canPayLife p face.manaValue) &&
                    pm.extraCost?.all (fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
                    payAdv (g.playManaCost casterObj face (origPerm := some pm)
                      (useImplicitPermissions := false)) (some pm)) ||
                  (((g.playPermissionsFor p o).isEmpty || g.mayCastExiledBySource p o) &&
                    g.timingAllowsCast p face (card? := some o) &&
                    (nullPerm.bind (·.extraCost?)).all (fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
                    payAdv (g.playManaCost casterObj face (origPerm := nullPerm)
                      (useImplicitPermissions := false)) nullPerm)
              else if o.zone == .library p && !(g.libraryTopPlayPermissionsFor p o).isEmpty then
                let libPerms := g.libraryTopPlayPermissionsFor p o
                libPerms.any (fun pm =>
                  ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) || g.timingAllowsCast p face (card? := some o)) &&
                    (!pm.payLifeEqualManaValue || g.canPayLife p face.manaValue) &&
                    payAdv (g.playManaCost casterObj face (origPerm := some pm)
                      (useImplicitPermissions := false)) (some pm)) ||
                  (g.controlsStaticPlayFromZone p { o with printed := face } .library &&
                    payAdv (g.playManaCost casterObj face
                      (flashback := some false) (useImplicitPermissions := false))
                      (fb? := some false))
              else
                let fromGy := o.zone == .graveyard o.owner
                if fromGy then
                  (g.legalGraveyardCastOptions p o face).any fun
                    | .normalStatic | .oneShotStatic .. =>
                      payAdv (g.playManaCost casterObj face
                        (flashback := some false) (useImplicitPermissions := false))
                        (fb? := some false)
                    | .flashback cs =>
                      let fbFace := { face with manaCost := cs.mana }
                      let fbCost := g.playManaCost casterObj fbFace
                        (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                      g.canPaySpellCostWithConvokeImprovise p advObj fbFace (fbCost.reduceGeneric targetRed)
                        (fromHand := false) (castFromZone := some o.zone.kind) &&
                        canPayAdd g o fbFace targetRed (explicitAltCost := true) (flashback := some false)
                          (fromHand := false) (castFromZone := some o.zone.kind)
                          (faceOverride? := some fbFace)
                    | .harmonize cs =>
                      let hFace := { face with manaCost := cs.mana }
                      let hCost := g.playManaCost casterObj hFace
                        (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                      canPayHarmonizeCost g advObj hFace hCost targetRed (some o.zone.kind) &&
                        canPayAdd g o hFace targetRed (explicitAltCost := true) (flashback := some false)
                          (fromHand := false) (castFromZone := some o.zone.kind)
                          (faceOverride? := some hFace)
                    | .escape cs | .mayhem cs | .selfGraveyardAlt cs =>
                      let escFace := { face with manaCost := cs.mana }
                      let escCost := g.playManaCost casterObj escFace
                        (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                      g.canPaySpellCostWithConvokeImprovise p advObj escFace (escCost.reduceGeneric targetRed)
                        (fromHand := false) (castFromZone := some o.zone.kind) &&
                        canPayAdd g o escFace targetRed (explicitAltCost := true) (flashback := some false)
                          (fromHand := false) (castFromZone := some o.zone.kind)
                          (faceOverride? := some escFace)
                    | .disturb _ | .bestow _ => false
                    | .warp cs | .blitz cs =>
                      g.canPayStaticAltCostNonMana p o.id cs &&
                        let warpFace := { face with manaCost := cs.mana }
                        let warpCost := g.playManaCost casterObj warpFace
                          (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                        g.canPaySpellCostWithConvokeImprovise p advObj warpFace (warpCost.reduceGeneric targetRed)
                          (fromHand := false) (castFromZone := some o.zone.kind) &&
                          canPayAdd g o warpFace targetRed (explicitAltCost := true) (flashback := some false)
                            (fromHand := false) (castFromZone := some o.zone.kind)
                            (faceOverride? := some warpFace)
                    | .selfGraveyardExtra _ | .jumpStart =>
                      payAdv (g.playManaCost casterObj face
                        (flashback := some false) (useImplicitPermissions := false))
                        (fb? := some false)
                else
                  payAdv (g.playManaCost casterObj face
                    (flashback := some false) (useImplicitPermissions := false))
                    (fb? := some false)
            | none => false)
        let canCastOmen := playable.any (fun o =>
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
              if subfaceFreerunningOk o omenObj face (isOmen := true) then true else
              let casterObj := { o with controller := some p }
              let targetRed := g.maxSpellTargetGenericReduction p casterObj face
              let payOmen (cost : ManaCost) (perm? : Option PlayPermission := none)
                  (fb? : Option Bool := none) : Bool :=
                g.canPaySpellCostWithConvokeImprovise p omenObj face (cost.reduceGeneric targetRed)
                  (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind) &&
                  canPayAdd g o face targetRed (origPerm := perm?)
                    (flashback := fb?)
                    (fromHand := o.zone == .hand p) (castFromZone := some o.zone.kind)
                    (faceOverride? := some face)
              if o.zone == .exile then
                let omenPerms := (g.playPermissionsFor p o).filter fun pm =>
                  !pm.asAdventureOnly && g.playPermMatchesFace o pm (some face)
                let nullPerm : Option PlayPermission := g.exiledBySourcePlayPermission? p o
                omenPerms.any (fun pm =>
                  ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) || g.timingAllowsCast p face (card? := some o)) &&
                    (!pm.payLifeEqualManaValue || g.canPayLife p face.manaValue) &&
                    pm.extraCost?.all (fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
                    payOmen (g.playManaCost casterObj face (origPerm := some pm)
                      (useImplicitPermissions := false)) (some pm)) ||
                  (((g.playPermissionsFor p o).isEmpty || g.mayCastExiledBySource p o) &&
                    g.timingAllowsCast p face (card? := some o) &&
                    (nullPerm.bind (·.extraCost?)).all (fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
                    payOmen (g.playManaCost casterObj face (origPerm := nullPerm)
                      (useImplicitPermissions := false)) nullPerm)
              else if o.zone == .library p && !(g.libraryTopPlayPermissionsFor p o).isEmpty then
                let libPerms := g.libraryTopPlayPermissionsFor p o
                libPerms.any (fun pm =>
                  ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) || g.timingAllowsCast p face (card? := some o)) &&
                    (!pm.payLifeEqualManaValue || g.canPayLife p face.manaValue) &&
                    payOmen (g.playManaCost casterObj face (origPerm := some pm)
                      (useImplicitPermissions := false)) (some pm)) ||
                  (g.controlsStaticPlayFromZone p { o with printed := face } .library &&
                    payOmen (g.playManaCost casterObj face
                      (flashback := some false) (useImplicitPermissions := false))
                      (fb? := some false))
              else
                let fromGy := o.zone == .graveyard o.owner
                if fromGy then
                  (g.legalGraveyardCastOptions p o face).any fun
                    | .normalStatic | .oneShotStatic .. =>
                      payOmen (g.playManaCost casterObj face
                        (flashback := some false) (useImplicitPermissions := false))
                        (fb? := some false)
                    | .flashback cs =>
                      let fbFace := { face with manaCost := cs.mana }
                      let fbCost := g.playManaCost casterObj fbFace
                        (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                      g.canPaySpellCostWithConvokeImprovise p omenObj fbFace (fbCost.reduceGeneric targetRed)
                        (fromHand := false) (castFromZone := some o.zone.kind) &&
                        canPayAdd g o fbFace targetRed (explicitAltCost := true) (flashback := some false)
                          (fromHand := false) (castFromZone := some o.zone.kind)
                          (faceOverride? := some fbFace)
                    | .harmonize cs =>
                      let hFace := { face with manaCost := cs.mana }
                      let hCost := g.playManaCost casterObj hFace
                        (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                      canPayHarmonizeCost g omenObj hFace hCost targetRed (some o.zone.kind) &&
                        canPayAdd g o hFace targetRed (explicitAltCost := true) (flashback := some false)
                          (fromHand := false) (castFromZone := some o.zone.kind)
                          (faceOverride? := some hFace)
                    | .escape cs | .mayhem cs | .selfGraveyardAlt cs =>
                      let escFace := { face with manaCost := cs.mana }
                      let escCost := g.playManaCost casterObj escFace
                        (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                      g.canPaySpellCostWithConvokeImprovise p omenObj escFace (escCost.reduceGeneric targetRed)
                        (fromHand := false) (castFromZone := some o.zone.kind) &&
                        canPayAdd g o escFace targetRed (explicitAltCost := true) (flashback := some false)
                          (fromHand := false) (castFromZone := some o.zone.kind)
                          (faceOverride? := some escFace)
                    | .disturb _ | .bestow _ => false
                    | .warp cs | .blitz cs =>
                      g.canPayStaticAltCostNonMana p o.id cs &&
                        let warpFace := { face with manaCost := cs.mana }
                        let warpCost := g.playManaCost casterObj warpFace
                          (flashback := some false) (explicitAltCost := true) (useImplicitPermissions := false)
                        g.canPaySpellCostWithConvokeImprovise p omenObj warpFace (warpCost.reduceGeneric targetRed)
                          (fromHand := false) (castFromZone := some o.zone.kind) &&
                          canPayAdd g o warpFace targetRed (explicitAltCost := true) (flashback := some false)
                            (fromHand := false) (castFromZone := some o.zone.kind)
                            (faceOverride? := some warpFace)
                    | .selfGraveyardExtra _ | .jumpStart =>
                      payOmen (g.playManaCost casterObj face
                        (flashback := some false) (useImplicitPermissions := false))
                        (fb? := some false)
                else
                  payOmen (g.playManaCost casterObj face
                    (flashback := some false) (useImplicitPermissions := false))
                    (fb? := some false)
            | none => false)
        let canCastBack := playable.any (fun o =>
          g.canCastBackFace p o &&
            match g.modalBackFaceCardDef? o with
            | some backFace =>
              let backObj : GameObject :=
                { o with controller := some p, printed := backFace, status := { o.status with transformed := true } }
              let payBack (perm? : Option PlayPermission) : Bool :=
                let targetRed := g.maxSpellTargetGenericReduction p backObj backFace
                let cost := (g.playManaCost backObj backFace (origPerm := perm?) (flashback := some false)
                  (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g backObj backFace cost
                  (o.zone == .hand p) (some o.zone.kind)
              subfaceFreerunningOk o backObj backFace ||
                if o.zone == .exile then
                  let backPerms := (g.playPermissionsFor p o).filter fun pm =>
                    !pm.asAdventureOnly && g.playPermMatchesFace o pm (some backFace)
                  let nullPerm : Option PlayPermission := g.exiledBySourcePlayPermission? p o
                  backPerms.any (fun pm =>
                    ((!g.castSpellsOnlyAsSorcery p && pm.ignoreTiming) || g.timingAllowsCast p backFace (card? := some o)) &&
                      (!pm.payLifeEqualManaValue || g.canPayLife p (g.faceManaValue o (some backFace))) &&
                      pm.extraCost?.all (fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
                      payBack (some pm)) ||
                    (((g.playPermissionsFor p o).isEmpty || g.mayCastExiledBySource p o) &&
                      g.timingAllowsCast p backFace (card? := some o) &&
                      (nullPerm.bind (·.extraCost?)).all (fun ec => g.costPicksPayable p none (costPicksOfCostSpec ec)) &&
                      payBack nullPerm)
                else payBack none
            | none => false)
        let canCastSplit := playable.any (fun o =>
          (g.canCastSplitRight p o &&
            match (g.playBaseCard o).rightSplitCardDef? with
            | some rf =>
              let rObj : GameObject := { unmaskExiledForPlay o with controller := some p, printed := rf }
              let perm? := if o.zone == .exile then g.playPermissionFor? p o (face? := some rf) else none
              subfaceFreerunningOk o rObj rf ||
                let targetRed := g.maxSpellTargetGenericReduction p rObj rf
                let cost := (g.playManaCost rObj rf (origPerm := perm?) (flashback := some false)
                  (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g rObj rf cost
                  (o.zone == .hand p) (some o.zone.kind)
            | none => false) ||
          (g.canCastFused p o &&
            match fusedCardDef? (g.playBaseCard o) with
            | some ff =>
              let fObj : GameObject := { unmaskExiledForPlay o with controller := some p, printed := ff }
              subfaceFreerunningOk o fObj ff ||
                let targetRed := g.maxSpellTargetGenericReduction p fObj ff
                let cost := (g.playManaCost fObj ff (flashback := some false)
                  (useImplicitPermissions := false)).reduceGeneric targetRed
                canPayManaOrPhyrexian g fObj ff cost
                  (o.zone == .hand p) (some o.zone.kind)
            | none => false))
        let canCastProto := playable.any (fun o =>
          g.canCastPrototyped p o &&
            match (g.playBaseCard o).prototypeSpec? with
            | some (mc, pw, tw) =>
              let protoFace := (g.playBaseCard o).prototypedCardDef mc pw tw
              let protoObj : GameObject :=
                { unmaskExiledForPlay o with controller := some p, printed := protoFace, unprototypedCard := some (g.playBaseCard o) }
              let perm? := if o.zone == .exile then g.playPermissionFor? p o (face? := some protoFace) else none
              let targetRed := g.maxSpellTargetGenericReduction p protoObj protoFace
              let cost := (g.playManaCost protoObj protoFace (origPerm := perm?) (flashback := some false)
                (useImplicitPermissions := false)).reduceGeneric targetRed
              canPayManaOrPhyrexian g protoObj protoFace cost
                (o.zone == .hand p) (some o.zone.kind)
            | none => false)
        if canCastAdventure || canCastOmen || canCastBack || canCastSplit || canCastProto then true
        else
          let canSuspend : Bool :=
            !g.cantCastSpellsThisTurn p &&
              !g.cantCastFromZoneByRule p .hand &&
              !g.splitSecondOnStack &&
              !g.combatLocksNonManaAbilities &&
              !g.opponentsCantCastOnActiveTurn p &&
              handObjs.any (fun o =>
                isDiscardableCard o &&
                  !g.cantCastCardFromZone p o &&
                  let bc := g.baseCard o
                  match (g.currentKeywords o).findSome? (fun | .suspend _ cs => some cs | _ => none) with
                  | none => false
                  | some costSpec =>
                    let mc := costSpec.manaCost
                    let spend := g.withSpendAsAnyColor p {}
                    let pool : ManaPool := (pl?.map Player.manaPool).getD {}
                    !g.spellNameForbidden bc.name &&
                      g.timingAllowsCast p bc (card? := some o) &&
                      (!mc.includesManaPayment ||
                        if !g.costHasLifePayableSymbol p mc then
                          g.canPayFromSources pool mc (g.manaSources p).toList (spend := spend)
                        else
                          let maxLife :=
                            if !g.canPayLife p 1 then 0
                            else ((pl?.map Player.life).getD 0).toNat
                          (g.manaCostLifeVariants p mc maxLife).any fun (lifePaid, v) =>
                            (lifePaid == 0 || g.canPayLife p lifePaid) &&
                              (!v.includesManaPayment ||
                                g.canPayFromSources pool v (g.manaSources p).toList (spend := spend))))
          let canForetell : Bool :=
            g.isOnActiveTeam p &&
              let pool : ManaPool := (pl?.map Player.manaPool).getD {}
              let spend := g.withSpendAsAnyColor p {}
              handObjs.any (fun o =>
                isDiscardableCard o &&
                  ((g.currentKeywords o).any (fun | .foretell _ => true | _ => false) ||
                    (g.grantedForetellCost? p o).isSome)) &&
                g.canPayFromSources pool (ManaCost.ofGeneric 2) (g.manaSources p).toList (spend := spend)
          let canPlot : Bool :=
            g.asSorcery? p &&
              let pool : ManaPool := (pl?.map Player.manaPool).getD {}
              let spend := g.withSpendAsAnyColor p {}
              let libTop := match pl?.bind (·.library.back?) |>.bind g.findObject? with | some t => #[t] | none => #[]
              (handObjs ++ libTop).any fun o =>
                (g.plotActionCosts p o).any fun (mc, lifeCost) =>
                  (lifeCost == 0 || g.canPayLife p lifeCost) &&
                    (!mc.includesManaPayment ||
                      g.canPayFromSources pool mc (g.manaSources p).toList (spend := spend))
          let canCompanion : Bool :=
            g.asSorcery? p &&
              pl?.any (fun pl =>
                pl.companion?.isSome && !pl.companionUsed &&
                  g.canPayFromSources pl.manaPool (ManaCost.ofGeneric 3) (g.manaSources p).toList
                    (spend := g.withSpendAsAnyColor p {}))
          let canUnlockRoomDoor : Bool :=
            perms.any fun o =>
              [false, true].any fun rightDoor =>
                g.canUnlockDoor p o rightDoor &&
                  match g.unlockDoorManaCost? p o rightDoor with
                  | some mc => g.canPayUnlockDoorCostFromSources p mc
                  | none => false
          if canSuspend || canForetell || canPlot || canCompanion || canUnlockRoomDoor then true
          else
            let exileObjs := (g.zoneObjects .exile).filter (·.owner == p)
            let cmdObjs := (g.zoneObjects .command).filter (fun o => o.owner == p && isDiscardableCard o)
            let otherActPerms := g.battlefield.filter fun o =>
              !g.controlledBy o p && (g.activatedAbilitiesOf o).any fun ab =>
                ab.anyPlayerCanActivate || ab.opponentsOnlyCanActivate
            let actObjs := perms ++ otherActPerms ++ handObjs ++ gyObjs ++ exileObjs ++ cmdObjs
            actObjs.any (fun o =>
              let abs := g.activatedAbilitiesOf o
              Id.run do
                for h : idx in [0:abs.size] do
                  let ab := abs[idx]'h.upper
                  let isTurnFaceUp := o.status.faceDown && ab.isTurnFaceUp
                  let freeEquipAlt := !isTurnFaceUp && g.hasFirstEquipFree p ab (some o)
                  let effAb := if freeEquipAlt then { ab with cost := CostSpec.ofMana ManaCost.zero } else ab
                  let candidateCosts := g.abilityCandidateManaCosts p o ab isTurnFaceUp
                  let excludeIds := if !isTurnFaceUp && effAb.cost.tap then #[o.id] else #[]
                  if g.canActivate p o ab (idx? := some idx) &&
                      candidateCosts.any (fun manaCost =>
                        if !g.costHasLifePayableSymbol p manaCost then
                          g.canPayAbilityCostFromSources p o effAb manaCost
                            (isTurnFaceUp := isTurnFaceUp) (excludeIds := excludeIds)
                        else
                          let baseLife := effAb.cost.payLife
                          let maxLife :=
                            match pl? with
                            | some pl =>
                              if pl.life > Int.ofNat baseLife then (pl.life - Int.ofNat baseLife).toNat else 0
                            | none => 0
                          (g.manaCostLifeVariants p manaCost maxLife).any fun (lifePaid, mc) =>
                            (lifePaid == 0 || g.canPayLife p (baseLife + lifePaid)) &&
                              g.canPayAbilityCostFromSources p o effAb mc
                                (isTurnFaceUp := isTurnFaceUp) (excludeIds := excludeIds)) then
                    return true
                return false)

end Game
end Mtg.Engine
