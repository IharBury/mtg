import Mtg.Engine.Game.Trampoline

/-!
# Shared Resolution-Choice Types & Chaining Helpers (`Game.ResolutionChoices.Common`)

`ChoiceAnswer`, chained non-mana resolution-cost pick helpers, retargeting
helpers (`retargetStackObjectAtSlot`), and `finishProposalCostPick`.
-/

namespace Mtg.Engine
namespace Game

/-- An answer to a `ResolutionChoice`. -/
inductive ChoiceAnswer where
  | accept
  | decline
  | objects (ids : Array ObjectId)
  | discard (id : ObjectId)
  | mode (idx : Nat)
  | name (name : String)
deriving BEq

def applyOrChainInstr (g : Game) (p : PlayerId) (next : Instruction)
    (sourceId : Option ObjectId) : Game :=
  if next == .noop then g
  else if let .chooseReplacement .. := g.pending then
    g.chainTask (.interp {
      ctx := { controller := p, sourceId }
      queue := #[next]
      stack := #[] })
  else
    g.runInstruction { controller := p, sourceId } next

/-- Build a non-declinable `chooseObjects` prompt for a follow-up `CostPick` in a
compound resolution cost (after mana or an earlier pick has already been paid). -/
def mkChainedCostPickChoice (g : Game) (p : PlayerId) (pick : CostPick)
    (sourceId : Option ObjectId) (restPicks : Array CostPick) (paidTimes : Nat) :
    ResolutionChoice :=
  let cands := g.costPickCandidates p sourceId pick
  let isOrPick := match pick with | .custom (.or _) => true | _ => false
  let isDiscPick := match pick with | .custom (.discard ..) => true | _ => false
  .chooseObjects {
    candidates := cands
    prompt := s!"choose what to {pick.phrase}"
    policy := .costPick pick sourceId (canDecline := false)
    defaultPick :=
      if pick.requiresSharedCardType then .shareCardType pick.count
      else if pick.requiresSharedCreatureType then .shareCreatureType pick.count
      else if pick.requiresDistinctNames then .distinctNames pick.count
      else .first pick.count
    action := .payPickThen pick .noop sourceId restPicks paidTimes
    acceptSacrificeAlias := pick.isBfSacRemoval || isOrPick
    acceptDiscardAlias := isDiscPick || isOrPick
    liveZone? := if pick.isBfSacRemoval && !isOrPick then some .battlefield else none
  }

/-- Commit one `payPickThen` pick (either directly or after `.counterKind`
disambiguation), chain any remaining `restPicks`, and deliver `deliverBoolChoice`
once the last pick completes. -/
def finishPayPickThen (g : Game) (p : PlayerId) (abId sourceId : Option ObjectId)
    (pick : CostPick) (ids : Array ObjectId) (counterKinds : Array CounterKind)
    (next : Instruction) (restPicks : Array CostPick) (paidTimes : Nat) :
    Except String Game := do
  let g ← g.payCostPick p abId sourceId pick ids (counterKinds := counterKinds)
  let g := applyOrChainInstr g p next sourceId
  if let some nextPick := restPicks[0]? then
    let nextRest := restPicks.extract 1 restPicks.size
    let nextChoice := mkChainedCostPickChoice g p nextPick sourceId nextRest paidTimes
    if g.pending != .none then
      return g.chainWork (.restorePending (.resolutionChoice p nextChoice) none #[])
    else
      return g.beginResolutionChoice p nextChoice
        s!"{g.playerName p} chooses what to {nextPick.phrase}"
  else
    let g := g.deliverBoolChoice true paidTimes
    return g.finishResolutionChoice

/-- Reveal the face-up pile, then let an opponent choose which pile goes to hand. -/
def continueRiddlesSplit (g : Game) (controller : PlayerId)
    (faceUp faceDown : Array ObjectId) : Game :=
  let g :=
    if faceUp.isEmpty then g
    else g.record (GameEvent.revealed g.turnNumber controller faceUp
      (cause := some (g.resolvingOrRuleCause controller)))
  let g :=
    faceUp.foldl (fun acc id =>
      match acc.findObject? id with
      | some o => acc.logMsg s!"{acc.playerName controller} reveals {acc.name o}"
      | none => acc) g
  match (g.livingOpponents controller)[0]? with
  | some opp =>
    g.beginResolutionChoice opp.id
      (.chooseBool "choose the face-up pile for that player's hand (accept), or the face-down pile (decline)"
        (defaultAns := .accept)
        (kind := .riddlesChoosePile controller faceUp faceDown)
        (guard := { subjectPlayer? := some controller }))
      s!"{opp.name} chooses which pile goes to {g.playerName controller}'s hand"
  | none =>
    g.applyRiddlesPiles controller faceUp faceDown false (alreadyRevealed := true)

/-- Convert a retargeting `ChoiceAnswer` (`.objects #[id]` or `.mode playerIdx`) to a `Target`. -/
def retargetAnswerToTarget? (g : Game) : ChoiceAnswer → Option Target
  | .objects #[id] =>
    match g.findObject? id with
    | some o => some (if o.isOnBattlefield then Target.permanent id else Target.card id)
    | none => some (Target.permanent id)
  | .mode idx =>
    if idx < g.players.size then some (Target.player ⟨idx⟩) else none
  | _ => none

/-- True when stack object `c`'s target slot `slotIdx` has at least one legal
target different from its current target (CR 115.7a). -/
def hasAlternateLegalTargetForSlot (g : Game) (c : ObjectId) (slotIdx : Nat)
    (staged : Array Target) : Bool :=
  match g.findObject? c, g.stackEntry? c with
  | some obj, some e =>
    if h : slotIdx < e.targets.size then
      let curT := e.targets[slotIdx]
      let baseStaged := if staged.isEmpty then e.targets else staged
      let spec := g.targetSpecOf obj
      let selfSource := obj.sourceId.orElse (fun _ => if obj.zone == .stack then some obj.id else none)
      let selfStackId := if obj.zone == .stack then some obj.id else none
      let totalPos := e.targets.size + e.skippedOptionalSlots.size
      let posIndices : Array Nat :=
        if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
        else ((List.range totalPos).filter (fun s => !e.skippedOptionalSlots.contains s)).toArray
      let actualPos := posIndices[slotIdx]?.getD slotIdx
      let stagedSlots := Game.targetSlotsForPosIndices spec posIndices baseStaged
      let effCtrl := (g.controllerOf obj).getD e.controller
      let legal := g.legalTargetsForSlot effCtrl (spec.slotAtPos actualPos) selfSource selfStackId stagedSlots
      legal.any fun t =>
        t != curT &&
          (slotIdx + 1 < e.targets.size ||
            g.validTargetArrayForEntry e obj spec (baseStaged.setIfInBounds slotIdx t) (allowUnchangedIllegal := true))
    else false
  | _, _ => false

/-- Advance to the next target slot of `targets[0]` (`slotIdx + 1`), or commit
`staged` onto `targets[0]` and move on to `targets[1:]` once all slots of `targets[0]`
have been answered (CR 707.10c / 115.3 / 115.7d). -/
def advanceRetarget (g : Game) (p : PlayerId) (targets : Array ObjectId)
    (slotIdx slotCount : Nat) (staged : Array Target) (strictErrors : Bool)
    (mustChange : Bool := false) : Game :=
  if slotIdx + 1 < slotCount then
    g.change (.pending (.resolutionChoice p (.retargetStackObjects targets (slotIdx + 1) staged strictErrors mustChange)))
  else
    let g :=
      match targets[0]? with
      | some c =>
        match g.stackEntry? c, g.findObject? c with
        | some e, some obj =>
          if staged.isEmpty || staged == e.targets then g
          else
            let spec := g.targetSpecOf obj
            if g.validTargetArrayForEntry e obj spec staged (allowUnchangedIllegal := true) then
              let g := g.setStackEntryTargets c staged (dividedDamage := e.dividedDamage)
              if strictErrors && !mustChange then g else g.logMsg "A new target is chosen for the spell"
            else
              g.logMsg (if strictErrors && !mustChange then "Those targets stay unchanged" else "That target stays unchanged")
        | _, _ => if strictErrors && !mustChange then g else g.logMsg "The spell is no longer on the stack"
      | none => g
    let rest := targets.extract 1 targets.size
    if rest.isEmpty then g.finishResolutionChoice
    else g.change (.pending (.resolutionChoice p (.retargetStackObjects rest 0 #[] strictErrors mustChange)))

/-- Handle `ResolutionChoice.retargetStackObjects` for both strict copy retargeting
(`strictErrors := true`), mandatory retargeting (`mustChange := true`, CR 115.7a),
and optional spell-retarget effects (`strictErrors := false`, MSH 722). -/
def retargetStackObjectAtSlot (g : Game) (p : PlayerId) (targets : Array ObjectId)
    (slotIdx : Nat) (staged : Array Target) (strictErrors : Bool)
    (answer : ChoiceAnswer) (mustChange : Bool := false) : Except String Game := do
  let some c := targets[0]? | return g.finishResolutionChoice
  let curTargets := (g.stackEntry? c).map (·.targets) |>.getD #[]
  let baseStaged := if staged.isEmpty then curTargets else staged
  let applySingleTarget (missingErr : String) : Except String Game := do
    let some t := retargetAnswerToTarget? g answer | throw missingErr
    match g.findObject? c, g.stackEntry? c with
    | some obj, some e =>
      if slotIdx >= e.targets.size then
        let g := if strictErrors && !mustChange then g else g.logMsg "That target stays unchanged"
        return advanceRetarget g p targets slotIdx e.targets.size baseStaged strictErrors mustChange
      let spec := g.targetSpecOf obj
      let selfSource := obj.sourceId.orElse (fun _ => if obj.zone == .stack then some obj.id else none)
      let selfStackId := if obj.zone == .stack then some obj.id else none
      let totalPos := e.targets.size + e.skippedOptionalSlots.size
      let posIndices : Array Nat :=
        if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
        else ((List.range totalPos).filter (fun s => !e.skippedOptionalSlots.contains s)).toArray
      let actualPos := posIndices[slotIdx]?.getD slotIdx
      let stagedSlots := Game.targetSlotsForPosIndices spec posIndices baseStaged
      let effCtrl := (g.controllerOf obj).getD e.controller
      let slotLegal := (g.legalTargetsForSlot effCtrl (spec.slotAtPos actualPos) selfSource selfStackId stagedSlots).contains t
      if !slotLegal then
        if strictErrors then throw "Illegal target (CR 601.2c)"
        else
          let g := g.logMsg "That target stays unchanged"
          return advanceRetarget g p targets slotIdx e.targets.size baseStaged strictErrors mustChange
      if mustChange && e.targets[slotIdx]? == some t &&
          hasAlternateLegalTargetForSlot g c slotIdx baseStaged then
        throw "Must choose a different legal target (CR 115.7a)"
      let nextStaged := baseStaged.setIfInBounds slotIdx t
      if slotIdx + 1 >= e.targets.size &&
          !g.validTargetArrayForEntry e obj spec nextStaged (allowUnchangedIllegal := true) then
        if strictErrors then throw "Illegal target (CR 601.2c)"
        else
          let g := g.logMsg "That target stays unchanged"
          return advanceRetarget g p targets slotIdx e.targets.size baseStaged strictErrors mustChange
      let g :=
        if strictErrors && !mustChange then
          g.logMsg s!"{g.playerName p} chooses {g.targetLogName t} as the copy's new target"
        else g
      return advanceRetarget g p targets slotIdx e.targets.size nextStaged strictErrors mustChange
    | _, _ =>
      if strictErrors && !mustChange then throw "The copy left the stack"
      else return (g.logMsg "The spell is no longer on the stack").finishResolutionChoice
  match answer with
  | .decline =>
    if mustChange && hasAlternateLegalTargetForSlot g c slotIdx baseStaged then
      throw "Must choose a new target (CR 115.7a)"
    return advanceRetarget g p targets slotIdx curTargets.size baseStaged strictErrors mustChange
  | .objects ids =>
    if strictErrors && !mustChange && slotIdx == 0 && ids.size > 1 then
      let some obj := g.findObject? c | throw "The copy left the stack"
      let some e := g.stackEntry? c | throw "The copy left the stack"
      if ids.size != e.targets.size then
        throw "Choose a new target for the copy, or decline to keep it"
      let cand := ids.map fun id =>
        match g.findObject? id with
        | some o => if o.isOnBattlefield then Target.permanent id else Target.card id
        | none => Target.permanent id
      let spec := g.targetSpecOf obj
      if !g.validTargetArrayForEntry e obj spec cand (allowUnchangedIllegal := true) then
        throw "Illegal target (CR 601.2c)"
      let g := g.setStackEntryTargets c cand (dividedDamage := e.dividedDamage)
      let g := g.logMsg s!"{g.playerName p} chooses new targets for the copy"
      let rest := targets.extract 1 targets.size
      if rest.isEmpty then return g.finishResolutionChoice
      return g.change (.pending (.resolutionChoice p (.retargetStackObjects rest 0 #[] strictErrors mustChange)))
    else
      applySingleTarget (if mustChange then "Choose a new target (CR 115.7a)"
        else "Choose a new target, or decline to keep it")
  | .mode _ =>
    applySingleTarget "Illegal target (CR 601.2c)"
  | _ => throw (if mustChange then "Choose a new target (CR 115.7a)"
    else "Choose a new target, or decline to keep it")

/-- Execute `payCostPick` for a proposal `.costPicks` step (either directly or
after `.counterKinds` resolves ambiguous counter kinds) and continue
or complete the proposed activation. -/
def finishProposalCostPick (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (sourceId : ObjectId) (picks : Array CostPick) (pick : CostPick)
    (ids : Array ObjectId) (counterKinds : Array CounterKind)
    (tapSrc sacSrc discSrc : Bool) (exileGySrc : Bool := false)
    (untapSrc : Bool := false) : Except String Game := do
  let g ← g.payCostPick p (some prop.spellId) (some sourceId) pick ids
    (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
    (discardOrExileHandSource := discSrc)
    (exileGraveyardSource := exileGySrc)
    (counterKinds := counterKinds)
    (untapSource := untapSrc)
  if g.proposedSpell.isNone then
    return g
  let completedAfterContinue (gCur : Game) : Bool :=
    if prop.kind == .turnFaceUp then
      (gCur.findObject? prop.spellId).any (fun o => o.isOnBattlefield && !o.status.faceDown)
    else if let .unlockDoor rightDoor := prop.kind then
      (gCur.findObject? prop.spellId).any (fun o =>
        o.isOnBattlefield && (if rightDoor then o.status.rightDoorUnlocked else o.status.leftDoorUnlocked))
    else
      (gCur.findObject? prop.spellId).any (·.zone == .stack)
  let restPicks := picks.extract 1 picks.size
  if prop.kind != .spell && !g.propHasRemainingExtraCosts prop (remainingPicks := restPicks) then
    let fallbackName :=
      if prop.originalSnapshot.name.isEmpty then g.name prop.original
      else prop.originalSnapshot.name
    let srcName := ((g.findObject? sourceId).map g.name).getD fallbackName
    let g := (if g.consecutivePasses != 0 then g.change (.consecutivePasses 0) else g).becomeActivated p
      srcName (some sourceId) prop.activation
      (abilityId := some prop.spellId)
      (sourceSnapshot := some prop.originalSnapshot)
      (sourceOriginal := some prop.original)
    if g.proposedSpell.isNone && !completedAfterContinue g then
      return g
    return g.resumeAfterBecomeCast
  else
    let g ← g.continueCostPicks prop restPicks true
    if g.proposedSpell.isNone && !completedAfterContinue g then
      return g
    return g.resumeAfterBecomeCast

end Game
end Mtg.Engine
