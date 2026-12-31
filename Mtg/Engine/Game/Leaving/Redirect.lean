import Mtg.Engine.Game.CombatAssignment
import Mtg.Engine.Game.Leaving.Permanent
import Mtg.Engine.Game.ProposalResume

/-!
# CR 800.4 Pending & Resolution-Choice Redirection (`Game.Leaving.Redirect`)

`redirectResolutionChoiceAfterLeave` and `redirectPendingAfterLeave` updating,
pruning, or transferring open prompts when a player leaves a multiplayer game.
-/

namespace Mtg.Engine
namespace Game

private def clearPendingLocal (g : Game) : Game :=
  if g.pending != .none then g.change (.pending .none) else g

private def clearPendingAndLocal (g : Game) (cs : Array EngineChange) : Game :=
  let all := (if g.pending != .none then #[EngineChange.pending .none] else #[]) ++ cs
  if all.isEmpty then g else g.changes all

/-- A living teammate of `p` who is still eligible to declare blockers for `p`'s defending team
(CR 805.10d / 810.7): matches any living teammate `m` of `p` when at least one attacking creature's
attack target is `m` or a teammate of `m` (including a teammate `p` who has already left the game). -/
private def livingDefendingTeammate? (g : Game) (p : PlayerId) : Option PlayerId :=
  g.livingPlayers.find? (fun m =>
    g.areTeammates p m.id &&
      g.battlefield.any (fun o =>
        o.status.attacking &&
          match g.defendingPlayerOfStatus o.status with
          | some targetP => targetP == m.id || g.areTeammates targetP m.id
          | none => false))
    |>.map (·.id)

/-- Whether player `p`'s departure invalidates an open CR 509.1e–f `.payBlockTax` window:
true when `p` is the declarer, current payer, a remaining taxed teammate, or a declared blocker
or attacker left the battlefield / stopped attacking WITH `p` (comparing `preLeave?` against `g`,
so blockers already sacrificed for mana during CR 509.1e before `p` left do NOT invalidate the window). -/
def isPayBlockTaxInvalidatedByLeave (preLeave? : Option Game) (g : Game) (p q declarer : PlayerId)
    (assignments : Array (ObjectId × ObjectId)) (remTaxes : Array (PlayerId × Nat)) : Bool :=
  q == p || declarer == p ||
  remTaxes.any (fun (tp, _) => tp == p) ||
  match preLeave? with
  | some pre =>
    assignments.any fun (bid, aid) =>
      let bWasOnBf := (pre.findObject? bid).any (·.isOnBattlefield)
      let bNowOnBf := (g.findObject? bid).any (·.isOnBattlefield)
      let aWasAttacking := (pre.findObject? aid).any (fun a => a.isOnBattlefield && a.status.attacking)
      let aNowAttacking := (g.findObject? aid).any (fun a => a.isOnBattlefield && a.status.attacking)
      (bWasOnBf && !bNowOnBf) || (aWasAttacking && !aNowAttacking)
  | none => false

/-- CR 509.1h / 509.3g / 800.4j / 805.10d / 810.7: update `blockersQueue` when player `p` leaves
during `.declareBlockers`, handing off to a living teammate or next defending player, or recording
`remainedUnblocked` for every unblocked attacker if no defending player remains. -/
def redirectDeclareBlockersAfterLeave (g : Game) (p : PlayerId) : Game × Pending :=
  let livingMate? := livingDefendingTeammate? g p
  let filtered :=
    match livingMate? with
    | some mid =>
      if g.blockersQueue.contains mid then g.blockersQueue.filter (· != p)
      else g.blockersQueue.map (fun q => if q == p then mid else q)
    | none => g.blockersQueue.filter (· != p)
  if g.currentBlockersPlayer == p then
    if filtered.isEmpty then
      let g := clearPendingAndLocal g #[.blockersQueue #[]]
      let g := g.withBatch (some (.turnBased .declareBlockers)) fun g =>
        g.battlefield.foldl (fun acc o =>
          if o.status.attacking && !o.status.blocked then
            acc.record (GameEvent.remainedUnblocked acc.turnNumber (acc.snapshot o)
              (cause := some (.turnBased .declareBlockers)))
          else acc) g
      (g.logMsg "no active player remains to declare blockers (CR 800.4j)", .none)
    else
      (g.change (.blockersQueue filtered), .declareBlockers)
  else if filtered != g.blockersQueue then
    (g.change (.blockersQueue filtered), .declareBlockers)
  else (g, .declareBlockers)

/-- Helper to advance `blockersQueue` / `restQueue` when an unrelated player `p` leaves during
`.payBlockTax`, handing a later team's seat off to a living teammate when applicable. -/
private def pruneRestQueueAfterLeave (g : Game) (p : PlayerId) (restQueue : Array PlayerId) :
    Array PlayerId :=
  match livingDefendingTeammate? g p with
  | some mid =>
    if restQueue.contains mid then restQueue.filter (· != p)
    else restQueue.map (fun q => if q == p then mid else q)
  | none => restQueue.filter (· != p)

private def interpTargetsAllIllegalLocal (g : Game) (st : InterpState) : Bool :=
  !st.ctx.targets.isEmpty &&
    g.sequenceAllTargetsIllegal st.ctx.controller
      { targets := st.ctx.targetSpec, body := .noop } st.ctx.targets st.ctx.sourceId

private def hasDeclineBranchLocal (g : Game) : Bool :=
  match g.topInterp? with
  | some st =>
    match st.stack.back? with
    | some (.onBoolChoice _ onNo _ _ _) => onNo != .noop
    | some (.afterOptionalCost _ _ _ onNo _ _ _ _) => onNo != .noop
    | some (.unlessPays _ ifUnpaid _) => ifUnpaid != .noop
    | some (.whirlwindDenialStep ..) => true
    | _ => false
  | none => false

private def pruneCollectPlayersLocal (g : Game) : Game :=
  g.modifyTopInterpCont fun
    | .collectPlayersChoice mode cur rest ch dObj dBool =>
      let livingRest := rest.filter g.stillInGame
      let livingCh := ch.filter (fun (pid, _) => g.stillInGame pid)
      if livingRest != rest || livingCh != ch then
        some (.collectPlayersChoice mode cur livingRest livingCh dObj dBool)
      else none
    | _ => none

private def declineAndClearLocal (g : Game) (p q : PlayerId)
    (extraChanges : Array EngineChange := #[])
    (departing? : Option PlayerId := if q == p then some p else none) : Game × Pending :=
  let g := clearPendingAndLocal g extraChanges
  (g.deliverInterpDecline departing?, .none)

@[noinline] private def redirectChooseBoolInterpSelfLeave (g : Game) (p : PlayerId)
    (clearProp : Array EngineChange) (cost? : Option CostSpec)
    (guard : BoolChoiceGuard) (isUnlessPays : Bool) (counterSpellId? : Option ObjectId) :
    Game × Pending :=
  let g := clearPendingAndLocal g clearProp
  if isUnlessPays then
    let g := g.logMsg s!"{g.playerName p} does not pay (CR 800.4f)"
    match g.topInterp? with
    | some st =>
      match st.stack.back? with
      | some (.unlessPays ..) | some (.whirlwindDenialStep ..) => (g.deliverInterpDecline (some p), .none)
      | _ =>
        match counterSpellId?.bind g.findObject? |>.filter (·.zone == .stack) with
        | none => (g.deliverInterpDecline (some p), .none)
        | some o =>
          if g.controlledBy o p then (g.deliverInterpDecline (some p), .none)
          else
            let g := g.withFreshScope fun g =>
              g.counterStackSpell o.id (controller := some st.ctx.controller)
            (g, g.pending)
    | none =>
      let caster := (g.currentResolvingContext?.bind Prod.snd).getD (g.opponent p)
      match counterSpellId?.bind g.findObject? |>.filter (·.zone == .stack) with
      | none => (g, .none)
      | some o =>
        if g.controlledBy o p then (g, .none)
        else
          let g := g.withFreshScope fun g =>
            g.counterStackSpell o.id (controller := some caster)
          (g, g.pending)
  else
    let hadDecline := hasDeclineBranchLocal g
    let g :=
      if cost?.any (·.hasMana) then
        g.logMsg s!"{g.playerName p} does not pay (CR 800.4f)"
      else if let some msg := guard.leaveDeclineMsg? then
        g.logMsg msg
      else if hadDecline then
        g.logMsg s!"{g.playerName p} declines (CR 800.4f)"
      else g
    (g.deliverInterpDecline (some p), .none)

@[noinline] private def redirectChooseBoolInterpOtherLeave (g : Game) (p q : PlayerId)
    (pending : Pending) (cost? : Option CostSpec) (sourceId : Option ObjectId)
    (guard : BoolChoiceGuard) (isUnlessPays : Bool) (counterSpellId? : Option ObjectId) :
    Game × Pending :=
  if isUnlessPays then
    match counterSpellId? with
    | some sid =>
      if !(g.findObject? sid).any (·.zone == .stack) then
        let g := (clearPendingLocal g).deliverBoolChoice true
        (g, .none)
      else (g, pending)
    | none =>
      match g.topInterp? with
      | some st =>
        if !g.stillInGame st.ctx.controller || interpTargetsAllIllegalLocal g st then
          ((clearPendingLocal g).deliverBoolChoice true, .none)
        else (g, pending)
      | none => (g, pending)
  else if guard.liveOnBattlefield.any (fun id => !(g.findObject? id).any (·.isOnBattlefield)) then
    declineAndClearLocal g p q #[] none
  else if guard.untappedSource?.any (fun sid =>
      !(g.findObject? sid).any (fun o => o.isOnBattlefield && !o.status.tapped)) then
    declineAndClearLocal g p q #[] none
  else if guard.counterOnSource?.any (fun (sid, ck) =>
      !(g.findObject? sid).any (fun o => o.isOnBattlefield && o.status.counterCount ck > 0)) then
    declineAndClearLocal g p q #[] none
  else if guard.liveTarget?.any (fun tgt =>
      !(g.legalTargetsForSpec q .anyTarget sourceId).contains tgt) then
    declineAndClearLocal (g.logMsg "The target is no longer legal") p q #[] none
  else if cost?.isNone && guard.liveOnBattlefield.isEmpty && guard.liveTarget?.isNone &&
      guard.subjectPlayer?.isNone && g.topInterp?.any (interpTargetsAllIllegalLocal g) then
    declineAndClearLocal (g.logMsg "The target is no longer legal") p q #[] none
  else
    (pruneCollectPlayersLocal g, pending)

@[noinline] private def redirectChooseBoolAfterLeave (g : Game) (p q : PlayerId)
    (choice : ResolutionChoice) (pending : Pending) (abortedProp : Bool)
    (clearProp : Array EngineChange)
    (prompt : String) (cost? : Option CostSpec) (maxTimes : Nat) (defaultAns : BoolDefault)
    (kind : BoolChoiceKind) (sourceId : Option ObjectId) (guard : BoolChoiceGuard) :
    Game × Pending :=
  match kind with
  | .beginOnBattlefield cards | .revealOpeningHandUpkeepLook cards _ _ =>
    let liveCards := cards.filter fun id =>
      (g.findObject? id).any fun o => g.stillInGame o.owner && o.zone == .hand o.owner
    match liveCards[0]?.bind g.findObject? with
    | none =>
      (clearPendingAndLocal g (if q == p then clearProp else #[]), .none)
    | some firstObj =>
      let nextOwner := firstObj.owner
      let (nextPrompt, nextKind, nextLog) :=
        match g.openingRevealUpkeepSpec? firstObj with
        | some (lc, kc) =>
          (s!"may reveal {g.name firstObj} from your opening hand (accept), or decline",
           BoolChoiceKind.revealOpeningHandUpkeepLook liveCards lc kc,
           s!"{g.playerName nextOwner} may reveal {g.name firstObj} from their opening hand")
        | none =>
          (s!"may begin the game with {g.name firstObj} on the battlefield (accept), or decline",
           BoolChoiceKind.beginOnBattlefield liveCards,
           s!"{g.playerName nextOwner} may begin the game with {g.name firstObj} on the battlefield")
      let nextChoice :=
        ResolutionChoice.chooseBool nextPrompt cost? maxTimes defaultAns nextKind sourceId guard
      if q == p then
        let g := (if clearProp.isEmpty then g else g.changes clearProp).logMsg nextLog
        (g, .resolutionChoice nextOwner nextChoice)
      else if liveCards != cards then
        (g, .resolutionChoice nextOwner nextChoice)
      else (g, pending)
  | .riddlesChoosePile controller faceUp faceDown =>
    if p == controller then
      (clearPendingAndLocal g (if q == p then clearProp else #[]), .none)
    else if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      match (g.livingOpponents controller)[0]? with
      | some opp =>
        (g.logMsg s!"{opp.name} chooses a pile (CR 800.4h)",
         .resolutionChoice opp.id choice)
      | none =>
        let g := g.withFreshScope fun g =>
          let g := clearPendingLocal g
          let g := g.withBatch none fun g =>
            faceUp.foldl (fun acc id =>
              match acc.findObject? id with
              | some o => (acc.move id (.hand o.owner) none).1
              | none => acc) g
          g.withBatch none fun g =>
            g.moveCardsToGraveyardLoop faceDown
        (g, g.pending)
    else (g, pending)
  | .phyrexian _ | .phyrexianHybrid _ _ | .phyrexianColorless | .colorLifeSubstitute .. =>
    if q == p || abortedProp then (clearPendingAndLocal g clearProp, .none)
    else (g, pending)
  | .demonstrateCopy spellId =>
    if q == p then (clearPendingAndLocal g clearProp, .none)
    else if !(g.findObject? spellId).any (·.zone == .stack) then (clearPendingLocal g, .none)
    else (g, pending)
  | .limDulsVault owner .. =>
    if q == p || owner == p then (clearPendingAndLocal g clearProp, .none)
    else (g, pending)
  | .maySearch searchSpec declineSpec? sKind sZones =>
    if q == p then
      declineAndClearLocal g p q clearProp (some p)
    else
      let liveSearch := searchSpec.candidates.filter (fun id => (g.findObject? id).isSome)
      let declineSpec' := declineSpec?.map fun ds =>
        { ds with candidates := ds.candidates.filter (fun id => (g.findObject? id).isSome) }
      if liveSearch != searchSpec.candidates || declineSpec' != declineSpec? then
        (g, .resolutionChoice q (.chooseBool prompt cost? maxTimes defaultAns
          (.maySearch { searchSpec with candidates := liveSearch } declineSpec' sKind sZones)
          sourceId guard))
      else (g, pending)
  | .exploreGraveyard cardId _ | .optionalGraveyard cardId _ | .optionalBottom cardId _ =>
    if q == p then
      declineAndClearLocal g p q clearProp (some p)
    else if !(g.findObject? cardId).any (·.zone == .library q) then
      (clearPendingLocal g, .none)
    else (g, pending)
  | .interp isUnlessPays counterSpellId? =>
    if guard.subjectPlayer? == some p then
      let g := clearPendingAndLocal g (if q == p then clearProp else #[])
      let g :=
        if g.topInterp?.any (fun st => st.ctx.controller == p) then g.dropTopInterp
        else g.deliverInterpDecline (some p)
      (g, .none)
    else if q == p then
      redirectChooseBoolInterpSelfLeave g p clearProp cost? guard isUnlessPays counterSpellId?
    else
      redirectChooseBoolInterpOtherLeave g p q pending cost? sourceId guard isUnlessPays counterSpellId?

@[noinline] private def redirectChooseObjectsSpecialA (g : Game) (p q : PlayerId)
    (choice : ResolutionChoice) (pending : Pending) (abortedProp : Bool)
    (clearProp : Array EngineChange)
    (spec : ObjectChoiceSpec) : Game × Pending :=
  match spec.action with
  | .chooseAdditionalSacrifice spellId =>
    if q == p || abortedProp then
      (clearPendingAndLocal g clearProp, .none)
    else
      let pred? : Option ObjectPred :=
        (g.findObject? spellId).bind fun sp =>
          (optionalSacrificeAnyPred? (g.baseCard sp)).orElse fun _ =>
            (g.mandatorySacrificeSpecFor? sp (g.baseCard sp)).map Prod.snd
      let env : EvalEnv := { controller := q, sourceId := some spellId }
      let liveIds := spec.candidates.filter fun id =>
        (g.findObject? id).any fun o =>
          o.isOnBattlefield && g.controlledBy o q && !g.cantSacrificeObject q o &&
            pred?.all (fun pred => EvalExpr.evalObjectPred g env (.live o) pred)
      match spec.policy with
      | .range lo hi false =>
        if liveIds.size < lo then
          (clearPendingAndLocal g clearProp, .none)
        else if liveIds != spec.candidates then
          (g, .resolutionChoice q (.chooseObjects {
            spec with
            candidates := liveIds
            policy := .range lo (min hi liveIds.size) false }))
        else (g, pending)
      | _ =>
        if liveIds.isEmpty then
          let g := clearPendingAndLocal g #[
            .proposal (.additionalSacrificeAnnounced true),
            .proposal (.additionalSacrificeIds #[])]
          let g := g.withFreshScope fun g =>
            g.chainWork (.finishPostStep (.resumeAdditionalSacrificeAfterLeave q))
          (g, .none)
        else if liveIds != spec.candidates then
          (g, .resolutionChoice q (.chooseObjects {
            spec with
            candidates := liveIds
            policy := .range 0 liveIds.size true }))
        else (g, pending)
  | .chooseCasualtySacrifice spellId minPower =>
    if q == p || abortedProp then
      (clearPendingAndLocal g clearProp, .none)
    else
      let liveIds := spec.candidates.filter fun id =>
        (g.findObject? id).any fun o =>
          o.isOnBattlefield && g.isCreature o && g.controlledBy o q &&
            !g.cantSacrificeObject q o && g.power o ≥ Int.ofNat minPower &&
            !g.proposedSpell.any (fun prop =>
              prop.additionalSacrificeIds.contains id || prop.casualtySacrificeIds.contains id)
      if liveIds.isEmpty then
        let (nextIdx, done) : Nat × Bool :=
          match g.proposedSpell with
          | some prop =>
            let nextI := prop.casualtyPendingIdx + 1
            let powersCount :=
              match g.findObject? spellId with
              | some sp =>
                ((g.proposedSpellKeywords prop sp).filterMap fun | .counted .casualty n => some n | _ => none).size
              | none => 0
            (nextI, nextI ≥ powersCount)
          | none => (0, true)
        let g := clearPendingAndLocal g #[
          .proposal (.casualtyPendingIdx nextIdx),
          .proposal (.casualtyAnnounced done)]
        let g := g.withFreshScope fun g =>
          g.chainWork (.finishPostStep (.resumeAdditionalSacrificeAfterLeave q))
        (g, .none)
      else if liveIds != spec.candidates then
        (g, .resolutionChoice q (.chooseObjects { spec with candidates := liveIds }))
      else (g, pending)
  | .chooseSpellCostObject .. =>
    if q == p || abortedProp then
      (clearPendingAndLocal g clearProp, .none)
    else
      let liveIds := spec.candidates.filter fun id => (g.findObject? id).isSome
      let req := match spec.policy with | .range lo _ _ _ => lo | _ => 1
      if liveIds.size < req then
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).chainWork (.finishPostStep
            (.reverseProposalAfterLeave q (some s!"{g.playerName q} can no longer pay the additional cost")))
        (g, .none)
      else if liveIds != spec.candidates then
        (g, .resolutionChoice q (.chooseObjects { spec with candidates := liveIds }))
      else (g, pending)
  | .chooseEscalateTap spellId =>
    if q == p || abortedProp then
      (clearPendingAndLocal g clearProp, .none)
    else
      let extra := match spec.policy with | .range lo _ _ _ => lo | _ => 1
      let tapPred? : Option ObjectPred :=
        (g.findObject? spellId).bind fun sp =>
          let escSpecs :=
            match g.proposedSpell with
            | some prop => g.proposalEscalateCosts prop sp
            | none => KeywordAbility.escalateCosts (g.baseCard sp).keywords
          soleEscalateTapPred? escSpecs
      let env : EvalEnv := { controller := q, sourceId := some spellId }
      let liveIds := (g.liveObjectCandidates q spec).filter fun id =>
        (g.findObject? id).any fun o =>
          g.controlledBy o q && tapPred?.all (fun pred => EvalExpr.evalObjectPred g env (.live o) pred)
      if liveIds.size < extra then
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).chainWork (.finishPostStep
            (.reverseProposalAfterLeave q (some s!"{g.playerName q} can't pay the escalate cost (CR 702.120a)")))
        (g, .none)
      else
        let autoSingle := liveIds.size == extra
        if liveIds != spec.candidates || autoSingle != spec.autoResolveOnSingle then
          (g, .resolutionChoice q (.chooseObjects {
            spec with
            candidates := liveIds
            autoResolveOnSingle := autoSingle }))
        else (g, pending)
  | .chooseEscalateDiscard _ | .chooseEmergeSacrifice _ _ | .chooseOfferingSacrifice _ _ true =>
    if q == p || abortedProp then
      (clearPendingAndLocal g clearProp, .none)
    else
      let req := match spec.policy with | .range lo _ _ _ => lo | _ => 1
      let liveIds := g.liveObjectCandidates q spec
      if liveIds.size < req then
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).chainWork (.finishPostStep
            (.reverseProposalAfterLeave q (some s!"{g.playerName q} can no longer pay the spell cost")))
        (g, .none)
      else if liveIds != spec.candidates then
        (g, .resolutionChoice q (.chooseObjects { spec with candidates := liveIds }))
      else (g, pending)
  | .chooseOfferingSacrifice _ _ false =>
    if q == p || abortedProp then
      (clearPendingAndLocal g clearProp, .none)
    else
      let liveIds := g.liveObjectCandidates q spec
      if liveIds.isEmpty then
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).changes #[.proposal (.offeringAnnounced true)]
            |>.chainWork (.finishPostStep .advanceProposalAfterOffering)
        (g, .none)
      else if liveIds != spec.candidates then
        (g, .resolutionChoice q (.chooseObjects { spec with candidates := liveIds }))
      else (g, pending)
  | .choosePreUnattach _ =>
    if q == p || abortedProp then
      (clearPendingAndLocal g clearProp, .none)
    else
      let liveIds := (g.liveObjectCandidates q spec).filter fun id =>
        (g.findObject? id).any fun eq =>
          g.controlledBy eq q &&
            match g.proposedSpell with
            | some prop =>
              match prop.sourceId, prop.activation with
              | some sid, some ab =>
                eq.attachedTo == some sid &&
                  let env : EvalEnv := { controller := q, sourceId := some sid }
                  let predOk :=
                    match ab.cost.items.findSome? (fun | .unattach _ pred .self => some pred | _ => none) with
                    | some pred => EvalExpr.evalObjectPred g env (.live eq) pred
                    | none => g.isEquipment eq
                  let minT := (ab.effect.targets.slots[0]?.map (·.minCount)).getD 0
                  predOk && g.objectManaValue eq ≥ minT
              | some sid, none => eq.attachedTo == some sid && g.isEquipment eq
              | none, _ => g.isEquipment eq
            | none => g.isEquipment eq
      if liveIds.isEmpty then
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).chainWork (.finishPostStep
            (.reverseProposalAfterLeave q (some s!"{g.playerName q} has no legal Equipment to unattach (CR 601.2b)")))
        (g, .none)
      else if liveIds != spec.candidates then
        (g, .resolutionChoice q (.chooseObjects { spec with candidates := liveIds }))
      else (g, pending)
  | .extrapolatePick revealer =>
    if p == revealer then
      (clearPendingAndLocal g (if q == p then clearProp else #[]), .none)
    else if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      match (g.livingOpponents revealer)[0]? with
      | some opp =>
        (g.logMsg s!"{opp.name} chooses one of them (CR 800.4h)",
         .resolutionChoice opp.id choice)
      | none =>
        let g := clearPendingLocal g
        match spec.candidates.findSome? g.findObject? with
        | some obj =>
          let id := obj.id
          let destOwner := obj.owner
          let name := g.name obj
          let g :=
            g.withFreshScope fun g =>
              let (g, _) := g.move id (.hand destOwner) none
              if let .chooseReplacement .. := g.pending then
                g.chainWork (.finishPostStep (.logPutsIntoHand destOwner id name))
              else if (g.followMovedToZone? id (· == .hand destOwner)).isSome then
                g.logMsg s!"{g.playerName destOwner} puts {name} into their hand"
              else g
          (g, g.pending)
        | none => (g, .none)
    else (g, pending)
  | .discardFromRevealedHand victim _ =>
    if p == victim || q == p then
      (clearPendingAndLocal g (if q == p then clearProp else #[]), .none)
    else (g, pending)
  | .discardChain remaining recruit drawAfter logSuffix =>
    let livingRem := remaining.filter g.stillInGame
    if q != p then
      if livingRem != remaining then
        (g, .resolutionChoice q (.chooseObjects {
          spec with action := .discardChain livingRem recruit drawAfter logSuffix }))
      else (g, pending)
    else
      let g := if clearProp.isEmpty then g else g.changes clearProp
      match g.nextActorWithHandCard livingRem with
      | none =>
        let skipped := livingRem.filter (fun r => (g.discardableHandIds r).isEmpty)
        let g := g.logForPlayers skipped (fun r =>
          s!"{g.playerName r} has no card to discard")
        let g :=
          if g.conniveSource.isSome then
            (g.change (.conniveSource none)).logMsg
              "No card is discarded; the conniving creature does not receive a +1/+1 counter"
          else g
        let g := clearPendingAndLocal g #[
          .thirstDiscardsLeft 0, .pendingDiscardsLeft 0, .discardCountPerPlayer 0]
        let g :=
          match g.discardBatch with
          | some (dbBid, dbStartIdx) =>
            let g := g.change (.discardBatch none)
            if g.currentBatch.map Prod.fst == some dbBid then
              g.finishOpenBatchAndLinkedExile dbBid dbStartIdx
            else g
          | none => g
        (g, g.pending)
      | some (np, rest) =>
        let prefixIdx := livingRem.findIdx? (· == np) |>.getD 0
        let skipped := (livingRem.extract 0 prefixIdx).filter (fun r => (g.discardableHandIds r).isEmpty)
        let g := g.logForPlayers skipped (fun r =>
          s!"{g.playerName r} has no card to discard")
        let nextLeft := if g.discardCountPerPlayer > 1 then g.discardCountPerPlayer else 0
        let npHand := g.discardableHandIds np
        let nextPolicy : ObjectChoicePolicy :=
          if g.thirstDiscardsLeft > 0 then
            .discardOrType g.thirstDiscardsLeft g.thirstDiscardType
          else
            let want := if nextLeft > 0 then nextLeft else 1
            let nReq := Nat.min want npHand.size
            .range nReq nReq false
        let nextSpec : ObjectChoiceSpec := {
          spec with
          candidates := npHand
          policy := nextPolicy
          action := .discardChain (rest.filter g.stillInGame) recruit drawAfter logSuffix
        }
        ((g.change (.pendingDiscardsLeft nextLeft)).logMsg s!"{g.playerName np} must discard a card",
         .resolutionChoice np (.chooseObjects nextSpec))
  | .createTokenCopy mods count tapped attacking attackingTarget extraCounters cause sourceId attackTargetOptions =>
    if q == p then
      declineAndClearLocal g p q clearProp (some p)
    else
      let liveIds := spec.candidates.filter fun oid =>
        (g.findObject? oid).isSome || (g.lastKnownBefore? oid).isSome
      let liveOpts :=
        if attackTargetOptions.isEmpty then #[]
        else filterLivingAttackTargets g q attackTargetOptions
      let liveAttacking :=
        if !attackTargetOptions.isEmpty && liveOpts.isEmpty then false else attacking
      if liveIds.isEmpty then
        (clearPendingLocal g, .none)
      else if h1 : liveIds.size = 1 then
        let onlyId := liveIds[0]'(by omega)
        if liveAttacking && attackingTarget.isNone then
          let g := g.withFreshScope fun g =>
            (clearPendingLocal g).chainWork
              (.createAndMarkTokensAttacking q (.copyOf (.target 0) mods) count tapped true
                sourceId cause { controller := q, targetSlots := #[#[.permanent onlyId]] }
                extraCounters liveOpts)
          (g, .none)
        else
          let g := g.withFreshScope fun g =>
            let g := clearPendingLocal g
            match g.resolveCopyTokenForObject? onlyId mods with
            | none => g.logMsg "no token is created (CR 111.5 / 111.12)"
            | some printed =>
              let resolvedTarget := g.resolveEnteringAttackTarget? q liveAttacking attackingTarget
              let isAttacking := resolvedTarget.isSome
              (g.createToken q printed (tapped := tapped) (attacking := isAttacking)
                (attackingTarget := resolvedTarget) (extraCounters := extraCounters)
                (recordRecent := true) (cause := cause) (count := count)).1
          (g, g.pending)
      else if liveIds != spec.candidates || liveOpts != attackTargetOptions || liveAttacking != attacking then
        (g, .resolutionChoice q (.chooseObjects {
          spec with
          candidates := liveIds
          action := .createTokenCopy mods count tapped liveAttacking attackingTarget
            extraCounters cause sourceId liveOpts
        }))
      else (g, pending)
  | _ => (g, pending)

@[noinline] private def redirectChooseObjectsSpecialB (g : Game) (p q : PlayerId)
    (pending : Pending) (clearProp : Array EngineChange)
    (spec : ObjectChoiceSpec) : Game × Pending :=
  match spec.action with
  | .amassArmy subtype n attach =>
    if q == p then
      declineAndClearLocal g p q (#[.stashedCause none] ++ clearProp) (some p)
    else
      let liveIds := spec.candidates.filter fun id =>
        (g.findObject? id).any fun o =>
          o.isOnBattlefield && g.controlledBy o q && g.hasSubtype o .army
      if liveIds.isEmpty then
        let g := g.withFreshScope fun g =>
          let cause := g.stashedCause
          let g := (clearPendingLocal g).change (.stashedCause none)
          g.amass q subtype n attach (cause := cause)
        (g, g.pending)
      else if h1 : liveIds.size = 1 then
        let onlyId := liveIds[0]'(by omega)
        let g := g.withFreshScope fun g =>
          let cause := g.stashedCause
          let g := (clearPendingLocal g).change (.stashedCause none)
          g.finishAmassOn q onlyId subtype n attach (cause := cause)
        (g, g.pending)
      else if liveIds != spec.candidates then
        (g, .resolutionChoice q (.chooseObjects { spec with candidates := liveIds }))
      else (g, pending)
  | .keepDestroyRest =>
    if q == p then
      declineAndClearLocal g p q (#[.stashedCause none] ++ clearProp) (some p)
    else
      let maxK := match spec.policy with | .range _ mx .. => mx | _ => 1
      let liveIds := (g.battlefield.filter (g.isCreature ·)).map (·.id)
      if liveIds.size ≤ maxK then
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).finishChooseCards q liveIds .keepDestroyRest
        (g, g.pending)
      else if liveIds != spec.candidates then
        (g, .resolutionChoice q (.chooseObjects { spec with candidates := liveIds }))
      else (g, pending)
  | .attachEquipment hostId sourceId anyNumber =>
    if q == p then
      declineAndClearLocal g p q clearProp (some p)
    else
      let liveEligible := spec.candidates.filter fun id =>
        (g.findObject? id).any fun o => o.isOnBattlefield && g.isEquipment o && g.controlledBy o q
      let hostOk :=
        (g.findObject? hostId).any (fun o =>
          o.isOnBattlefield && g.isCreature o && (!anyNumber || g.controlledBy o q)) &&
        (anyNumber || sourceId.isNone ||
          (g.legalTargetsForSpec q .permanent sourceId).contains (Target.permanent hostId))
      if !hostOk || liveEligible.isEmpty then
        declineAndClearLocal g p q #[] none
      else if liveEligible != spec.candidates then
        (g, .resolutionChoice q (.chooseObjects { spec with candidates := liveEligible }))
      else (g, pending)
  | .sacrificeOne logSuffix =>
    if q == p then
      declineAndClearLocal g p q clearProp (some p)
    else if spec.autoResolveOnSingle && logSuffix == " (least power)" then
      let liveTied := (g.leastPowerCreatures q).map (·.id)
      if liveTied.size ≤ 1 then
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).sacrificeLeastPowerCreature q
        (g, g.pending)
      else if liveTied != spec.candidates then
        (g, .resolutionChoice q (.chooseObjects { spec with candidates := liveTied }))
      else (g, pending)
    else
      let liveIds := spec.candidates.filter fun id =>
        (g.findObject? id).any fun o =>
          o.isOnBattlefield && g.controlledBy o q && !g.cantSacrificeObject q o
      if liveIds.isEmpty then
        declineAndClearLocal (g.logMsg s!"{g.playerName q} has no creature to sacrifice") p q #[] none
      else if liveIds != spec.candidates then
        (g, .resolutionChoice q (.chooseObjects { spec with candidates := liveIds }))
      else (g, pending)
  | .chooseBolsterTarget _ amount cause tail chosen =>
    let liveChosen := chosen.filter fun (_, cid) =>
      (g.findObject? cid).any (·.isOnBattlefield)
    let liveTail := tail.filter g.stillInGame
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        let (g1, ov?) := (clearPendingLocal g).stepBolsterChoose liveTail amount cause liveChosen
        match ov? with
        | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
        | none => g1
      (g, g.pending)
    else
      let liveTied := (g.leastToughnessCreatures q).map (·.id)
      if liveTied.size ≤ 1 then
        let nextChosen :=
          match liveTied[0]? with
          | some onlyId => liveChosen.push (q, onlyId)
          | none => liveChosen
        let g := g.withFreshScope fun g =>
          let (g1, ov?) := (clearPendingLocal g).stepBolsterChoose liveTail amount cause nextChosen
          match ov? with
          | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
          | none => g1
        (g, g.pending)
      else if liveTied != spec.candidates || liveChosen != chosen || liveTail != tail then
        (g, .resolutionChoice q (.chooseObjects {
          spec with
          candidates := liveTied
          action := .chooseBolsterTarget q amount cause liveTail liveChosen }))
      else (g, pending)
  | .chooseParty allPlayers rem chosen cause =>
    let liveAll := allPlayers.filter g.stillInGame
    let liveRem := rem.filter g.stillInGame
    let liveChosen := chosen.filterMap fun (pl, ids) =>
      if g.stillInGame pl then
        some (pl, ids.filter fun cid => (g.findObject? cid).any (·.isOnBattlefield))
      else none
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).stepChooseParty liveAll liveRem liveChosen cause
      (g, g.pending)
    else
      let liveEligible := g.partyEligibleCreatureIds q
      if liveEligible.isEmpty then
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).stepChooseParty liveAll liveRem (liveChosen.push (q, #[])) cause
        (g, g.pending)
      else if liveEligible != spec.candidates || liveAll != allPlayers ||
          liveRem != rem || liveChosen != chosen then
        (g, .resolutionChoice q (.chooseObjects {
          spec with
          candidates := liveEligible
          action := .chooseParty liveAll liveRem liveChosen cause }))
      else (g, pending)
  | .eachPlayerMayPutCounters controller kind amount goadChosen cantAtk tail chosen cause =>
    let liveTail := tail.filter fun pl => pl != p && g.stillInGame pl
    let liveChosen := chosen.filter fun (cp, cid) =>
      cp != p && g.stillInGame cp && (g.findObject? cid).any (·.isOnBattlefield)
    if controller == p || !g.stillInGame controller then
      (clearPendingAndLocal g clearProp, .none)
    else if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).stepEachPlayerMayPutCounters controller kind amount goadChosen cantAtk
          liveTail liveChosen cause
      (g, g.pending)
    else
      let liveCands := ((g.permanentsOf q).filter fun o =>
        g.isCreature o && !g.cantHaveCountersPutOn o kind).map (·.id)
      if liveCands.isEmpty then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).stepEachPlayerMayPutCounters controller kind amount goadChosen cantAtk
            liveTail liveChosen cause
        (g, g.pending)
      else if liveCands != spec.candidates || liveTail != tail || liveChosen != chosen then
        (g, .resolutionChoice q (.chooseObjects {
          spec with
          candidates := liveCands
          action := .eachPlayerMayPutCounters controller kind amount goadChosen cantAtk
            liveTail liveChosen cause }))
      else (g, pending)
  | .attachFoundEquipmentToHost eqId libOwner shufflesLibrary after cause =>
    let liveCands := spec.candidates.filter fun cid => (g.findObject? cid).any (·.isOnBattlefield)
    if q == p || !(g.findObject? eqId).any (·.isOnBattlefield) || liveCands.isEmpty then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        let g0 := clearPendingLocal g
        if shufflesLibrary && libOwner != p && g0.stillInGame libOwner then
          g0.shuffleSearch libOwner after
        else g0
      (g, g.pending)
    else if liveCands != spec.candidates then
      (g, .resolutionChoice q (.chooseObjects { spec with candidates := liveCands }))
    else (g, pending)
  | .eachMayPutPermanentFromHand tail cause =>
    let liveTail := tail.filter fun pl => pl != p && g.stillInGame pl
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).stepEachMayPutPermanentFromHand liveTail cause
      (g, g.pending)
    else if liveTail != tail then
      (g, .resolutionChoice q (.chooseObjects { spec with action := .eachMayPutPermanentFromHand liveTail cause }))
    else (g, pending)
  | .secretCouncilVotePermanent ctrl cands ctrKind tapAfter tail votes cause isOptional =>
    let liveTail := tail.filter fun (pl, _) => pl != p && g.stillInGame pl
    let liveCands := cands.filter fun cid => (g.findObject? cid).any (·.isOnBattlefield)
    if ctrl == p || !g.stillInGame ctrl then
      (clearPendingAndLocal g clearProp, .none)
    else if q == p || (!isOptional && liveCands.size ≤ 1) || liveCands.isEmpty then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let nextRem := if q == p then liveTail else #[(q, isOptional)] ++ liveTail
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).stepSecretCouncilVotePermanent ctrl liveCands ctrKind tapAfter nextRem votes cause
      (g, g.pending)
    else if liveCands != spec.candidates || liveTail != tail then
      (g, .resolutionChoice q (.chooseObjects {
        spec with
        candidates := liveCands
        action := .secretCouncilVotePermanent ctrl liveCands ctrKind tapAfter liveTail votes cause isOptional }))
    else (g, pending)
  | .eachOpponentExilesGreatestPower ctrl srcId? dealDmg tail chosen cause =>
    let liveTail := tail.filter fun pl => pl != p && g.stillInGame pl
    let liveChosen := chosen.filter fun (cp, cid) =>
      cp != p && g.stillInGame cp && (g.findObject? cid).any (·.isOnBattlefield)
    if ctrl == p || !g.stillInGame ctrl then
      (clearPendingAndLocal g clearProp, .none)
    else if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).stepEachOpponentExilesGreatestPower ctrl srcId? dealDmg liveTail liveChosen cause
      (g, g.pending)
    else if liveTail != tail || liveChosen != chosen then
      (g, .resolutionChoice q (.chooseObjects {
        spec with
        action := .eachOpponentExilesGreatestPower ctrl srcId? dealDmg liveTail liveChosen cause }))
    else (g, pending)
  | .eachPlayerReturnsFromGraveyard maxCount tail chosen cause =>
    let liveTail := tail.filter fun pl => pl != p && g.stillInGame pl
    let liveChosen := chosen.filter fun (cp, _) => cp != p && g.stillInGame cp
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).stepEachPlayerReturnsFromGraveyard maxCount liveTail liveChosen cause
      (g, g.pending)
    else if liveTail != tail || liveChosen != chosen then
      (g, .resolutionChoice q (.chooseObjects {
        spec with
        action := .eachPlayerReturnsFromGraveyard maxCount liveTail liveChosen cause }))
    else (g, pending)
  | .eachOpponentChoosesPermanent ctrl pred tail chosen cause =>
    let liveTail := tail.filter fun pl => pl != p && g.stillInGame pl
    let liveChosen := chosen.filter fun cid => (g.findObject? cid).any (·.isOnBattlefield)
    if ctrl == p || !g.stillInGame ctrl then
      (clearPendingAndLocal g clearProp, .none)
    else if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        let (g1, out?) := (clearPendingLocal g).stepEachOpponentChoosesPermanent ctrl pred liveTail liveChosen cause
        match out? with
        | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
        | none => g1
      (g, g.pending)
    else if liveTail != tail || liveChosen != chosen then
      (g, .resolutionChoice q (.chooseObjects {
        spec with
        action := .eachOpponentChoosesPermanent ctrl pred liveTail liveChosen cause }))
    else (g, pending)
  | .seventhDoctorChooseCard ctrl defP cause =>
    if q == p || ctrl == p || !g.stillInGame ctrl then
      declineAndClearLocal g p q clearProp none
    else if defP == p || !g.stillInGame defP then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        let (g1, _) := (clearPendingLocal g).createToken ctrl clueToken (cause := some cause)
        let g1 := (g1.record (GameEvent.investigated g1.turnNumber ctrl (cause := cause)))
          |>.logMsg s!"{g1.playerName ctrl} investigates"
        (g1.deliverStepOutcomeToInterp? { createdCount := 1, succeeded := true }).getD g1
      (g, g.pending)
    else (g, pending)
  | .chooseLeftCreatureToCopy grantMenace tail chosen cause =>
    let liveTail := tail.filter fun pl => pl != p && g.stillInGame pl
    let liveChosen := chosen.filter fun (cp, cid) =>
      cp != p && g.stillInGame cp && (g.findObject? cid).any (·.isOnBattlefield)
    let liveCands := spec.candidates.filter fun cid => (g.findObject? cid).any (·.isOnBattlefield)
    if q == p || liveCands.isEmpty then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let nextRem := if q == p then liveTail else #[q] ++ liveTail
      let g := g.withFreshScope fun g =>
        let (g1, out?) := (clearPendingLocal g).stepChooseLeftCreatureToCopy grantMenace nextRem liveChosen cause
        match out? with
        | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
        | none => g1
      (g, g.pending)
    else if liveCands != spec.candidates || liveTail != tail || liveChosen != chosen then
      (g, .resolutionChoice q (.chooseObjects {
        spec with
        candidates := liveCands
        action := .chooseLeftCreatureToCopy grantMenace liveTail liveChosen cause }))
    else (g, pending)
  | .metaCrisisChooseFirst tail chosen cause =>
    let liveTail := tail.filter fun pl => pl != p && g.stillInGame pl
    let liveChosen := chosen.filter fun (cp, fid, _) =>
      cp != p && g.stillInGame cp && (g.findObject? fid).any (·.isOnBattlefield)
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        let (g1, out?) := (clearPendingLocal g).stepMetaCrisisChooseFirst liveTail liveChosen cause
        match out? with
        | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
        | none => g1
      (g, g.pending)
    else if liveTail != tail || liveChosen != chosen then
      (g, .resolutionChoice q (.chooseObjects {
        spec with
        action := .metaCrisisChooseFirst liveTail liveChosen cause }))
    else (g, pending)
  | .metaCrisisChooseSecond firstId tail chosen cause =>
    let liveTail := tail.filter fun pl => pl != p && g.stillInGame pl
    let liveChosen := chosen.filter fun (cp, fid, _) =>
      cp != p && g.stillInGame cp && (g.findObject? fid).any (·.isOnBattlefield)
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        let (g1, out?) := (clearPendingLocal g).stepMetaCrisisChooseFirst liveTail liveChosen cause
        match out? with
        | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
        | none => g1
      (g, g.pending)
    else if liveTail != tail || liveChosen != chosen then
      (g, .resolutionChoice q (.chooseObjects {
        spec with
        action := .metaCrisisChooseSecond firstId liveTail liveChosen cause }))
    else (g, pending)
  | .eachPlayerChooseExile controller filter maxPerPlayer tail chosen cause
      destroyInstead ownControlOnly exactCount untilSourceLeaves sourceId? phaseOutUnchosen =>
    let liveTail := tail.filter fun pl => pl != p && g.stillInGame pl
    let liveChosen := chosen.filter fun cid => (g.findObject? cid).any (·.isOnBattlefield)
    if controller == p || !g.stillInGame controller then
      (clearPendingAndLocal g clearProp, .none)
    else if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).stepEachPlayerChooseExile controller filter maxPerPlayer
          liveTail liveChosen cause destroyInstead ownControlOnly exactCount untilSourceLeaves sourceId? phaseOutUnchosen
      (g, g.pending)
    else
      let liveCands := spec.candidates.filter fun cid => (g.findObject? cid).any (·.isOnBattlefield)
      if liveCands.isEmpty || (ownControlOnly && exactCount && liveCands.size ≤ maxPerPlayer) then
        let nextChosen := if ownControlOnly && exactCount then liveChosen ++ liveCands else liveChosen
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).stepEachPlayerChooseExile controller filter maxPerPlayer
            liveTail nextChosen cause destroyInstead ownControlOnly exactCount untilSourceLeaves sourceId? phaseOutUnchosen
        (g, g.pending)
      else if liveCands != spec.candidates || liveTail != tail || liveChosen != chosen then
        let need := min maxPerPlayer liveCands.size
        let policy : ObjectChoicePolicy :=
          if exactCount then .range need need false else .range 0 need true
        (g, .resolutionChoice q (.chooseObjects {
          spec with
          candidates := liveCands
          policy
          defaultPick := .first (if exactCount || phaseOutUnchosen then need else min 1 need)
          action := .eachPlayerChooseExile controller filter maxPerPlayer
            liveTail liveChosen cause destroyInstead ownControlOnly exactCount untilSourceLeaves sourceId? phaseOutUnchosen }))
      else (g, pending)
  | .eachExilesCardOrPermanent tail cardPred permPred chosenIds cause =>
    let liveTail := tail.filter fun pl => pl != p && g.stillInGame pl
    let liveChosen := chosenIds.filter fun cid =>
      (g.findObject? cid).any fun o =>
        o.isOnBattlefield || (match o.zone with | .hand q => g.stillInGame q | _ => false)
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).stepEachExilesCardOrPermanent liveTail cardPred permPred liveChosen cause
      (g, g.pending)
    else
      let envQ : EvalEnv := { controller := q }
      let handCands := (((g.findPlayer? q).map (·.hand)).getD #[]).filter fun hid =>
        !liveChosen.contains hid &&
          (g.findObject? hid).any fun o =>
            o.zone == .hand q && isDiscardableCard o && EvalExpr.evalObjectPred g envQ (.live o) cardPred
      let bfCands := ((g.permanentsOf q).filter fun o =>
        !liveChosen.contains o.id && EvalExpr.evalObjectPred g envQ (.live o) permPred).map (·.id)
      let liveCands := handCands ++ bfCands
      if liveCands.isEmpty then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).stepEachExilesCardOrPermanent liveTail cardPred permPred liveChosen cause
        (g, g.pending)
      else if liveCands != spec.candidates || liveTail != tail || liveChosen != chosenIds then
        (g, .resolutionChoice q (.chooseObjects {
          spec with
          candidates := liveCands
          action := .eachExilesCardOrPermanent liveTail cardPred permPred liveChosen cause }))
      else (g, pending)
  | .finishSearch dest after kind noneEligible shufflesLibrary libraryOwner? exileRest searchZones exileForCtrl? searcher? =>
    let searcher := searcher?.getD q
    let libOwner := libraryOwner?.getD searcher
    if p == searcher || p == libOwner || !g.stillInGame searcher || !g.stillInGame libOwner then
      let extra := if q == p then clearProp else #[]
      let dep? := if q == p || p == searcher then some p else none
      declineAndClearLocal g p q extra dep?
    else if q == p then
      let nextCtrl? :=
        if searchZones.contains .library && libOwner == searcher then
          g.searchControllerOverride? searcher
        else none
      let nextChooser := nextCtrl?.getD searcher
      let nextExile? :=
        if searchZones.contains .library && libOwner == searcher then
          g.exileFoundWhileSearchingController? searcher nextCtrl?
        else none
      let nextSearcher? : Option PlayerId := if nextCtrl?.isSome then some searcher else none
      let nextLibOwner? : Option PlayerId :=
        if nextCtrl?.isSome then some libOwner
        else if libOwner != searcher then some libOwner
        else none
      let liveIds := spec.candidates.filter (fun id => (g.findObject? id).isSome)
      let libEmpty := ((g.findPlayer? libOwner).map (·.library.isEmpty)).getD true
      let g := if clearProp.isEmpty then g else g.changes clearProp
      if liveIds.isEmpty && libEmpty then
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).finishLibrarySearch nextChooser #[] dest after kind
            (noneEligible := true) (shufflesLibrary := shufflesLibrary)
            (libraryOwner? := nextLibOwner?) (exileRest := exileRest)
            (searchZones := searchZones) (exileForController? := nextExile?)
            (searcher? := nextSearcher?)
        (g, g.pending)
      else
        let nextPolicy :=
          match spec.policy with
          | .range lo hi canDecline dn => .range (Nat.min lo liveIds.size) hi canDecline dn
          | other => other
        let nextSpec : ObjectChoiceSpec := {
          spec with
          candidates := liveIds
          policy := nextPolicy
          action := .finishSearch dest after kind (noneEligible || liveIds.isEmpty) shufflesLibrary
            nextLibOwner? exileRest searchZones nextExile? nextSearcher?
        }
        let msg :=
          if nextCtrl?.isSome then
            s!"{g.playerName nextChooser} controls {g.playerName searcher} while searching for {kind} (CR 800.4h)"
          else
            s!"{g.playerName searcher} searches for {kind} (CR 800.4h)"
        (g.logMsg msg, .resolutionChoice nextChooser (.chooseObjects nextSpec))
    else
      let liveIds := spec.candidates.filter (fun id => (g.findObject? id).isSome)
      let nextExile? :=
        if searchZones.contains .library && libOwner == searcher then
          g.exileFoundWhileSearchingController? searcher (if q != searcher then some q else none)
        else exileForCtrl?
      if liveIds != spec.candidates || nextExile? != exileForCtrl? then
        (g, .resolutionChoice q (.chooseObjects {
          spec with
          candidates := liveIds
          action := .finishSearch dest after kind (noneEligible || liveIds.isEmpty) shufflesLibrary
            libraryOwner? exileRest searchZones nextExile? searcher? }))
      else (g, pending)
  | .finishSearchOppHand searcher libOwner allFound shufflesLibrary after cause =>
    if p == searcher || p == libOwner || !g.stillInGame searcher || !g.stillInGame libOwner then
      let extra := if q == p then clearProp else #[]
      let dep? := if q == p || p == searcher then some p else none
      declineAndClearLocal g p q extra dep?
    else if q == p then
      let liveFound := allFound.filter fun id => (g.findObject? id).isSome
      let nextOpp? := g.firstLivingOpponent? searcher
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let toHandCount :=
        match spec.policy with
        | .range lo _ _ _ _ => lo
        | _ => 2
      match nextOpp? with
      | some nextOpp =>
        if liveFound.size ≤ toHandCount then
          let g := g.withFreshScope fun g =>
            (clearPendingLocal g).finishLibrarySearchOppHand nextOpp searcher libOwner
              liveFound liveFound shufflesLibrary after cause
          (g, g.pending)
        else
          let nextSpec : ObjectChoiceSpec := {
            spec with
            candidates := liveFound
            action := .finishSearchOppHand searcher libOwner liveFound shufflesLibrary after cause
          }
          (g.logMsg s!"{g.playerName nextOpp} chooses {toHandCount} revealed card(s) (CR 800.4h)",
           .resolutionChoice nextOpp (.chooseObjects nextSpec))
      | none =>
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).finishLibrarySearchOppHand searcher searcher libOwner
            liveFound liveFound shufflesLibrary after cause
        (g, g.pending)
    else
      (g, pending)
  | .chooseNextExplorer pool cause =>
    let livePool := pool.filter fun id =>
      (g.findObject? id).any fun o =>
        o.isOnBattlefield &&
          let c := (g.controllerOf o).getD o.owner
          c != p && g.stillInGame c
    if q == p then
      let g1 := clearPendingAndLocal g clearProp
      let g2 :=
        if livePool.isEmpty then g1
        else
          let fallbackCtrl :=
            (livePool[0]?.bind g1.findObject?).map (fun o => (g1.controllerOf o).getD o.owner) |>.getD p
          g1.pushTopInterpCont (.afterExploreLoop none livePool cause) fallbackCtrl
      (g2, .none)
    else
      let liveCands := spec.candidates.filter fun id =>
        (g.findObject? id).any fun o => o.isOnBattlefield && g.controlledBy o q
      if liveCands.size ≤ 1 then
        let g1 := clearPendingLocal g
        let g2 :=
          if livePool.isEmpty then g1
          else g1.pushTopInterpCont (.afterExploreLoop none livePool cause) q
        (g2, .none)
      else if liveCands != spec.candidates || livePool != pool then
        (g, .resolutionChoice q (.chooseObjects {
          spec with
          candidates := liveCands
          action := .chooseNextExplorer livePool cause }))
      else (g, pending)
  | .chooseRingBearer rem =>
    let liveRem := rem.filter fun pl => pl != p && g.stillInGame pl
    if q == p || !g.stillInGame q then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).stepTemptWithRingPlayers liveRem
      (g, g.pending)
    else
      let liveCands := (g.ringBearerChoices q).map (·.id)
      if liveCands.size ≤ 1 then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := g.withFreshScope fun g =>
          ((clearPendingLocal g).temptWithTheRing q liveCands[0]?).stepTemptWithRingPlayers liveRem
        (g, g.pending)
      else if liveCands != spec.candidates || liveRem != rem then
        (g, .resolutionChoice q (.chooseObjects {
          spec with
          candidates := liveCands
          action := .chooseRingBearer liveRem }))
      else (g, pending)
  | _ => (g, pending)

@[noinline] private def redirectChooseObjectsDefault (g : Game) (p q : PlayerId)
    (pending : Pending) (clearProp : Array EngineChange)
    (spec : ObjectChoiceSpec) : Game × Pending :=
  if spec.subjectPlayer? == some p then
    declineAndClearLocal g p q (if q == p then clearProp else #[]) (some p)
  else if q == p then
    let g :=
      match spec.policy with
      | .costPick .. => g.logMsg s!"{g.playerName p} declines (CR 800.4f)"
      | _ => g
    let extra :=
      match spec.action with
      | .toHand | .creaturesToBattlefield | .landsTappedGainLife _ | .putCounters .. =>
        #[.stashedCause none] ++ clearProp
      | _ => clearProp
    declineAndClearLocal g p q extra (some p)
  else
    let g := pruneCollectPlayersLocal g
    if spec.requiredLiveObject?.any (fun rid => !(g.findObject? rid).any (·.isOnBattlefield)) then
      declineAndClearLocal g p q #[] none
    else
      let liveIds := g.liveObjectCandidates q spec
      let autoMin :=
        match spec.policy with
        | .range _ mx false _ => if spec.autoResolveOnSingle then mx else 0
        | _ => if spec.autoResolveOnSingle then 1 else 0
      if spec.autoResolveOnSingle && liveIds.size ≤ autoMin && spec.action == .resumeInterp then
        let g := (clearPendingLocal g).deliverObjectsChoice liveIds
        (g, .none)
      else if liveIds.isEmpty && !spec.candidates.isEmpty then
        let extra : Array EngineChange :=
          match spec.action with
          | .toHand | .creaturesToBattlefield | .landsTappedGainLife _ | .putCounters .. =>
            #[.stashedCause none]
          | _ => #[]
        declineAndClearLocal g p q extra none
      else if liveIds != spec.candidates then
        (g, .resolutionChoice q (.chooseObjects { spec with candidates := liveIds }))
      else (g, pending)

@[noinline] private def redirectChooseObjectsAfterLeave (g : Game) (p q : PlayerId)
    (choice : ResolutionChoice) (pending : Pending) (abortedProp : Bool)
    (clearProp : Array EngineChange)
    (spec : ObjectChoiceSpec) : Game × Pending :=
  match spec.action with
  | .openingBeginExileHand remainingIds =>
    let liveCards := remainingIds.filter fun id =>
      (g.findObject? id).any fun o => g.stillInGame o.owner && o.zone == .hand o.owner
    if q == p then
      match liveCards[0]?.bind g.findObject? with
      | none => (clearPendingAndLocal g clearProp, .none)
      | some firstObj =>
        let nextOwner := firstObj.owner
        let nextChoice :=
          ResolutionChoice.chooseBool
            s!"may begin the game with {g.name firstObj} on the battlefield (accept), or decline"
            none 1 .decline (.beginOnBattlefield liveCards) none {}
        let g := (if clearProp.isEmpty then g else g.changes clearProp).logMsg
          s!"{g.playerName nextOwner} may begin the game with {g.name firstObj} on the battlefield"
        (g, .resolutionChoice nextOwner nextChoice)
    else if liveCards != remainingIds then
      (g, .resolutionChoice q (.chooseObjects { spec with action := .openingBeginExileHand liveCards }))
    else (g, pending)
  | .chooseAdditionalSacrifice .. | .chooseCasualtySacrifice ..
  | .chooseEscalateTap .. | .chooseEscalateDiscard .. | .chooseEmergeSacrifice .. | .chooseOfferingSacrifice ..
  | .chooseSpellCostObject .. | .choosePreUnattach ..
  | .extrapolatePick .. | .discardFromRevealedHand ..
  | .discardChain .. | .createTokenCopy .. =>
    redirectChooseObjectsSpecialA g p q choice pending abortedProp clearProp spec
  | .amassArmy .. | .keepDestroyRest | .attachEquipment ..
  | .sacrificeOne .. | .chooseBolsterTarget .. | .chooseParty ..
  | .eachPlayerMayPutCounters .. | .eachPlayerChooseExile .. | .eachExilesCardOrPermanent .. | .finishSearch ..
  | .attachFoundEquipmentToHost .. | .eachMayPutPermanentFromHand .. | .secretCouncilVotePermanent ..
  | .eachOpponentExilesGreatestPower .. | .eachPlayerReturnsFromGraveyard .. | .eachOpponentChoosesPermanent ..
  | .seventhDoctorChooseCard .. | .chooseLeftCreatureToCopy ..
  | .metaCrisisChooseFirst .. | .metaCrisisChooseSecond ..
  | .chooseNextExplorer .. | .chooseRingBearer .. =>
    redirectChooseObjectsSpecialB g p q pending clearProp spec
  | _ =>
    redirectChooseObjectsDefault g p q pending clearProp spec

@[noinline] private def redirectChooseOptionCore (g : Game) (p q : PlayerId)
    (pending : Pending) (clearProp : Array EngineChange)
    (kind : OptionChoiceKind) : Game × Pending :=
  match kind with
  | .mode target _ _ =>
    match target with
    | .stackTrigger objId minTotal maxTotal chosen =>
      if q == p then
        (clearPendingAndLocal g clearProp, .none)
      else
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).chainWork
            (.finishPostStep (.resumeTriggerModesAfterLeave q objId minTotal maxTotal chosen))
        (g, .none)
    | .stackTriggerUnused objId _ _ =>
      if q == p then
        (clearPendingAndLocal g clearProp, .none)
      else if !(g.findObject? objId).any (·.zone == .stack) then
        (clearPendingLocal g, .none)
      else (g, pending)
    | .interp isLib _ cardId? _ _ subjP? =>
      if subjP? == some p || q == p then
        declineAndClearLocal g p q (if q == p then clearProp else #[]) (some p)
      else if isLib && cardId?.any (fun id => !(g.findObject? id).any (·.isOnBattlefield)) then
        declineAndClearLocal (g.logMsg "The target is no longer legal") p q #[] none
      else if !isLib && g.topInterp?.any (interpTargetsAllIllegalLocal g) then
        declineAndClearLocal (g.logMsg "The target is no longer legal") p q #[] none
      else (g, pending)
    | .replaceDraw .. =>
      if q == p then (clearPendingAndLocal g clearProp, .none) else (g, pending)
    | .meldLibraryOrder permId .. =>
      if q == p then (clearPendingAndLocal g clearProp, .none)
      else if !(g.findObject? permId).any (·.isOnBattlefield) then (clearPendingLocal g, .none)
      else (g, pending)
  | .keyword objectId _ _ =>
    if q == p then declineAndClearLocal g p q clearProp (some p)
    else if !(g.findObject? objectId).any (·.isOnBattlefield) then
      declineAndClearLocal g p q #[] none
    else (g, pending)
  | .player players reqObj? prompt =>
    let players' := players.filter g.stillInGame
    if q == p then
      declineAndClearLocal g p q clearProp (some p)
    else if reqObj?.any (fun oid => !(g.findObject? oid).any (fun o => o.isOnBattlefield && g.isCreature o)) then
      declineAndClearLocal (g.logMsg "The target is no longer legal") p q #[] none
    else if players'.isEmpty then
      declineAndClearLocal g p q #[] none
    else if h1 : players'.size = 1 then
      let onlyPl := players'[0]'(by omega)
      let gClear := clearPendingLocal g
      match gClear.deliverStepOutcomeToInterp? { players := players', succeeded := true } with
      | some g' => (g', .none)
      | none =>
        match reqObj? with
        | some oid => (gClear.applyBlackGateUnblockable oid onlyPl, .none)
        | none => (gClear, .none)
    else if players' != players then
      (g, .resolutionChoice q (.chooseOption (.player players' reqObj? prompt)))
    else (g, pending)
  | .chooseTransformOpponent permId opponents =>
    let opps' := opponents.filter g.stillInGame
    if q == p then
      declineAndClearLocal g p q clearProp (some p)
    else if !(g.findObject? permId).any (·.isOnBattlefield) || opps'.isEmpty then
      declineAndClearLocal g p q #[] none
    else if h1 : opps'.size = 1 then
      let onlyOpp := opps'[0]'(by omega)
      let gClear := clearPendingLocal g
      let g' := (gClear.changeObject permId (.chosenPlayer (some onlyOpp))).logMsg
        s!"{gClear.playerName q} chooses {gClear.playerName onlyOpp}"
      (g', .none)
    else if opps' != opponents then
      (g, .resolutionChoice q (.chooseOption (.chooseTransformOpponent permId opps')))
    else (g, pending)
  | .counterKind tid _ remIds chosen .. =>
    if q == p then
      declineAndClearLocal g p q clearProp (some p)
    else
      let allIds := (chosen.map Prod.fst).push tid ++ remIds
      if !allIds.all (fun id => (g.findObject? id).isSome) then
        declineAndClearLocal g p q #[] none
      else (g, pending)
  | .counterModify targetId kinds mode =>
    if q == p then
      declineAndClearLocal g p q clearProp (some p)
    else
      match g.findObject? targetId with
      | none => declineAndClearLocal g p q #[] none
      | some o =>
        if !o.isOnBattlefield && o.zone != .exile then
          declineAndClearLocal g p q #[] none
        else
          let liveKinds :=
            match mode with
            | .removeCounters _ _ chosen _ =>
              kinds.filter fun k => o.status.counterCount k > (chosen.filter (· == k)).size
            | .putAnother _ =>
              kinds.filter fun k => o.status.counterCount k > 0
            | .putChoice _ =>
              kinds
            | .moveCountersTo destId kind _ _ _ _ _ _ _ =>
              if (g.findObject? destId).any (·.isOnBattlefield) && o.status.counterCount kind > 0 then
                kinds.filter (· == kind)
              else #[]
            | .moveOneAnyTo destId _ =>
              match (g.findObject? destId).filter (·.isOnBattlefield) with
              | some dst =>
                kinds.filter fun k => o.status.counterCount k > 0 && !g.cantPutCountersOn dst k 1
              | none => #[]
            | .putUpTo kind _ _ =>
              kinds.filter (· == kind)
          if liveKinds.isEmpty then
            declineAndClearLocal g p q #[] none
          else if liveKinds != kinds then
            (g, .resolutionChoice q (.chooseOption (.counterModify targetId liveKinds mode)))
          else (g, pending)
  | .attackTarget remaining optional cause =>
    if q == p then
      declineAndClearLocal g p q clearProp (some p)
    else
      let liveRem := remaining.filter fun oid =>
        (g.findObject? oid).any fun o =>
          o.isOnBattlefield && o.status.attacking && !(g.legalReselectAttackTargets o).isEmpty
      if liveRem.isEmpty then
        declineAndClearLocal g p q #[] none
      else if liveRem != remaining then
        (g, .resolutionChoice q (.chooseOption (.attackTarget liveRem optional cause)))
      else (g, pending)
  | .subtype .. | .cardType .. | .parity .. | .landOrNonland .. | .leftOrRight .. | .color .. =>
    if q == p then declineAndClearLocal g p q clearProp (some p) else (g, pending)
  | _ => (g, pending)

@[noinline] private def redirectChooseOptionAssistAndBid (g : Game) (p q : PlayerId)
    (pending : Pending) (abortedProp : Bool) (clearProp : Array EngineChange)
    (kind : OptionChoiceKind) (preLeave? : Option Game := none) : Game × Pending :=
  match kind with
  | .targetChooser candidates =>
    if abortedProp || q == p then (clearPendingAndLocal g clearProp, .none)
    else
      let cands' := candidates.filter g.stillInGame
      if h1 : cands'.size = 1 then
        let onlyP := cands'[0]'(by omega)
        let g := if g.proposedSpell.isSome then g.changeProposal (.chosenTargetChooser (some onlyP)) else g
        (g, .chooseTargets onlyP)
      else if cands'.isEmpty then
        (g, .chooseTargets q)
      else if cands' != candidates then
        (g, .resolutionChoice q (.chooseOption (.targetChooser cands')))
      else (g, pending)
  | .assistPlayer candidates =>
    if abortedProp || q == p then (clearPendingAndLocal g clearProp, .none)
    else
      let cands' := candidates.filter g.stillInGame
      if cands'.isEmpty then
        let g := clearPendingAndLocal g #[
          .proposal (.assistAnnounced true),
          .proposal (.assistedBy none),
          .proposal (.assistPaymentDone true)]
        let g := g.withFreshScope fun g =>
          g.chainWork (.finishPostStep (.resumeAssistPlayerAfterLeave q))
        (g, .none)
      else if cands' != candidates then (g, .resolutionChoice q (.chooseOption (.assistPlayer cands')))
      else (g, pending)
  | .assistManaWindow =>
    if abortedProp then (clearPendingAndLocal g clearProp, .none)
    else if q == p then
      let g := clearPendingAndLocal g #[
        .proposal (.assistAnnounced true),
        .proposal (.assistedBy none),
        .proposal (.assistPaymentDone true)]
      if let some prop := g.proposedSpell then
        if g.stillInGame prop.caster then
          (g, .activateManaAbilities prop.caster)
        else (g, .none)
      else (g, .none)
    else (g, pending)
  | .payBlockTax declarer assignments tax remTaxes restQueue =>
    if abortedProp || isPayBlockTaxInvalidatedByLeave preLeave? g p q declarer assignments remTaxes then
      -- Preserve the `.declareBlockers` proposal checkpoint so `PlayerLeave.lean` reverses it
      -- via `reverseToProposalCheckpoint?With` (CR 734.1) once the leave batch closes and then
      -- runs `redirectDeclareBlockersAfterLeave` (CR 509.1h / 509.3g / 800.4j).
      (clearPendingLocal g, .none)
    else
      let rest' := pruneRestQueueAfterLeave g p restQueue
      let g :=
        let bq' := pruneRestQueueAfterLeave g p g.blockersQueue
        if bq' != g.blockersQueue then g.change (.blockersQueue bq') else g
      if rest' != restQueue then
        (g, .resolutionChoice q (.chooseOption (.payBlockTax declarer assignments tax remTaxes rest')))
      else (g, pending)
  | .assistPay _ =>
    if abortedProp then (clearPendingAndLocal g clearProp, .none)
    else if q == p then
      -- CR 702.132a: the caster's CR 601.2g mana-ability window already closed
      -- before `assistPay` opened; the departing helper pays nothing, so
      -- continue straight into CR 601.2h caster payment without reopening 601.2g.
      let g := clearPendingAndLocal g #[
        .proposal (.assistAnnounced true),
        .proposal (.assistedBy none),
        .proposal (.assistPaymentDone true)]
      if let some prop := g.proposedSpell then
        if g.stillInGame prop.caster then
          let g := g.withFreshScope fun g =>
            g.chainWork (.finishPostStep (.resumeAssistPayAfterLeave prop.caster))
          (g, .none)
        else (g, .none)
      else (g, .none)
    else (g, pending)
  | .secretBid remaining bids controller trackAllExtremes =>
    let rem' := remaining.filter g.stillInGame
    let bids' := bids.filter (fun (bp, _) => g.stillInGame bp)
    if p == controller then
      declineAndClearLocal g p q (if q == p then clearProp else #[]) (some p)
    else if q == p then
      if let some nextBidder := rem'[0]? then
        (g, .resolutionChoice nextBidder (.chooseOption (.secretBid (rem'.extract 1 rem'.size) bids' controller trackAllExtremes)))
      else if bids'.isEmpty then
        declineAndClearLocal g p q clearProp (some p)
      else
        let maxBid := bids'.foldl (fun m (_, b) => max m b) 0
        let winners := (bids'.filter (fun (_, b) => b == maxBid)).map Prod.fst
        if trackAllExtremes then
          let minBid := bids'.foldl (fun m (_, b) => min m b) maxBid
          let nonLowest := (bids'.filter (fun (_, b) => b != minBid)).map Prod.fst
          let gClear := clearPendingAndLocal g clearProp
          match gClear.deliverStepOutcomeToInterp? {
            players := winners
            secondaryPlayers := nonLowest
            chosenNumber := Int.ofNat maxBid
            succeeded := true
          } with
          | some g' => (g', .none)
          | none => (gClear, .none)
        else if winners.size == 1 then
          let gClear := clearPendingAndLocal g clearProp
          match gClear.deliverStepOutcomeToInterp? { players := winners, chosenNumber := Int.ofNat maxBid, succeeded := true } with
          | some g' => (g', .none)
          | none => (gClear, .none)
        else
          (clearPendingAndLocal g clearProp, .resolutionChoice controller (.chooseOption (.secretBidWinner winners maxBid)))
    else if rem' != remaining || bids' != bids then
      (g, .resolutionChoice q (.chooseOption (.secretBid rem' bids' controller trackAllExtremes)))
    else (g, pending)
  | .secretBidWinner tied winningBid =>
    let tied' := tied.filter g.stillInGame
    if q == p then declineAndClearLocal g p q clearProp (some p)
    else if tied'.isEmpty then declineAndClearLocal g p q #[] none
    else if tied'.size == 1 then
      let gClear := clearPendingLocal g
      match gClear.deliverStepOutcomeToInterp? { players := tied', chosenNumber := Int.ofNat winningBid, succeeded := true } with
      | some g' => (g', .none)
      | none => (gClear, .none)
    else if tied' != tied then
      (g, .resolutionChoice q (.chooseOption (.secretBidWinner tied' winningBid)))
    else (g, pending)
  | _ => (g, pending)

@[noinline] private def redirectChooseOptionDemoAuraAndCost (g : Game) (p q : PlayerId)
    (pending : Pending) (abortedProp : Bool) (clearProp : Array EngineChange)
    (kind : OptionChoiceKind) : Game × Pending :=
  match kind with
  | .demonstrateOpponent spellId opponents =>
    let opps' := opponents.filter g.stillInGame
    if q == p then (clearPendingAndLocal g clearProp, .none)
    else if opps'.isEmpty || !(g.findObject? spellId).any (·.zone == .stack) then (clearPendingLocal g, .none)
    else if opps' != opponents then
      (g, .resolutionChoice q (.chooseOption (.demonstrateOpponent spellId opps')))
    else (g, pending)
  | .attachAuraToPlayer auraId opponents remainingAuras candidatePool =>
    let pool' := candidatePool.filter g.stillInGame
    let opps' := opponents.filter fun opp =>
      g.stillInGame opp &&
        (g.findObject? auraId).any (fun a => a.isOnBattlefield && g.auraObjCanEnchantPlayer opp a)
    if q == p then (clearPendingAndLocal g clearProp, .none)
    else if opps'.size ≤ 1 then
      let cause := some (g.resolvingOrRuleCause q)
      let gStart :=
        match opps'[0]?, g.findObject? auraId with
        | some onlyOpp, some aura =>
          if aura.isOnBattlefield then (clearPendingLocal g).attachAuraToPlayer aura onlyOpp (cause := cause)
          else clearPendingLocal g
        | _, _ => clearPendingLocal g
      let rec advance (g : Game) (i : Nat) : Game × Pending :=
        if h : i < remainingAuras.size then
          let nextId := remainingAuras[i]
          match g.findObject? nextId with
          | some nextAura =>
            if nextAura.isOnBattlefield then
              let legal := pool'.filter (fun opp => g.stillInGame opp && g.auraObjCanEnchantPlayer opp nextAura)
              if h1 : legal.size = 1 then
                advance (g.attachAuraToPlayer nextAura (legal[0]'(by omega)) (cause := cause)) (i + 1)
              else if legal.size > 1 then
                let rest := remainingAuras.extract (i + 1) remainingAuras.size
                (g.logMsg s!"{g.playerName q} chooses a player to attach {g.name nextAura} to",
                 .resolutionChoice q (.chooseOption (.attachAuraToPlayer nextId legal rest pool')))
              else advance g (i + 1)
            else advance g (i + 1)
          | none => advance g (i + 1)
        else (g, .none)
      advance gStart 0
    else if opps' != opponents || pool' != candidatePool then
      (g, .resolutionChoice q (.chooseOption (.attachAuraToPlayer auraId opps' remainingAuras pool')))
    else (g, pending)
  | .flashbackCost _ | .harmonizeCost _ | .sneakCost _ | .staticAltCost _ | .graveyardCastPermission _ | .optionalBehold _
  | .optionalBlight _ | .optionalCollectEvidence _ | .optionalWaterbend _ | .optionalChooseTypeBehold _ | .entwine _ | .offspring _ _ _ | .buyback _ =>
    if abortedProp || q == p then (clearPendingAndLocal g clearProp, .none) else (g, pending)
  | .endure _ _ _ _ =>
    if q == p then declineAndClearLocal g p q clearProp (some p) else (g, pending)
  | .distributeCounters kind rem cands assigned cause =>
    if q == p then declineAndClearLocal g p q clearProp (some p)
    else
      let liveCands := cands.filter fun oid => (g.findObject? oid).any (·.isOnBattlefield)
      if liveCands.isEmpty then declineAndClearLocal g p q #[] none
      else if liveCands != cands then
        (g, .resolutionChoice q (.chooseOption (.distributeCounters kind rem liveCands assigned cause)))
      else (g, pending)
  | .divideDamageAtResolution srcId srcSnap? rem cands assigned cause =>
    if q == p then declineAndClearLocal g p q clearProp (some p)
    else
      let liveCands := cands.filter fun oid => (g.findObject? oid).any (·.isOnBattlefield)
      if liveCands.isEmpty then declineAndClearLocal g p q #[] none
      else if liveCands != cands then
        (g, .resolutionChoice q (.chooseOption (.divideDamageAtResolution srcId srcSnap? rem liveCands assigned cause)))
      else (g, pending)
  | .damageRecipient cands srcId? srcSnap? amt cause prompt =>
    if q == p then declineAndClearLocal g p q clearProp (some p)
    else
      let liveCands := cands.filter fun
        | .player pid => pid != p && g.stillInGame pid
        | .permanent oid => (g.findObject? oid).any (·.isOnBattlefield)
        | .card _ => false
      if liveCands.isEmpty then declineAndClearLocal g p q #[] none
      else if liveCands != cands then
        (g, .resolutionChoice q (.chooseOption (.damageRecipient liveCands srcId? srcSnap? amt cause prompt)))
      else (g, pending)
  | .miracleReveal _ _ =>
    if q == p then (clearPendingAndLocal g clearProp, .none) else (g, pending)
  | .payLifeAmount _ _ | .payPlayerCounters .. | .payManaX _ _ _ _ | .collectEvidenceX _ _ | .numberRange _ _ _ | .chooseNamedCopyCard _ _ | .cardName .. =>
    if q == p then declineAndClearLocal g p q clearProp (some p) else (g, pending)
  | .tapOrUntap objectIds cause prompt =>
    if q == p then
      declineAndClearLocal g p q clearProp (some p)
    else
      let liveIds := objectIds.filter fun oid => (g.findObject? oid).any (·.isOnBattlefield)
      if liveIds.isEmpty then
        declineAndClearLocal g p q #[] none
      else if liveIds != objectIds then
        (g, .resolutionChoice q (.chooseOption (.tapOrUntap liveIds cause prompt)))
      else (g, pending)
  | .searchHandOrGraveyard cardIds libOwner shufflesLibrary after cause =>
    if q == p then
      let (g, _) := declineAndClearLocal g p q clearProp (some p)
      if shufflesLibrary && libOwner != p && g.stillInGame libOwner then
        let g := g.withFreshScope fun g => g.shuffleThen libOwner .none
        (g, g.pending)
      else (g, .none)
    else if libOwner == p || !g.stillInGame libOwner then
      declineAndClearLocal g p q #[] none
    else
      let liveCards := cardIds.filter fun id => (g.findObject? id).isSome
      if liveCards.isEmpty then
        let (g, _) := declineAndClearLocal g p q #[] none
        if shufflesLibrary then
          let g := g.withFreshScope fun g => g.shuffleThen libOwner (searchAfter q after)
          (g, g.pending)
        else (g, .none)
      else if liveCards != cardIds then
        (g, .resolutionChoice q (.chooseOption (.searchHandOrGraveyard liveCards libOwner shufflesLibrary after cause)))
      else (g, pending)
  | .searchHandOrBattlefield cardIds tapped libOwner shufflesLibrary after cause =>
    if q == p then
      let (g, _) := declineAndClearLocal g p q clearProp (some p)
      if shufflesLibrary && libOwner != p && g.stillInGame libOwner then
        let g := g.withFreshScope fun g => g.shuffleThen libOwner .none
        (g, g.pending)
      else (g, .none)
    else if libOwner == p || !g.stillInGame libOwner then
      declineAndClearLocal g p q #[] none
    else
      let liveCards := cardIds.filter fun id => (g.findObject? id).isSome
      if liveCards.isEmpty then
        let (g, _) := declineAndClearLocal g p q #[] none
        if shufflesLibrary then
          let g := g.withFreshScope fun g => g.shuffleThen libOwner (searchAfter q after)
          (g, g.pending)
        else (g, .none)
      else if liveCards != cardIds then
        (g, .resolutionChoice q (.chooseOption (.searchHandOrBattlefield liveCards tapped libOwner shufflesLibrary after cause)))
      else (g, pending)
  | .eachMayDiscardHandAndDraw drawCount rem choseYes cause shuffleGy =>
    let livingRem := rem.filter g.stillInGame
    let livingYes := choseYes.filter g.stillInGame
    if q == p then
      match livingRem[0]? with
      | some nextP =>
        (g, .resolutionChoice nextP (.chooseOption (.eachMayDiscardHandAndDraw drawCount (livingRem.extract 1 livingRem.size) livingYes cause shuffleGy)))
      | none => (clearPendingAndLocal g clearProp, .none)
    else if livingRem != rem || livingYes != choseYes then
      (g, .resolutionChoice q (.chooseOption (.eachMayDiscardHandAndDraw drawCount livingRem livingYes cause shuffleGy)))
    else (g, pending)
  | .drawUpTo maxCards rem cause prompt =>
    let livingRem := rem.filter g.stillInGame
    if q == p then
      match livingRem[0]? with
      | some nextP =>
        (g, .resolutionChoice nextP (.chooseOption (.drawUpTo maxCards (livingRem.extract 1 livingRem.size) cause prompt)))
      | none => (clearPendingAndLocal g clearProp, .none)
    else if livingRem != rem then
      (g, .resolutionChoice q (.chooseOption (.drawUpTo maxCards livingRem cause prompt)))
    else (g, pending)
  | .removeCountersAmong options chosen cause maxCount? =>
    if q == p then declineAndClearLocal g p q clearProp (some p)
    else
      let liveOpts := options.filter fun (oid, k) =>
        let haveCnt := (g.findObject? oid).filter (·.isOnBattlefield) |>.map (·.status.counterCount k) |>.getD 0
        let usedCnt := (chosen.filter fun (o', k') => o' == oid && k' == k).size
        haveCnt > usedCnt
      if liveOpts.isEmpty then declineAndClearLocal g p q #[] none
      else if liveOpts != options then
        (g, .resolutionChoice q (.chooseOption (.removeCountersAmong liveOpts chosen cause maxCount?)))
      else (g, pending)
  | .clashOpponent actor opponents cause =>
    let opps' := opponents.filter g.stillInGame
    if q == p || !g.stillInGame actor || opps'.isEmpty then
      declineAndClearLocal g p q clearProp (some p)
    else if opps' != opponents then
      (g, .resolutionChoice q (.chooseOption (.clashOpponent actor opps' cause)))
    else (g, pending)
  | .fatesealOpponent actor opponents amount =>
    let opps' := opponents.filter fun o => o != p && g.stillInGame o
    if q == p || !g.stillInGame actor || opps'.isEmpty then
      declineAndClearLocal g p q clearProp (some p)
    else if opps' != opponents then
      (g, .resolutionChoice q (.chooseOption (.fatesealOpponent actor opps' amount)))
    else (g, pending)
  | .clashPlacement remaining chosenBottom actor actorWon cause winner? =>
    let rest := remaining.filter fun (pl, cid) =>
      pl != p && g.stillInGame pl && (g.findObject? cid).any (·.zone == .library pl)
    let chosenBottom' := chosenBottom.filter fun (pl, cid) =>
      pl != p && g.stillInGame pl && (g.findObject? cid).any (·.zone == .library pl)
    if q == p then
      match rest[0]? with
      | some (nextP, _) =>
        (g, .resolutionChoice nextP (.chooseOption (.clashPlacement rest chosenBottom' actor actorWon cause winner?)))
      | none =>
        let gMoved :=
          if chosenBottom'.isEmpty then g
          else
            g.withBatch (some cause) fun gB =>
              chosenBottom'.foldl (fun acc (ownerP, cid) =>
                if (acc.findObject? cid).any (·.zone == .library ownerP) then
                  (acc.move cid (.library ownerP) none (libraryPosition := some .bottom) (cause := some cause)).1
                else acc) gB
        let gMoved :=
          match winner?.orElse (fun _ => if actorWon then some actor else none) with
          | some w =>
            if w != p && gMoved.stillInGame w then
              gMoved.record (GameEvent.wonClash gMoved.turnNumber w (cause := some cause))
            else gMoved
          | none => gMoved
        let g1 := (gMoved.deliverStepOutcomeToInterp? { clashWon := actorWon, succeeded := actorWon }).getD gMoved
        (clearPendingAndLocal g1 clearProp, .none)
    else if rest != remaining || chosenBottom' != chosenBottom then
      (g, .resolutionChoice q (.chooseOption (.clashPlacement rest chosenBottom' actor actorWon cause winner?)))
    else (g, pending)
  | .muldrothaType .. | .auguryType .. | .emergeCost .. | .spliceCards .. | .freerunningCost .. | .surgeCost .. | .prowlCost .. | .plotCost .. =>
    if q == p || abortedProp then
      (clearPendingAndLocal g clearProp, .none)
    else (g, pending)
  | .redistributeLife tgtP avail remTgts _ _ =>
    if q == p || tgtP == p || remTgts.contains p || avail.any (·.1 == p) then
      (clearPendingAndLocal g clearProp, .none)
    else (g, pending)
  | .madnessCost cardId _ owner cause =>
    if q == p then
      let g1 :=
        match g.findObject? cardId with
        | some o =>
          if o.zone == .exile && g.stillInGame owner then
            (g.move cardId (.graveyard owner) none (cause := some cause)).1
          else g
        | none => g
      (clearPendingAndLocal g1 clearProp, .none)
    else (g, pending)
  | .siegeProtector battleId opps cause =>
    let liveOpps := opps.filter g.stillInGame
    if q == p || liveOpps.isEmpty then
      (clearPendingAndLocal g clearProp, .none)
    else if liveOpps != opps then
      (g, .resolutionChoice q (.chooseOption (.siegeProtector battleId liveOpps cause)))
    else (g, pending)
  | .mutateCost .. | .equipFreeAlt .. =>
    if q == p || abortedProp then
      (clearPendingAndLocal g clearProp, .none)
    else (g, pending)
  | .mutateOverOrUnder spellId targetId =>
    if q == p || !(g.findObject? spellId).any (·.zone == .stack) ||
        !(g.findObject? targetId).any (·.isOnBattlefield) then
      (clearPendingAndLocal g clearProp, .none)
    else (g, pending)
  | .secretChooseOpponent sourceId chooser opponents cause =>
    let opps' := opponents.filter fun o => o != p && g.stillInGame o
    if q == p || chooser == p || opps'.isEmpty then
      (clearPendingAndLocal g clearProp, .none)
    else if opps' != opponents then
      (g, .resolutionChoice q (.chooseOption (.secretChooseOpponent sourceId chooser opps' cause)))
    else (g, pending)
  | .secretCouncilVoteOtherPlayer ctrl srcId? dOpp dYou rem votes cause isOptional =>
    let rem' := rem.filter fun (o, _) => o != p && g.stillInGame o
    if ctrl == p || !g.stillInGame ctrl then
      (clearPendingAndLocal g clearProp, .none)
    else if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).stepSecretCouncilVoteOtherPlayer ctrl srcId? dOpp dYou rem' votes cause
      (g, g.pending)
    else
      let qOthers := (g.apnapOrder.filter g.stillInGame).filter (· != q)
      if (!isOptional && qOthers.size ≤ 1) || qOthers.isEmpty then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).stepSecretCouncilVoteOtherPlayer ctrl srcId? dOpp dYou (#[(q, isOptional)] ++ rem') votes cause
        (g, g.pending)
      else if rem' != rem then
        (g, .resolutionChoice q (.chooseOption (.secretCouncilVoteOtherPlayer ctrl srcId? dOpp dYou rem' votes cause isOptional)))
      else (g, pending)
  | .secretCouncilVotePlayer ctrl rem votes cause isOptional =>
    let rem' := rem.filter fun (o, _) => o != p && g.stillInGame o
    if ctrl == p || !g.stillInGame ctrl then
      (clearPendingAndLocal g clearProp, .none)
    else if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).stepSecretCouncilVotePlayer ctrl rem' votes cause
      (g, g.pending)
    else
      let living := g.apnapOrder.filter g.stillInGame
      if (!isOptional && living.size ≤ 1) || living.isEmpty then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).stepSecretCouncilVotePlayer ctrl (#[(q, isOptional)] ++ rem') votes cause
        (g, g.pending)
      else if rem' != rem then
        (g, .resolutionChoice q (.chooseOption (.secretCouncilVotePlayer ctrl rem' votes cause isOptional)))
      else (g, pending)
  | .seventhDoctorGuess ctrl _ cause =>
    if ctrl == p || !g.stillInGame ctrl then declineAndClearLocal g p q clearProp none
    else if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        let (g1, _) := (clearPendingLocal g).createToken ctrl clueToken (cause := some cause)
        let g1 := (g1.record (GameEvent.investigated g1.turnNumber ctrl (cause := cause)))
          |>.logMsg s!"{g1.playerName ctrl} investigates"
        (g1.deliverStepOutcomeToInterp? { createdCount := 1, succeeded := true }).getD g1
      (g, g.pending)
    else (g, pending)
  | .toymakerChooseNumber srcId? avail opps cause =>
    if q == p then declineAndClearLocal g p q clearProp none
    else
      let opps' := opps.filter fun o => o != p && g.stillInGame o
      if opps' != opps then
        (g, .resolutionChoice q (.chooseOption (.toymakerChooseNumber srcId? avail opps' cause)))
      else (g, pending)
  | .toymakerChooseOpponent ctrl srcId? chosenNum opps cause =>
    if q == p || ctrl == p then declineAndClearLocal g p q clearProp none
    else
      let opps' := opps.filter fun o => o != p && g.stillInGame o
      match opps'.toList with
      | [] => declineAndClearLocal g p q clearProp none
      | [opp] =>
        (g, .resolutionChoice opp (.chooseOption (.toymakerOppGuess ctrl srcId? chosenNum cause)))
      | _ =>
        if opps' != opps then
          (g, .resolutionChoice q (.chooseOption (.toymakerChooseOpponent ctrl srcId? chosenNum opps' cause)))
        else (g, pending)
  | .toymakerOppGuess ctrl _ _ _ =>
    if q == p || ctrl == p then declineAndClearLocal g p q clearProp none
    else (g, pending)
  | .chooseNamedAnchor opts rem cause =>
    let rem' := rem.filter fun o => o != p && g.stillInGame o
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        let (g1, out?) := (clearPendingLocal g).stepChooseNamedAnchor opts rem' cause
        match out? with
        | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
        | none => g1
      (g, g.pending)
    else if rem' != rem then
      (g, .resolutionChoice q (.chooseOption (.chooseNamedAnchor opts rem' cause)))
    else (g, pending)
  | .susanPlaneswalkOrder top0 top1 _ _ _ =>
    if q == p || !(g.findObject? top0).any (·.zone == .command) ||
        !(g.findObject? top1).any (·.zone == .command) then
      (clearPendingAndLocal g clearProp, .none)
    else (g, pending)
  | .ignorePlanarDieRoll .. =>
    if q == p then (clearPendingAndLocal g clearProp, .none)
    else (g, pending)
  | .thePitTokenChoice ctrl tokA tokB cur rem choices cause =>
    let rem' := rem.filter fun o => o != p && g.stillInGame o
    let choices' := choices.filter fun (pl, _) => pl != p && g.stillInGame pl
    if q == p || cur == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      match rem'[0]? with
      | some nxt =>
        let rest := rem'.extract 1 rem'.size
        (g, .resolutionChoice nxt (.chooseOption (.thePitTokenChoice ctrl tokA tokB nxt rest choices' cause)))
      | none =>
        let cardA? := g.resolveTokenPrinted? tokA (controller := ctrl)
        let cardB? := g.resolveTokenPrinted? tokB (controller := ctrl)
        let g1 := g.withBatch (some cause) fun gB =>
          choices'.foldl (fun acc (pl, isA) =>
            if !acc.stillInGame pl then acc
            else
              match if isA then cardA? else cardB? with
              | some tc => (acc.createToken pl tc (cause := some cause)).1
              | none => acc) gB
        let g2 := (clearPendingLocal g1).withFreshScope fun g =>
          (g.deliverStepOutcomeToInterp? { createdCount := choices'.size, succeeded := !choices'.isEmpty }).getD g
        (g2, g2.pending)
    else if rem' != rem || choices' != choices then
      (g, .resolutionChoice q (.chooseOption (.thePitTokenChoice ctrl tokA tokB cur rem' choices' cause)))
    else (g, pending)
  | .secretBinaryChoiceDamage ctrl srcId? oA oB dA dB dM rem choices cause =>
    let rem' := rem.filter fun o => o != p && g.stillInGame o
    let choices' := choices.filter fun (opp, _) => opp != p && g.stillInGame opp
    if ctrl == p || !g.stillInGame ctrl then
      (clearPendingAndLocal g clearProp, .none)
    else if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).stepSecretBinaryChoiceDamage ctrl srcId? oA oB dA dB dM rem' choices' cause
      (g, g.pending)
    else if rem' != rem || choices' != choices then
      (g, .resolutionChoice q (.chooseOption (.secretBinaryChoiceDamage ctrl srcId? oA oB dA dB dM rem' choices' cause)))
    else (g, pending)
  | .extraSurveil player _ _ _ =>
    if q == p || player == p then (clearPendingAndLocal g clearProp, .none)
    else (g, pending)
  | .gollumChooseKind owner opps =>
    if q == p || owner == p then declineAndClearLocal g p q clearProp none
    else
      let opps' := opps.filter (· != p)
      if opps'.isEmpty then declineAndClearLocal g p q clearProp none
      else if opps' != opps then
        (g, .resolutionChoice q (.chooseOption (.gollumChooseKind owner opps')))
      else (g, pending)
  | .gollumChooseOpponent owner chosenIsLand opps =>
    if q == p || owner == p then declineAndClearLocal g p q clearProp none
    else
      let opps' := opps.filter (fun o => o != p && g.stillInGame o)
      match opps'.toList with
      | [] => declineAndClearLocal g p q clearProp none
      | [opp] =>
        (g, .resolutionChoice opp (.chooseOption (.gollumOppGuess owner chosenIsLand)))
      | _ =>
        if opps' != opps then
          (g, .resolutionChoice q (.chooseOption (.gollumChooseOpponent owner chosenIsLand opps')))
        else (g, pending)
  | .gollumOppGuess owner _ =>
    if q == p || owner == p then declineAndClearLocal g p q clearProp none
    else (g, pending)
  | _ => (g, pending)

@[noinline] private def redirectChooseOptionAfterLeave (g : Game) (p q : PlayerId)
    (pending : Pending) (abortedProp : Bool) (clearProp : Array EngineChange)
    (kind : OptionChoiceKind) (preLeave? : Option Game := none) : Game × Pending :=
  match kind with
  | .mode .. | .keyword .. | .player .. | .chooseTransformOpponent .. | .counterKind ..
  | .counterModify .. | .attackTarget .. | .subtype .. | .cardType .. | .parity .. | .landOrNonland .. | .leftOrRight .. | .color .. =>
    redirectChooseOptionCore g p q pending clearProp kind
  | .targetChooser .. | .assistPlayer .. | .assistManaWindow | .payBlockTax .. | .assistPay ..
  | .secretBid .. | .secretBidWinner .. =>
    redirectChooseOptionAssistAndBid g p q pending abortedProp clearProp kind preLeave?
  | .demonstrateOpponent .. | .attachAuraToPlayer .. | .flashbackCost .. | .harmonizeCost .. | .sneakCost .. | .warpCost .. | .staticAltCost .. | .blitzCost .. | .dashCost .. | .moreThanMeetsTheEyeCost .. | .spectacleCost .. | .freerunningCost .. | .surgeCost .. | .prowlCost .. | .plotCost ..
  | .graveyardCastPermission .. | .optionalBehold .. | .optionalBlight .. | .optionalCollectEvidence ..
  | .optionalWaterbend .. | .distributeCounters .. | .divideDamageAtResolution .. | .damageRecipient ..
  | .optionalChooseTypeBehold .. | .entwine .. | .offspring .. | .buyback .. | .miracleReveal ..
  | .payLifeAmount .. | .payPlayerCounters .. | .payManaX .. | .collectEvidenceX .. | .numberRange .. | .chooseNamedCopyCard .. | .cardName .. | .drawUpTo ..
  | .tapOrUntap .. | .searchHandOrGraveyard .. | .searchHandOrBattlefield ..
  | .eachMayDiscardHandAndDraw ..
  | .removeCountersAmong .. | .clashOpponent .. | .fatesealOpponent .. | .clashPlacement ..
  | .muldrothaType .. | .auguryType .. | .redistributeLife .. | .endure ..
  | .emergeCost .. | .madnessCost .. | .spliceCards .. | .siegeProtector ..
  | .mutateCost .. | .mutateOverOrUnder ..
  | .secretChooseOpponent .. | .secretCouncilVoteOtherPlayer .. | .secretCouncilVotePlayer ..
  | .seventhDoctorGuess .. | .toymakerChooseNumber .. | .toymakerChooseOpponent .. | .toymakerOppGuess ..
  | .chooseNamedAnchor .. | .susanPlaneswalkOrder ..
  | .ignorePlanarDieRoll .. | .thePitTokenChoice ..
  | .secretBinaryChoiceDamage .. | .extraSurveil .. | .chooseCommanderColor ..
  | .gollumChooseKind .. | .gollumChooseOpponent .. | .gollumOppGuess .. | .equipFreeAlt .. =>
    redirectChooseOptionDemoAuraAndCost g p q pending abortedProp clearProp kind

@[noinline] private def redirectCastDuringResolutionAfterLeave (g : Game) (p q : PlayerId)
    (pending : Pending) (clearProp : Array EngineChange) (spec : ResolutionCastSpec) :
    Game × Pending :=
  if q == p then
    match spec.cleanup with
    | .multiExile _ =>
      let g := if spec.ceaseCopiesOnFinish then g.ceaseExiledCopies spec.eligible else g
      declineAndClearLocal g p q (#[.pendingMayCastFromExile none] ++ clearProp) (some p)
    | .multiFreeCopies .. =>
      let g := g.ceaseExiledCopies spec.eligible
      declineAndClearLocal g p q (#[.pendingFreeCopies none] ++ clearProp) (some p)
    | .ceaseCopy =>
      let g := g.ceaseExiledCopies spec.eligible (logEach := true)
      declineAndClearLocal g p q clearProp (some p)
    | .bottomExiledRandom owner others =>
      let g := clearPendingAndLocal g clearProp
      let g := g.deliverInterpDecline (some p)
      if owner != p && g.stillInGame owner then
        let live := (others ++ spec.eligible).filter fun id => (g.findObject? id).any (·.zone == .exile)
        if live.isEmpty then (g, .none)
        else
          let log := s!"{g.playerName owner} puts the exiled cards on the bottom of their library in a random order"
          let (g, cause) : Game × Option EventCause :=
            match spec.eligible[0]?.bind g.lastMoveCauseOf? with
            | some c => (g, some c)
            | none =>
              match g.currentResolvingContext? with
              | some (src, ctrl) =>
                let (g, c) := g.allocDelayedCause ctrl src
                (g, some c)
              | none => (g, none)
          if g.pending == .none && live.size > 1 then
            (g.logMsg log, .resolveRandom (.orderInto live (.library owner) cause))
          else
            let g := g.withFreshScope fun g =>
              g.requestOrderInto live (.library owner) log (cause := cause)
            (g, g.pending)
      else (g, .none)
    | _ =>
      let g := if spec.ceaseCopiesOnFinish then g.ceaseExiledCopies spec.eligible else g
      declineAndClearLocal g p q clearProp (some p)
  else
    match spec.cleanup with
    | .bottomExiledRandom owner others =>
      if p == owner then
        declineAndClearLocal g p q #[] none
      else
        let liveElig := spec.eligible.filter fun id => (g.findObject? id).any (·.zone == .exile)
        let liveOthers := others.filter fun id => (g.findObject? id).any (·.zone == .exile)
        if liveElig.isEmpty then
          let g := g.withFreshScope fun g =>
            let cause := spec.eligible[0]?.bind g.lastMoveCauseOf?
            let g := (clearPendingLocal g).deliverInterpDecline none
            if liveOthers.isEmpty then g
            else
              g.requestOrderInto liveOthers (.library owner)
                s!"{g.playerName owner} puts the exiled cards on the bottom of their library in a random order"
                (cause := cause)
          (g, g.pending)
        else if liveElig != spec.eligible || liveOthers != others then
          (g, .resolutionChoice q (.castDuringResolution {
            spec with
              eligible := liveElig
              allowedFaces := spec.allowedFaces.map (·.filter fun (oid, _) => liveElig.contains oid)
              cleanup := .bottomExiledRandom owner liveOthers }))
        else (g, pending)
    | .multiFreeCopies budget castsLeft =>
      let alive := spec.eligible.filter fun id => (g.findObject? id).any (·.zone == .exile)
      let castable := alive.filter fun id =>
        (g.findObject? id).any fun o => g.hasCastableFaceWithinBudget o budget (some spec)
      if castable.isEmpty || castsLeft == 0 then
        let g := g.ceaseExiledCopies alive
        declineAndClearLocal g p q #[.pendingFreeCopies none] none
      else if alive != spec.eligible then
        (g, .resolutionChoice q (.castDuringResolution (nextFreeCopiesSpec (some spec) alive budget castsLeft)))
      else (g, pending)
    | .multiExile castsLeft =>
      let liveIds := g.filterLiveResolutionCastIds spec
      if liveIds.isEmpty || castsLeft == 0 then
        let g := if spec.ceaseCopiesOnFinish then g.ceaseExiledCopies spec.eligible else g
        declineAndClearLocal g p q #[.pendingMayCastFromExile none] none
      else if liveIds != spec.eligible then
        (g, .resolutionChoice q (.castDuringResolution (nextMultiExileSpec (some spec) liveIds castsLeft)))
      else (g, pending)
    | .ceaseCopy =>
      let liveIds := spec.eligible.filter fun id =>
        (g.findObject? id).any fun o =>
          o.zone != .stack && o.zone != .battlefield && (o.zone == .exile || o.isCopy)
      if liveIds.isEmpty then declineAndClearLocal g p q #[] none
      else if liveIds != spec.eligible then
        (g, .resolutionChoice q (.castDuringResolution {
          spec with
            eligible := liveIds
            allowedFaces := spec.allowedFaces.map (·.filter fun (oid, _) => liveIds.contains oid) }))
      else (g, pending)
    | .bottomLookedRandom _ | .none | .investigateOnDecline .. =>
      let liveIds := spec.eligible.filter fun id =>
        match spec.filter with
        | .fromExileNonland =>
          (g.findObject? id).any fun o =>
            o.zone == .exile && !o.printed.isToken && (!g.isLand o || spec.landsAllowed)
        | .fromLibrary owner =>
          (g.findObject? id).any (·.zone == .library owner)
        | _ => (g.findObject? id).isSome
      if liveIds.isEmpty then
        let g := if spec.ceaseCopiesOnFinish then g.ceaseExiledCopies spec.eligible else g
        declineAndClearLocal g p q #[] none
      else if liveIds != spec.eligible then
        (g, .resolutionChoice q (.castDuringResolution {
          spec with
            eligible := liveIds
            allowedFaces := spec.allowedFaces.map (·.filter fun (oid, _) => liveIds.contains oid) }))
      else (g, pending)

@[noinline] private def redirectEnteringAttackTargetAfterLeave (g : Game) (p q : PlayerId)
    (pending : Pending) (clearProp : Array EngineChange)
    (remaining : Array EnteringAttackItem)
    (chosen : Array (EnteringAttackItem × Option AttackTarget))
    (cause : Option EventCause) : Game × Pending :=
  let stagedClean := g.stagedAttackTokenBatches.filter (fun b => g.stillInGame b.controller)
  let g :=
    if stagedClean != g.stagedAttackTokenBatches then
      g.change (.stagedAttackTokenBatches stagedClean)
    else g
  let chosenClean := chosen.filterMap fun (item, tgt?) =>
    match sanitizeEnteringAttackItem g item with
    | none => none
    | some item' =>
      let validTgt? := tgt?.filter (fun t => (filterLivingAttackTargets g item'.controller #[t]).size == 1)
      some (item', validTgt?.orElse (fun _ => item'.options[0]?))
  if q != p then
    let remClean := remaining.filterMap (sanitizeEnteringAttackItem g)
    let (restAfter, chosen') := advanceFixedEnteringAttackItems remClean chosenClean
    match restAfter[0]? with
    | none =>
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).chainWork (.commitEnteringAttackItems chosen' cause true)
      (g, .none)
    | some nextItem =>
      if restAfter != remaining || chosen' != chosen then
        let nextCtrl := nextItem.controller
        (g, .resolutionChoice nextCtrl (.chooseEnteringAttackTarget restAfter chosen' cause))
      else (g, pending)
  else
    let remTail := (remaining.extract 1 remaining.size).filterMap (sanitizeEnteringAttackItem g)
    let (restAfter, chosen') := advanceFixedEnteringAttackItems remTail chosenClean
    let g := if clearProp.isEmpty then g else g.changes clearProp
    match restAfter[0]? with
    | some nextItem =>
      let nextCtrl := nextItem.controller
      let nextNm := g.enteringAttackItemName nextItem
      (g.logMsg s!"{g.playerName nextCtrl} chooses what {nextNm} enters attacking",
       .resolutionChoice nextCtrl (.chooseEnteringAttackTarget restAfter chosen' cause))
    | none =>
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).chainWork (.commitEnteringAttackItems chosen' cause true)
      (g, .none)

/-- Redirect one of the eight declarative `ResolutionChoice` primitives after `p` leaves
the game (CR 800.4f–h). -/
@[noinline] private def redirectResolutionChoiceAfterLeave (g : Game) (p q : PlayerId)
    (choice : ResolutionChoice) (pending : Pending) (abortedProp : Bool)
    (clearProp : Array EngineChange) (preLeave? : Option Game := none) : Game × Pending :=
  match choice with
  | .chooseBool prompt cost? maxTimes defaultAns kind sourceId guard =>
    redirectChooseBoolAfterLeave g p q choice pending abortedProp clearProp prompt cost? maxTimes defaultAns kind sourceId guard
  | .chooseObjects spec =>
    redirectChooseObjectsAfterLeave g p q choice pending abortedProp clearProp spec
  | .orderObjects ids dest prompt onTop copyOrder? =>
    if q == p then
      declineAndClearLocal g p q (#[.stashedCause none] ++ clearProp) (some p)
    else
      let liveIds := ids.filter fun id =>
        if copyOrder?.isSome then (g.findObject? id).any (·.isOnBattlefield)
        else if onTop then (g.findObject? id).any (·.zone == dest)
        else (g.findObject? id).isSome
      if liveIds.size ≤ 1 then
        let g := g.withFreshScope fun g =>
          let cause := g.stashedCause.orElse (fun _ => liveIds[0]?.bind g.lastMoveCauseOf?)
          let g := g.changes #[.stashedCause none]
          let g := (clearPendingLocal g).deliverInterpDecline none
          match copyOrder? with
          | some cspec =>
            if liveIds.isEmpty then g
            else
              let spell? :=
                (g.findObject? cspec.spellId).orElse fun _ =>
                  (g.lastKnownBefore? cspec.spellId).map Game.damageSourceObjectFromLki
              match spell? with
              | some spell =>
                g.pushOrderedCopyTargets spell cspec.copier liveIds cspec.nonlegendary cspec.enterMods? cspec.cause
              | none => g
          | none =>
            if !onTop && !liveIds.isEmpty then
              g.moveIdsInOrder liveIds dest (cause := cause)
                (log := s!"{g.playerName q} puts the rest on the bottom of their library")
            else g
        (g, g.pending)
      else if liveIds != ids then
        (g, .resolutionChoice q (.orderObjects liveIds dest prompt onTop copyOrder?))
      else (g, pending)
  | .chooseOption kind =>
    redirectChooseOptionAfterLeave g p q pending abortedProp clearProp kind preLeave?
  | .castDuringResolution spec =>
    redirectCastDuringResolutionAfterLeave g p q pending clearProp spec
  | .retargetStackObjects targets slotIdx staged strictErrors mustChange =>
    if q == p then
      declineAndClearLocal g p q clearProp (some p)
    else
      let live := targets.filter fun cid => (g.findObject? cid).any (·.zone == .stack)
      if live.isEmpty then
        declineAndClearLocal g p q #[] none
      else if live[0]? != targets[0]? then
        (g, .resolutionChoice q (.retargetStackObjects live 0 #[] strictErrors mustChange))
      else
        let staged' := g.revertGoneStagedTargets (live[0]?.bind g.stackEntry?) staged
        if live != targets || staged' != staged then
          (g, .resolutionChoice q (.retargetStackObjects live slotIdx staged' strictErrors mustChange))
        else (g, pending)
  | .payProposalCost .. =>
    if q == p || abortedProp then
      (clearPendingAndLocal g clearProp, .none)
    else
      let g := g.withFreshScope fun g =>
        (clearPendingLocal g).chainWork (.finishPostStep (.resumeProposalCostAfterLeave q pending))
      (g, .none)
  | .chooseEnteringAttackTarget remaining chosen cause =>
    redirectEnteringAttackTargetAfterLeave g p q pending clearProp remaining chosen cause

@[noinline] private def redirectCombatLegendAfterLeave (g : Game) (p : PlayerId)
    (pending : Pending) : Game × Pending :=
  match pending with
  | .declareAttackers =>
    if g.activePlayer == p then
      ((clearPendingLocal g).logMsg "no active player declares attackers (CR 800.4j)", .none)
    else (g, pending)
  | .declareBlockers =>
    redirectDeclareBlockersAfterLeave g p
  | .assignCombatDamage q forAttackers =>
    let cleanAsgns := g.pendingBlockerAssignments.filter fun a =>
      (g.findObject? a.source).any (·.isOnBattlefield) &&
        a.toCreatures.all (fun (tid, _) => (g.findObject? tid).any (·.isOnBattlefield))
    let g :=
      if cleanAsgns != g.pendingBlockerAssignments then
        g.change (.pendingBlockerAssignments cleanAsgns)
      else g
    let already := cleanAsgns.map (·.source)
    let playerStillNeeds (r : PlayerId) : Bool :=
      (g.creaturesAssigningCombatDamage forAttackers).any fun o =>
        (if forAttackers then g.isOnActiveTeam r && (g.controllerOf o).any g.isOnActiveTeam
         else g.controlledBy o r) &&
          !already.contains o.id &&
          (g.legalCombatDamageRecipients o forAttackers).size ≥ 2 && g.combatDamageAmount o > 0
    if q == p then
      if forAttackers then
        let nextAtk? := (g.teamMembers p).find? fun r =>
          r != p && g.stillInGame r && playerStillNeeds r
        match nextAtk? with
        | some nextAtk =>
          (g.logMsg s!"{g.playerName nextAtk} assigns combat damage (CR 800.4h)",
           .assignCombatDamage nextAtk true)
        | none =>
          ((clearPendingAndLocal g #[.pendingBlockerAssignments #[]]).logMsg
            "no active player assigns combat damage (CR 800.4j)", .none)
      else
        let nextP? := g.apnapPlayers.find? fun r =>
          r != p && !g.isOnActiveTeam r && g.stillInGame r && playerStillNeeds r
        match nextP? with
        | some nextP =>
          (g.logMsg s!"{g.playerName nextP} assigns combat damage (CR 800.4h)",
           .assignCombatDamage nextP false)
        | none => (clearPendingLocal g, .none)
    else if playerStillNeeds q then (g, pending)
    else if forAttackers then (clearPendingLocal g, .none)
    else
      let nextP? := g.apnapPlayers.find? fun r =>
        r != q && r != p && !g.isOnActiveTeam r && g.stillInGame r && playerStillNeeds r
      match nextP? with
      | some nextP =>
        (g.logMsg s!"{g.playerName nextP} assigns combat damage (CR 800.4h)",
         .assignCombatDamage nextP false)
      | none => (clearPendingLocal g, .none)
  | .chooseLegend q name ids =>
    if q == p then (clearPendingLocal g, .none)
    else
      let liveIds := g.validLegendChoiceIds q name ids
      if liveIds.size < 2 then (clearPendingLocal g, .none)
      else if liveIds != ids then (g, .chooseLegend q name liveIds)
      else (g, pending)
  | _ => (g, pending)

@[noinline] private def redirectChooseReplOrWardAfterLeave (g : Game) (p : PlayerId)
    (pending : Pending) (abortedProp rewindAbortedProp alreadyClearedProposalCkpt : Bool)
    (clearProp : Array EngineChange) : Game × Pending :=
  match pending with
  | .chooseReplacement q _ =>
    let caster? := g.proposedSpell.map (·.caster)
    let nonPropBatchRepl :=
      g.currentBatch.any (fun info => isNonProposalPausedBatch g caster? info.1)
    if abortedProp && !nonPropBatchRepl then
      let closeInfo? := g.findTopPausedCloseBatch?
      let g :=
        if !rewindAbortedProp then
          match caster? with
          | some c => stripAbortedProposalTasks g c (clearScopes := !alreadyClearedProposalCkpt)
          | none => g
        else g
      let g := if g.pending != .none then g.change (.pending .none) else g
      let g :=
        if !rewindAbortedProp && g.proposedSpell.isSome then g.change (.proposedSpell none) else g
      let g :=
        match closeInfo? with
        | some (batchId, startIdx) =>
          if g.currentBatch.map Prod.fst == some batchId && !g.hasCloseBatchFor batchId then
            (g.finishOpenBatch batchId startIdx).flushQueuedLinkedExile
          else g
        | none => if g.currentBatch.isSome then g.change .clearPausedBatch else g
      (g, .none)
    else if q == p then
      (clearPendingAndLocal g clearProp, .none)
    else
      (if clearProp.isEmpty then g else g.changes clearProp, pending)
  | .payWard q spellId cost chosen =>
    if q == p then
      let g := (clearPendingLocal g).logMsg s!"{g.playerName p} does not pay (CR 800.4f)"
      match (g.findObject? spellId).filter (·.zone == .stack) with
      | none => (g, .none)
      | some o =>
        if g.controlledBy o p then (g, .none)
        else
          let wardCtrl := ((g.resolvingAbility.bind g.findObject?).bind (·.controller)).getD (g.opponent p)
          let g := g.withFreshScope fun g =>
            g.counterStackSpell spellId (controller := some wardCtrl)
          (g, g.pending)
    else if !(g.findObject? spellId).any (·.zone == .stack) then
      (clearPendingLocal g, .none)
    else
      match cost.items.toList with
      | [.sacrifice (.count (.const n)) (.filter pred)] =>
        let need := if n > 0 then n.toNat else 1
        let left := need - chosen.size
        let env : EvalEnv := { controller := q }
        let rem := (g.permanentsOf q).filter fun o =>
          !chosen.contains o.id && EvalExpr.evalObjectPred g env (.live o) pred
        if !chosen.isEmpty && rem.size < left then
          let g := (clearPendingLocal g).logMsg s!"{g.playerName q} cannot finish paying ward"
          let wardCtrl := ((g.resolvingAbility.bind g.findObject?).bind (·.controller)).getD (g.opponent q)
          let g := g.withFreshScope fun g =>
            g.counterStackSpell spellId (controller := some wardCtrl)
          (g, g.pending)
        else (g, pending)
      | _ => (g, pending)
  | _ => (g, pending)

@[noinline] private def redirectResolveRandomAfterLeaveWith (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (pending : Pending) (req : RandomRequest) : Game × Pending :=
  match req with
  | .shuffleLibrary q =>
    if q == p then
      if g.pregameRandom != .none then
        (clearPendingLocal g, .none)
      else if g.afterRandom == .none ||
          g.afterRandom.player?.any (fun r => r == p || !g.stillInGame r) then
        (clearPendingAndLocal g (if g.afterRandom != .none then #[.afterRandom .none] else #[]), .none)
      else
        let after := g.afterRandom
        let g := g.withFreshScope fun g =>
          (clearPendingAndLocal g #[.afterRandom .none]).chainWork
            (.finishPostStep (.runAfterRandom after))
        (g, .none)
    else if g.afterRandom.player?.any (fun r => r == p || !g.stillInGame r) then
      (g.change (.afterRandom .none), pending)
    else (g, pending)
  | .orderInto ids dest cause cloak? =>
    let destGone :=
      match dest, cloak? with
      | .library q, _ | .hand q, _ | .graveyard q, _ | .outside q, _ => q == p || !g.stillInGame q
      | .battlefield, some (q, _) => q == p || !g.stillInGame q
      | _, _ => false
    let liveIds := ids.filter (fun id => (g.findObject? id).isSome)
    if destGone || liveIds.isEmpty then
      if g.afterRandom == .none ||
          g.afterRandom.player?.any (fun r => r == p || !g.stillInGame r) then
        (clearPendingAndLocal g (if g.afterRandom != .none then #[.afterRandom .none] else #[]), .none)
      else
        let after := g.afterRandom
        let g := g.withFreshScope fun g =>
          (clearPendingAndLocal g #[.afterRandom .none]).chainWork
            (.finishPostStep (.runAfterRandom after))
        (g, .none)
    else if liveIds.size == 1 then
      let g := g.withFreshScope fun g =>
        let after := g.afterRandom
        let clearAfter : Array EngineChange :=
          if after != .none then #[.afterRandom .none] else #[]
        let g :=
          match cloak? with
          | some (ctrl, enterTapped) =>
            (clearPendingAndLocal g clearAfter).cloakIdsInOrder ctrl liveIds enterTapped (cause := cause)
          | none =>
            (clearPendingAndLocal g clearAfter).moveIdsInOrder liveIds dest (cause := cause)
        if after != .none && !after.player?.any (fun r => r == p || !g.stillInGame r) then
          g.chainWork (.finishPostStep (.runAfterRandom after))
        else g
      (g, g.pending)
    else if liveIds != ids then
      (g, .resolveRandom (.orderInto liveIds dest cause cloak?))
    else (g, pending)
  | .chooseObject ids =>
    let liveIds := ids.filter (fun id => (g.findObject? id).isSome)
    if g.afterRandom.player?.any (fun r => r == p || !g.stillInGame r) then
      (clearPendingAndLocal g #[.afterRandom .none, .stashedCause none], .none)
    else if liveIds.isEmpty then
      match g.afterRandom with
      | .chooseRandomTriggerTarget _ tid none =>
        let g := clearPendingAndLocal g #[.afterRandom .none, .stashedCause none]
        let g :=
          match g.findObject? tid with
          | some obj =>
            if obj.zone == Zone.stack then
              let objName := g.name obj
              (g.ceaseToExist tid (cause := some (.gameRule .triggeredAbility)))
                |>.logMsg s!"{objName}'s triggered ability has no legal target and is removed from the stack (CR 603.3d)"
            else g
          | none => g
        let g := g.withFreshScope fun g =>
          g.chainWork (.finishPostStep .afterTriggerTargetsChosen)
        (g, .none)
      | _ =>
        let g := clearPendingAndLocal g #[.afterRandom .none]
        let g :=
          match g.tasks.back? with
          | some (.interp st) =>
            if st.stack.back?.any (fun | .afterRandomObject .. => true | _ => false) then
              g.withFreshScope fun g => drain g (g.tasks.size - 1)
            else g.change (.stashedCause none)
          | _ => g.change (.stashedCause none)
        (g, g.pending)
    else if h1 : liveIds.size = 1 then
      let onlyId := liveIds[0]'(by omega)
      let g := g.withFreshScope fun g =>
        g.autoResolveSingleChooseObjectWith drain onlyId
      (g, g.pending)
    else if liveIds != ids then
      (g, .resolveRandom (.chooseObject liveIds))
    else (g, pending)
  | .chooseIndex _ =>
    if g.pregameRandom != .none then
      (g, pending)
    else
      let controllerLeft :=
        g.afterRandom.player?.any (fun r => r == p || !g.stillInGame r) ||
          (g.currentResolvingContext?.bind Prod.snd) == some p
      let skipAttachAura (g : Game) : Game × Pending :=
        let g1 := clearPendingAndLocal g #[.afterRandom .none]
        let g2 :=
          match g1.tasks.back? with
          | some (.interp stTop) =>
            if stTop.stack.back?.any (fun
                | .afterRandomIndex (.attachAuraToRandomPlayer ..) _ => true
                | _ => false) then
              g1.withFreshScope fun g => drain g (g.tasks.size - 1)
            else g1
          | _ => g1
        (g2, g2.pending)
      match g.topInterp?.bind (fun st => st.stack.back?.map (fun f => (st, f))) with
      | some (st, .afterRandomIndex (.attachAuraToRandomPlayer attId legalPlayers restAtts whoExpr cause) _) =>
        match (g.findObject? attId).filter (·.isOnBattlefield) with
        | some aura =>
          let liveLegal := legalPlayers.filter fun q =>
            q != p && g.stillInGame q && g.auraObjCanEnchantPlayer q aura
          if liveLegal.size > 1 then
            if liveLegal != legalPlayers then
              let g1 := g.updateTopInterp { st with
                stack := st.stack.pop.push (.afterRandomIndex
                  (.attachAuraToRandomPlayer attId liveLegal restAtts whoExpr cause) none) }
              (g1, .resolveRandom (.chooseIndex liveLegal.size))
            else (g, pending)
          else if liveLegal.size == 1 then
            let g1 := g.updateTopInterp { st with
              stack := st.stack.pop.push (.afterRandomIndex
                (.attachAuraToRandomPlayer attId liveLegal restAtts whoExpr cause) none) }
            let g2 := g1.withFreshScope fun g =>
              ((clearPendingLocal g).deliverRandomIndex 0).finishAfterRandomWith drain false
            (g2, g2.pending)
          else
            skipAttachAura g
        | none =>
          skipAttachAura g
      | some (st, .afterRandomIndex (.flipCoin flipper ..) _) =>
        if flipper == p || !g.stillInGame flipper then
          let g1 := clearPendingAndLocal g #[.afterRandom .none]
          (g1.updateTopInterp { st with stack := st.stack.pop }, .none)
        else (g, pending)
      | some (st, .afterRandomIndex (.rollDie roller ..) _) =>
        if roller == p || !g.stillInGame roller then
          let g1 := clearPendingAndLocal g #[.afterRandom .none]
          (g1.updateTopInterp { st with stack := st.stack.pop }, .none)
        else (g, pending)
      | some (st, .afterRandomIndex (.chooseRandomPlayer chooser cands) _) =>
        if chooser == p || !g.stillInGame chooser then
          let g1 := clearPendingAndLocal g #[.afterRandom .none]
          (g1.updateTopInterp { st with stack := st.stack.pop }, .none)
        else
          let live := cands.filter fun q => q != p && g.stillInGame q
          if live.size > 1 then
            if live != cands then
              let g1 := g.updateTopInterp { st with
                stack := st.stack.pop.push (.afterRandomIndex (.chooseRandomPlayer chooser live) none) }
              (g1, .resolveRandom (.chooseIndex live.size))
            else (g, pending)
          else if live.size == 1 then
            let g1 := g.updateTopInterp { st with
              stack := st.stack.pop.push (.afterRandomIndex (.chooseRandomPlayer chooser live) none) }
            let g2 := g1.withFreshScope fun g =>
              ((clearPendingLocal g).deliverRandomIndex 0).finishAfterRandomWith drain false
            (g2, g2.pending)
          else
            let g1 := clearPendingAndLocal g #[.afterRandom .none]
            (g1.updateTopInterp { st with stack := st.stack.pop }, .none)
      | _ =>
        if controllerLeft then
          (clearPendingAndLocal g #[.afterRandom .none], .none)
        else (g, pending)

/-- After `p` leaves, pending costs they would pay are not paid (CR 800.4f)
and other pending choices they would make are skipped or passed on
(CR 800.4g / 800.4h / 800.4j). Returns `(g, nextPending)` without journaling
`.pending` for the redirected prompt so `playerLeavesGameCore` can restore it
after the departure batch, control-loss exiles, and linked-exile returns.
Does not grant priority. -/
def redirectPendingAfterLeaveWith (g : Game) (drain : TrampolineDrain) (p : PlayerId)
    (abortedProposal : Bool := false) (pending : Pending := g.pending)
    (alreadyClearedProposalCkpt : Bool := false)
    (preLeave? : Option Game := none) : Game × Pending :=
  let abortedProp := abortedProposal || g.isProposalAbortedByLeave p
  let rewindAbortedProp :=
    abortedProp && g.hasProposalScope &&
      g.proposedSpell.any (fun prop => prop.caster != p && g.stillInGame prop.caster)
  let clearProp : Array EngineChange :=
    if abortedProp && !rewindAbortedProp then
      clearAbortedProposalChanges g alreadyClearedProposalCkpt
    else #[]
  match classifyPendingLeave pending with
  | .noop => (g, .none)
  | .proposalStage q revalidateOnOther? =>
    if q == p || abortedProp ||
        (revalidateOnOther?.isNone &&
          !g.proposedSpell.any (fun prop => prop.caster == q && (g.findObject? prop.spellId).isSome)) then
      (clearPendingAndLocal g clearProp, .none)
    else
      match revalidateOnOther? with
      | some step =>
        let g := g.withFreshScope fun g =>
          (clearPendingLocal g).chainWork (.finishPostStep step)
        (g, .none)
      | none => (g, pending)
  | .simpleOwner q onOwnerLeave? =>
    if q == p then
      let g := clearPendingAndLocal g clearProp
      let g := g.deliverInterpDecline (some p)
      let g := match onOwnerLeave? with | some f => f g | none => g
      (g, .none)
    else (g, pending)
  | .custom =>
    match pending with
    | .declareAttackers | .declareBlockers | .assignCombatDamage .. | .chooseLegend .. =>
      redirectCombatLegendAfterLeave g p pending
    | .chooseReplacement .. | .payWard .. =>
      redirectChooseReplOrWardAfterLeave g p pending abortedProp rewindAbortedProp alreadyClearedProposalCkpt clearProp
    | .resolutionChoice q (.chooseOption (.chooseCommanderColor cmdId rem)) =>
      let rem' := rem.filter fun id =>
        (g.findObject? id).any fun o =>
          o.owner != p && g.stillInGame o.owner && o.isCommander && o.zone == .command &&
            o.printed.rulebreaker? == some .chooseCommanderColor
      if q == p then
        let g := (clearPendingAndLocal g clearProp).continuePregameCommanderColorsWith drain rem'
        (g, g.pending)
      else if rem' != rem then
        (g, .resolutionChoice q (.chooseOption (.chooseCommanderColor cmdId rem')))
      else (g, pending)
    | .resolutionChoice q choice =>
      redirectResolutionChoiceAfterLeave g p q choice pending abortedProp clearProp preLeave?
    | .resolveRandom req =>
      redirectResolveRandomAfterLeaveWith g drain p pending req
    | .fateseal q opp _ _ =>
      if q == p || opp == p || !g.stillInGame q || !g.stillInGame opp then
        let g := clearPendingAndLocal g clearProp
        let g := g.deliverInterpDecline (some p)
        let g := (g.change (.surveilReturnMvAtMost none)).withFreshScope fun g =>
          g.chainWork .finishLibraryLook
        (g, .none)
      else (g, pending)
    | .chooseTimeTravel q remaining =>
      if q == p || !g.stillInGame q then
        let g := clearPendingAndLocal g clearProp
        let g := g.deliverInterpDecline (some p)
        (g, .none)
      else if (g.timeTravelActionableIds q).isEmpty then
        let g := clearPendingAndLocal g clearProp
        let g := g.withFreshScope fun g =>
          g.chainWork (.continueTimeTravel q remaining none)
        (g, .none)
      else (g, pending)
    | _ => (g, pending)

end Game
end Mtg.Engine
