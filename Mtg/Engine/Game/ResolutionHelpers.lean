import Mtg.Engine.Game.Choices
import Mtg.Engine.Game.LibrarySearch
import Mtg.Engine.Game.Pumps

/-!
# Resolution target helpers (CR 608.2b)

Re-checking target legality as an effect resolves, direct permanent helpers,
beginning scry, mill (CR 701.17), and damage to each matching creature.
-/

namespace Mtg.Engine
namespace Game

/-- Log why a targeted ability failed to affect its announced target (CR 608.2b). -/
def illegalAbilityTarget (g : Game) : Target → Game
  | Target.player _ => g.logMsg "The target is no longer legal"
  | Target.permanent oid =>
    match g.findObject? oid with
    | some o =>
      if o.isOnBattlefield then g.logMsg "The target is no longer legal"
      else g.logMsg "The target is no longer in play"
    | none => g.logMsg "The target is no longer in play"
  | Target.card oid =>
    match g.findObject? oid with
    | some o =>
      match o.zone with
      | .graveyard _ => g.logMsg "The target is no longer legal"
      | _ => g.logMsg "The target is no longer in the graveyard"
    | none => g.logMsg "The target is no longer in the graveyard"

/-- Apply `f` when the announced target is still in `legal` (CR 608.2b).
`missing` is logged when no target was announced; `none` leaves the game unchanged. -/
def withLegalTarget (g : Game) (legal : Array Target) (targets : Array Target)
    (f : Game → Target → Game) (missing : Option String := none) : Game :=
  match targets[0]? with
  | none =>
    match missing with
    | some msg => g.logMsg msg
    | none => g
  | some t =>
    if legal.contains t then f g t else g.illegalAbilityTarget t

/-- Apply `f` when the announced target is still legal for `spec` (CR 608.2b / 115.5). -/
def withLegalSpecTarget (g : Game) (controller : PlayerId) (spec : TargetSpec)
    (targets : Array Target) (f : Game → Target → Game)
    (sourceId : Option ObjectId := none) (missing : Option String := none) : Game :=
  let stackSelf := g.resolvingAbility.orElse (fun _ => g.resolvingSpell)
  g.withLegalTarget (g.legalTargetsForSpec controller spec sourceId stackSelf) targets f missing

/-- The source's name for effect and damage logs. -/
def effectSourceName (g : Game) (sourceId : Option ObjectId) : String :=
  match g.resolvingSpell.bind g.findLiveSourceObject? with
  | some o => g.name o
  | none =>
    match sourceId.bind g.findLiveSourceObject? with
    | some o => g.name o
    | none =>
      ((sourceId.bind g.damageSourceById?).map g.name).orElse
        (fun _ => (sourceId.bind g.lastKnownBefore?).map (·.name))
        |>.getD "The effect"

/-- The resolving activated or triggered ability's stack object. -/
def resolvingAbilityObject? (g : Game) : Option GameObject :=
  g.resolvingAbility.bind g.findObject?

/-- Make `o` lose indestructible until end of turn. -/
def loseIndestructibleUntilEot (g : Game) (o : GameObject) : Game :=
  let g := g.createEffect (.loseIndestructibleUntilEot o.id)
  g.logMsg s!"{g.name o} loses indestructible until end of turn"

/-- Set `o`'s base power and toughness to `pw`/`tw` until end of turn. -/
def setBasePTUntilEotLogged (g : Game) (o : GameObject) (pw tw : Int) : Game :=
  let g := g.createEffect (.setBasePTUntilEot o.id (pw, tw))
  g.logMsg s!"{g.name o} has base power and toughness {pw}/{tw} until end of turn"

/-- Core surveil start after optional `extraSurveil` bonuses have been resolved (CR 701.25). -/
def beginSurveilCore (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.withContinuationFrame fun g =>
    if !g.stillInGame p then g
    else
      match g.findPlayer? p with
      | none => g
      | some pl =>
        let count := min n pl.library.size
        if n == 0 then
          g.logMsg s!"{pl.name} surveils {n} (no cards to look at)"
        else if count == 0 then
          let happened :=
            GameEvent.looked g.turnNumber p 0 true n (cause := some (g.resolvingOrRuleCause p))
          let g := g.record happened
          g.logMsg s!"{pl.name} surveils {n} (no cards to look at)"
        else
          (g.change (.pending (.surveil p count n))).logMsg
            s!"{pl.name} surveils {n}"

/-- Collect active `StaticReplacementSpec.extraSurveil` modifiers (`(extra, optional)`) applying to `p`
(e.g. Enhanced Surveillance rulings 100, 152). -/
def extraSurveilModifiers (g : Game) (p : PlayerId) : Nat × Array Nat :=
  g.battlefieldAndEmblems.foldl (fun (mand, opts) o =>
    let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
    (g.staticAbilities o).foldl (fun (mand, opts) ab =>
      match ab with
      | .replacement cond? (.extraSurveil who extra optional) =>
        if extra > 0 && EvalExpr.matchesPlayerFilter g env who p && cond?.all (EvalExpr.evalCondition g env) then
          if optional then (mand, opts.push extra) else (mand + extra, opts)
        else (mand, opts)
      | _ => (mand, opts)) (mand, opts)) (0, #[])

/-- Start surveilling `n` during resolution (CR 701.25): look at the top
`n` cards, put any number into the graveyard and the rest back on top in any
order, applying any active `StaticReplacementSpec.extraSurveil` modifiers. -/
def beginSurveil (g : Game) (p : PlayerId) (n : Nat) : Game :=
  if !g.stillInGame p || n == 0 then g.beginSurveilCore p n
  else
    let (mandBonus, optBonuses) := g.extraSurveilModifiers p
    let baseN := n + mandBonus
    let libSz := ((g.findPlayer? p).map (·.library.size)).getD 0
    if optBonuses.isEmpty || libSz <= baseN then
      g.beginSurveilCore p baseN
    else
      let b0 := optBonuses[0]?.getD 0
      g.beginResolutionChoice p
        (.chooseOption (.extraSurveil p baseN optBonuses 0))
        s!"{g.playerName p} may look at an additional {b0} card(s) while surveilling {baseN}"

/-- Start fatesealing `n` on a chosen opponent `opp`'s library during resolution
(CR 701.29a). Requires `p` and `opp` still in game, `opp` an opponent of `p`
(CR 102.1 / 102.2 / 102.3 / 104.5 / 800.4), and `n > 0`; otherwise does nothing. -/
def beginFatesealWithOpponent (g : Game) (p opp : PlayerId) (n : Nat) : Game :=
  g.withContinuationFrame fun g =>
    if !g.stillInGame p || !g.stillInGame opp || opp == p || g.areTeammates p opp then g
    else if n == 0 then
      g.logMsg s!"{g.playerName p} fateseals {n} (no cards to look at)"
    else
      match g.findPlayer? opp with
      | none => g
      | some oppPl =>
        let count := min n oppPl.library.size
        if count == 0 then
          let happened :=
            GameEvent.fatesealed g.turnNumber p opp 0 n
              (cause := some (g.resolvingOrRuleCause p))
          let g := g.record happened
          g.logMsg s!"{g.playerName p} fateseals {n} ({oppPl.name}'s library, no cards to look at)"
        else
          (g.changes #[.pending (.fateseal p opp count n), .surveilReturnMvAtMost none]).logMsg
            s!"{g.playerName p} fateseals {n} ({oppPl.name}'s library)"

/-- Start fatesealing `n` during resolution (CR 701.29a): look at the top `n`
cards of an opponent's library, then put any number on the bottom of that
library in any order and the rest on top in any order. Choosing an opponent
does not target (CR 115.10a): a lone living opponent is chosen directly, while
multiple living opponents prompt `OptionChoiceKind.fatesealOpponent`. -/
def beginFateseal (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.withContinuationFrame fun g =>
    if !g.stillInGame p then g
    else if n == 0 then
      g.logMsg s!"{g.playerName p} fateseals {n} (no cards to look at)"
    else
      let opps := (g.livingOpponents p).map (·.id)
      match opps.size with
      | 0 => g.logMsg s!"{g.playerName p} has no opponent to fateseal"
      | 1 =>
        match opps[0]? with
        | some opp => g.beginFatesealWithOpponent p opp n
        | none => g
      | _ =>
        (g.change (.pending (.resolutionChoice p (.chooseOption (.fatesealOpponent p opps n))))).logMsg
          s!"{g.playerName p} chooses an opponent to fateseal {n}"

/-- Begin or resume `remaining` CR 701.56a time travel iteration(s) for `p`.
When `p` has at least one actionable eligible permanent or suspended card, pauses
on `Pending.chooseTimeTravel p remaining`. When no actionable eligible objects exist,
records `PlayerEvent.timeTraveled` (inside a batch when none is open) for each
empty iteration without pausing on a trivial prompt. -/
def continueTimeTravel (g : Game) (p : PlayerId) :
    Nat → Option EventCause → Game
  | 0, _ => g
  | remaining + 1, cause =>
    if g.over || !g.stillInGame p then g
    else if (g.timeTravelActionableIds p).isEmpty then
      let effCause := some (g.resolveOptionalCause cause (fallbackCtrl := some p))
      let g :=
        if g.currentBatch.isNone then
          g.withBatch effCause fun g =>
            (g.record (GameEvent.timeTraveled g.turnNumber p (cause := effCause))).logMsg
              s!"{g.playerName p} time travels (no eligible permanents or suspended cards)"
        else
          (g.record (GameEvent.timeTraveled g.turnNumber p (cause := effCause))).logMsg
            s!"{g.playerName p} time travels (no eligible permanents or suspended cards)"
      continueTimeTravel g p remaining cause
    else
      (g.change (.pending (.chooseTimeTravel p (remaining + 1)))).logMsg
        s!"{g.playerName p} time travels"

/-- Mill each card in `remainingIds` (or `freshCount` top cards when resuming a
deferred player mill) sequentially inside an open or standalone batch, pausing
on `Pending.chooseReplacement` (CR 701.17 / 616.1). -/
def millCardsLoop (g : Game) (p : PlayerId) (remainingIds : Array ObjectId)
    (emptyTail : Bool := false) (cause : Option EventCause := none)
    (logCard : Option String := none) (freshCount : Option Nat := none) : Game := Id.run do
  if g.sbaPaused then
    return g.chainWork
      (.millCardsLoop p remainingIds emptyTail cause logCard freshCount)
  let mut g := g
  if let some name := logCard then
    g := g.logMsg s!"{g.playerName p} mills {name}"
  if !g.stillInGame p then
    return g
  let mut ids := remainingIds
  let mut tail := emptyTail
  if let some n := freshCount then
    let some pl := g.findPlayer? p | return g
    if n > 0 && pl.library.isEmpty then
      return g.logMsg s!"{pl.name} mills nothing (empty library)"
    let count := min n pl.library.size
    ids := (pl.library.extract (pl.library.size - count) pl.library.size).reverse
    tail := count < n
  for h : i in [0:ids.size] do
    let top := ids[i]'h.upper
    match g.findObject? top with
    | some o =>
      if o.zone == .library p then
        let name := g.name o
        let (g', _) := g.move top (.graveyard p) none (verb := some .mill) (actor := some p)
          (cause := cause)
        g := g'
        if g.sbaPaused then
          let rem := ids.extract (i + 1) ids.size
          return g.chainWork
            (.millCardsLoop p rem tail cause (some name) none)
        g := g.logMsg s!"{g.playerName p} mills {name}"
    | none => pure ()
  if tail then
    g := g.logMsg s!"{g.playerName p} mills nothing (empty library)"
  return g

/-- Evaluate CR 616.1 mill-modifying replacement effects (e.g., Bruvac the Grandiloquent)
on `p` milling `n` cards. Milling 0 cards does not trigger mill replacements (CR 701.17). -/
def replaceMillCount (g : Game) (p : PlayerId) (n : Nat) (cause : Option EventCause := none) :
    Nat × Option EventCause × Array ReplacementId × Option (PlayerId × Array ReplacementId) :=
  if n == 0 then (0, cause, #[], none)
  else
    let loop :=
      g.runReplacementLoopPure (α := Nat × Option EventCause) (β := Nat × Nat)
        (init := (n, cause))
        (maxSteps := 32)
        (collectCandidates := fun (curN, _) =>
          if curN == 0 then #[]
          else Id.run do
            let mut specs : Array (ReplacementCandidate × (Nat × Nat)) := #[]
            for o in g.battlefield do
              let srcCtrl := (g.controllerOf o).getD o.owner
              if g.stillInGame srcCtrl then
                let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
                for ab in g.staticAbilities o do
                  match ab with
                  | .replacement cond? rspec =>
                    if cond?.all (EvalExpr.evalCondition g env) then
                      for sp in rspec.flatten do
                        match sp with
                        | .modifyMill who add mult =>
                          if EvalExpr.matchesPlayerFilter g env who p then
                            let rid : ReplacementId :=
                              { kind := if mult > 1 then .multiplyMill else .addMill
                                object := some o.id }
                            let spec : ReplacementSpec :=
                              { id := rid
                                source := some o.id
                                controller := some srcCtrl
                                affectedPlayer := p
                                kind := .modifyMill p add mult }
                            specs := specs.push
                              ((ReplacementOrPrevention.replacement spec).toCandidate, (add, mult))
                        | _ => pure ()
                  | _ => pure ()
            for (_, eff) in g.activeEffects do
              match eff with
              | .replacement spec d =>
                if g.durationActive d then
                  match spec.kind with
                  | .modifyMill who add mult =>
                    if who == p then
                      specs := specs.push
                        ((ReplacementOrPrevention.replacement { spec with affectedPlayer := p }).toCandidate,
                         (add, mult))
                  | _ => pure ()
              | _ => pure ()
            return specs)
        (applyChosen := fun (curN, curCause) chosen (add, mult) =>
          (curN * mult + add, g.wrapReplacedCause chosen.id curCause (some p)))
    let (finalN, cause') := loop.state
    (finalN, cause', loop.applied, loop.choice?)

/-- Move up to `maxLeft` public cards from `remainingIds` into `p`'s hand inside
an open or standalone batch, pausing on `Pending.chooseReplacement` or
`sbaPaused` and logging arrival only if each card enters `.hand p`
(CR 614.6 / 701.17c). -/
def movePublicCardsToHandLoop (g : Game) (p : PlayerId) (remainingIds : Array ObjectId)
    (maxLeft : Nat) (playerPutsStyle : Bool) (cause : Option EventCause)
    (pendingCard : Option (ObjectId × String) := none)
    (requirePublicZone : Bool := true) : Game :=
  g.runMoveBatch remainingIds (.publicToHand p maxLeft playerPutsStyle requirePublicZone)
    cause (pendingCard.map fun (cid, nm) =>
      let destOwner := ((g.findObject? (g.followMoved cid)).map (·.owner)).getD p
      (cid, destOwner, nm))

/-- True when permanent `id` was actually destroyed (CR 701.8a–c): its departure
`ZoneEvent.moved` moved it from `.battlefield` with verb `.destroy`. Indestructible
permanents (CR 702.12b), shield-counter replacements (CR 122.1c), and non-destroy
battlefield departures (CR 701.8b, such as CR 800.4c control-loss exile or sacrifice)
do not emit `.destroy`; graveyard-redirect replacements (finality counters CR 122.1h,
`untilEotExileIfDies`, `.exileInsteadOfGraveyard`) preserve `ZoneVerb.destroy` into
`.exile` so `.dies` does not trigger (CR 700.4) while `"destroyed this way"` still
counts them per WotC Judge Ruling 80 (`OracleData.lean`). -/
def wasPermanentDestroyed (g : Game) (id : ObjectId) : Bool :=
  match g.events.findSomeRev? (fun e =>
    match e.change with
    | .rules (.zone (.moved before _ fromZone _ verb ..)) =>
      if before.id == some id && fromZone == .battlefield then
        some (verb == .destroy)
      else none
    | _ => none) with
  | some b => b
  | none => false

/-- Topologically order simultaneous destruction targets so enchanted permanents
are processed before any Aura attached to them in `preBf` (CR 701.8a / 702.89a).
Preserves relative order among unrelated targets and leaves singletons unchanged. -/
def orderDestroyIdsForUmbra (preBf : Array GameObject) (ids : Array ObjectId) : Array ObjectId :=
  if ids.size ≤ 1 then ids
  else Id.run do
    let attachedToOf (id : ObjectId) : Option ObjectId :=
      (preBf.find? (·.id == id)).bind (·.attachedTo)
    let mut rem := ids
    let mut out : Array ObjectId := #[]
    for _ in [0:ids.size] do
      if rem.isEmpty then break
      let mut ready : Array ObjectId := #[]
      let mut deferred : Array ObjectId := #[]
      for id in rem do
        match attachedToOf id with
        | some hostId =>
          if rem.contains hostId && hostId != id then
            deferred := deferred.push id
          else
            ready := ready.push id
        | none =>
          ready := ready.push id
      if ready.isEmpty then
        out := out ++ deferred
        rem := #[]
        break
      out := out ++ ready
      rem := deferred
    return out ++ rem

/-- Destroy each permanent in `remainingIds` sequentially inside an open or
standalone batch, pausing on `Pending.chooseReplacement` or `sbaPaused` and
optionally logging `logMsgAfter` once all finish. -/
def destroyPermanentsLoop (g : Game) (remainingIds : Array ObjectId)
    (logMsgAfter : Option String := none)
    (preBattlefield : Option (Array GameObject) := none)
    (cause : Option EventCause := none)
    (cantBeRegenerated : Bool := false) : Game :=
  if g.sbaPaused then
    g.chainWork
      (.destroyPermanentsLoop remainingIds logMsgAfter preBattlefield cause cantBeRegenerated)
  else
    let runLoop (g : Game) : Game := Id.run do
      let mut g := g
      let preBf := preBattlefield.getD g.battlefield
      let orderedIds :=
        if remainingIds.size > 1 then orderDestroyIdsForUmbra preBf remainingIds
        else remainingIds
      let multi := orderedIds.size > 1
      for h : i in [0:orderedIds.size] do
        let id := orderedIds[i]'h.upper
        if !g.auraDestroyedByUmbraInOpenBatch id then
          match g.findObject? id with
          | some o =>
            if o.isOnBattlefield then
              g :=
                if multi then
                  g.destroyPermanentInBatch o orderedIds (cause := cause)
                    (preBattlefield := some preBf) (cantBeRegenerated := cantBeRegenerated)
                else
                  g.destroyPermanent o (cause := cause) (preBattlefield := some preBf)
                    (cantBeRegenerated := cantBeRegenerated)
              if g.sbaPaused then
                let rem := orderedIds.extract (i + 1) orderedIds.size
                if !rem.isEmpty || logMsgAfter.isSome then
                  g := g.chainWork
                    (.destroyPermanentsLoop rem logMsgAfter (some preBf) cause cantBeRegenerated)
                return g
          | none => pure ()
      if let some msg := logMsgAfter then
        g := g.logMsg msg
      return g
    if remainingIds.size > 1 && g.currentBatch.isNone then
      g.withBatch cause runLoop
    else
      runLoop g

/-- Post-return stage of `flickerPermanents`: log and run `afterPermanentEnters`
for each exiled card in `enteredFromIds` that returned to the battlefield. -/
private def flickerPostReturn (g : Game) (enteredFromIds : Array ObjectId)
    (logText : String) : Game := Id.run do
  let mut g := g
  for h : k in [0:enteredFromIds.size] do
    let eid := enteredFromIds[k]'h.upper
    match g.followMovedToZone? eid (· == .battlefield) with
    | some retObj =>
      g := g.logMsg s!"{g.name retObj} {logText}"
      g := g.afterPermanentEnters retObj
      if g.sbaPaused then
        let rem := enteredFromIds.extract (k + 1) enteredFromIds.size
        if !rem.isEmpty then
          g := g.chainWork (.flickerLoop #[] #[] rem logText .postReturn)
        return g
    | none => pure ()
  return g

/-- Return-batch stage of `flickerPermanents`: inside the return batch, move each
exiled card in `remainingIds` back to the battlefield under its owner's control. -/
private def flickerReturnBatchLoop (g : Game) (remainingIds : Array ObjectId)
    (exiledPreIds : Array ObjectId) (enteredFromIds : Array ObjectId)
    (logText : String) (tapped : Bool) (onlyLandTapped : Bool)
    (clearExileFields : Bool) (cause : Option EventCause)
    (preBattlefield : Option (Array GameObject) := none) : Game := Id.run do
  let preBf := preBattlefield.getD g.battlefield
  let mut g := g
  for h : i in [0:remainingIds.size] do
    let eid := remainingIds[i]'h.upper
    match g.findObject? eid with
    | some o =>
      if o.zone == .exile && !o.printed.isToken then
        if clearExileFields then
          g := g.changeObject eid (.linkedExile #[])
        let enterTapped := tapped || (onlyLandTapped && g.isLand o)
        let (g', _) := g.move eid .battlefield (some o.owner)
          (tapped := enterTapped) (preBattlefield := some preBf) (cause := cause)
        g := g'
        if g.sbaPaused then
          let rem := remainingIds.extract (i + 1) remainingIds.size
          if !rem.isEmpty then
            g := g.chainWork
              (.flickerLoop rem exiledPreIds enteredFromIds logText .returnBatch tapped onlyLandTapped clearExileFields cause (some preBf))
          return g
    | none => pure ()
  return g

/-- Start-return-batch stage of `flickerPermanents`: after the exile batch closes,
return all nontoken exiled cards simultaneously in a second batch
(CR 111.8 / 400.7 / 603.6a). -/
private def flickerStartReturnBatch (g : Game) (exiledPreIds : Array ObjectId)
    (logText : String) (tapped : Bool) (onlyLandTapped : Bool)
    (clearExileFields : Bool) (cause : Option EventCause) : Game :=
  let exiledObjs := exiledPreIds.foldl (fun acc id => acc ++ g.followMovedAllToZone id (· == .exile)) #[]
  let g :=
    exiledObjs.foldl (fun acc o =>
      if o.printed.isToken then acc.logMsg s!"{acc.name o} is exiled" else acc) g
  let returnableIds := (exiledObjs.filter (fun o => !o.printed.isToken)).map (·.id)
  if returnableIds.isEmpty then g
  else
    let preBf := g.battlefield
    let g := g.withBatch cause fun g =>
      g.flickerReturnBatchLoop returnableIds exiledPreIds returnableIds logText
        tapped onlyLandTapped clearExileFields cause (some preBf)
    if g.sbaPaused then
      g.chainWork
        (.flickerLoop #[] exiledPreIds returnableIds logText .postReturn tapped onlyLandTapped clearExileFields cause (some preBf))
    else
      g.flickerPostReturn returnableIds logText

/-- Exile-batch stage of `flickerPermanents`: inside the exile batch, move each
target in `remainingIds` to `.exile`. -/
private def flickerExileBatchLoop (g : Game) (remainingIds : Array ObjectId)
    (exiledPreIds : Array ObjectId) (logText : String) (tapped : Bool)
    (onlyLandTapped : Bool) (clearExileFields : Bool)
    (cause : Option EventCause) : Game := Id.run do
  let mut g := g
  for h : i in [0:remainingIds.size] do
    let id := remainingIds[i]'h.upper
    match g.findObject? id with
    | some o =>
      if o.zone != .exile then
        let (g', _) := g.move id .exile none (cause := cause)
        g := g'
        if g.sbaPaused then
          let rem := remainingIds.extract (i + 1) remainingIds.size
          if !rem.isEmpty then
            g := g.chainWork
              (.flickerLoop rem exiledPreIds #[] logText .exileBatch tapped onlyLandTapped clearExileFields cause none)
          return g
    | none => pure ()
  return g

/-- Exile all permanents in `targetIds` in one simultaneous batch, then return
all exiled nontoken cards to the battlefield under their owners' control in a
second simultaneous batch (CR 111.8 / 400.7 / 603.6a / 616.1). -/
def flickerPermanents (g : Game) (targetIds : Array ObjectId)
    (logText : String := "is exiled, then returned to the battlefield")
    (tapped : Bool := false) (onlyLandTapped : Bool := false)
    (clearExileFields : Bool := false) (cause : Option EventCause := none) : Game :=
  if targetIds.isEmpty then g
  else
    let (g, cause) : Game × Option EventCause :=
      match cause with
      | some c => (g, some c)
      | none =>
        match g.currentResolvingContext? with
        | some (src, ctrl) =>
          let (g, c) := g.allocDelayedCause ctrl src
          (g, some c)
        | none => (g, none)
    if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
      g.chainWork
        (.flickerLoop targetIds targetIds #[] logText .beforeExileBatch tapped onlyLandTapped clearExileFields cause none)
    else
      let g := g.withBatch cause fun g =>
        g.flickerExileBatchLoop targetIds targetIds logText tapped onlyLandTapped clearExileFields cause
      if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
        g.chainWork
          (.flickerLoop #[] targetIds #[] logText .startReturnBatch tapped onlyLandTapped clearExileFields cause none)
      else
        g.flickerStartReturnBatch targetIds logText tapped onlyLandTapped clearExileFields cause

/-- Resume a paused `WorkStep.flickerLoop` stage. -/
def resumeFlickerLoop (g : Game) (remainingIds : Array ObjectId)
    (exiledPreIds : Array ObjectId := #[])
    (enteredFromIds : Array ObjectId := #[])
    (logText : String := "is exiled, then returned to the battlefield")
    (stage : FlickerStage := .exileBatch) (tapped : Bool := false) (onlyLandTapped : Bool := false)
    (clearExileFields : Bool := false) (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none) : Game :=
  if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
    g.chainWork
      (.flickerLoop remainingIds exiledPreIds enteredFromIds logText stage tapped onlyLandTapped clearExileFields cause preBattlefield)
  else
    match stage with
    | .exileBatch =>
      g.flickerExileBatchLoop remainingIds exiledPreIds logText tapped onlyLandTapped clearExileFields cause
    | .startReturnBatch =>
      g.flickerStartReturnBatch exiledPreIds logText tapped onlyLandTapped clearExileFields cause
    | .returnBatch =>
      g.flickerReturnBatchLoop remainingIds exiledPreIds enteredFromIds logText tapped onlyLandTapped clearExileFields cause preBattlefield
    | .postReturn => g.flickerPostReturn enteredFromIds logText
    | .beforeExileBatch =>
      g.flickerPermanents remainingIds (logText := logText) (tapped := tapped)
        (onlyLandTapped := onlyLandTapped) (clearExileFields := clearExileFields) (cause := cause)

/-! ### Reveal, Choice, Proliferate, and Transform Helpers -/

def revealUntilCards (g : Game) (p : PlayerId) (pred : GameObject → Bool) (limit : Nat)
    (cause : Option EventCause := none) :
    Game × Array ObjectId × Array ObjectId :=
  Id.run do
    let mut g := g
    let mut hits : Array ObjectId := #[]
    let mut rest : Array ObjectId := #[]
    let mut shown : Array ObjectId := #[]
    let lib := ((g.findPlayer? p).map (·.library)).getD #[]
    for h : revIdx in [0:lib.size] do
      if hits.size ≥ limit then break
      have hrev : revIdx < lib.size := h.upper
      let cid := lib[lib.size - 1 - revIdx]'(by omega)
      if let some card := g.findObject? cid then
        shown := shown.push cid
        g := g.logMsg s!"{g.playerName p} reveals {g.name card}"
        if pred card then hits := hits.push cid
        else rest := rest.push cid
    if !shown.isEmpty then
      g := g.record (GameEvent.revealed g.turnNumber p shown
        (cause := some (cause.getD (g.resolvingOrRuleCause p))))
    return (g, hits, rest)

def putHitsToBattlefield (g : Game) (p : PlayerId) (hits : Array ObjectId) (haste := false)
    (tapped := false) (cause : Option EventCause := none) : Game :=
  g.withBatch cause fun g =>
    g.putToBattlefieldLoop p hits (tapped := tapped) (haste := haste) (cause := cause)

def restBottomCards (g : Game) (p : PlayerId) (rest : Array ObjectId) (shuffle : Bool)
    (cause : Option EventCause := none) : Game :=
  if shuffle then g.shuffleThen p .none
  else if rest.isEmpty then g
  else
    g.requestOrderInto rest (.library p)
      s!"{g.playerName p} puts the rest on the bottom of their library in a random order"
      (cause := cause)

def proliferateTarget (g : Game) (controller : PlayerId) (targets : Array Target)
    (sourceId : Option ObjectId := none) : Game :=
  g.withLegalSpecTarget controller .permanentOrPlayer targets (fun g t =>
    let cause := some (g.resolvingOrRuleCause controller)
    g.withBatch cause fun g =>
      let effCause := g.resolveOptionalCause cause (fallbackCtrl := some controller)
      match t with
      | Target.permanent id =>
        match g.findObject? id with
        | some o =>
          if o.isOnBattlefield && o.status.hasCounters then
            let hasPlusOne := o.status.plusOnePlusOne > 0
            let nonPlusKinds :=
              o.status.toCounterBag.filterMap (fun (kind, _) =>
                if kind == .plusOnePlusOne then none else some kind)
            g.finishProliferateEachKind controller id nonPlusKinds hasPlusOne effCause
          else g.logMsg s!"{g.name o} has no counters"
        | none => g.logMsg "The target is no longer legal"
      | Target.player pid =>
        match g.findPlayer? pid with
        | none => g.logMsg "The target is no longer legal"
        | some pl =>
          let hasPoison := g.teamPoison pid > 0
          let otherKinds := pl.counters.filterMap fun (k, cnt) =>
            if k != .poison && cnt > 0 then some k else none
          let allKinds : Array CounterKind :=
            (if hasPoison then #[.poison] else #[]) ++ otherKinds
          if !allKinds.isEmpty then
            Id.run do
              let mut g := g
              for i in [0:allKinds.size] do
                if let some kind := allKinds[i]? then
                  let (effN, applied, choice?, capApplied) :=
                    g.resolvePlayerCounterReplacements pid kind 1 (some controller) effCause (order := g.replacementOrder)
                  if let some (chooser, choices) := choice? then
                    if !(g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay) then
                      let remKinds := allKinds.extract i allKinds.size
                      return g.promptChooseReplacement chooser choices
                        (.finishProliferatePlayerKinds controller pid remKinds #[] #[] #[] false 0 cause true)
                  let (effN, applied, capApplied) :=
                    match choice? with
                    | some _ =>
                      g.resolvePlayerCounterReplacementsSuppressed pid kind 1 (some controller) effCause (order := g.replacementOrder)
                    | none => (effN, applied, capApplied)
                  g := g.consumeReplacementOrder applied
                  if capApplied then
                    g := g.applyPlayerCounterCapEffect pid kind effCause
                  if effN > 0 then
                    if kind == .poison then
                      g := (g.record (GameEvent.poisoned g.turnNumber pid effN (byPlayer := some controller) (cause := effCause)))
                        |>.logMsg s!"{pl.name} gets {CounterKind.poison.countersPhrase effN}"
                    else
                      g := (g.record (GameEvent.playerCounters g.turnNumber pid kind (.put effN)
                        (byPlayer := some controller) (cause := effCause)))
                        |>.logMsg s!"{pl.name} gets {kind.countersPhrase effN}"
              return g.record (GameEvent.proliferated g.turnNumber controller (players := #[pid]) (cause := effCause))
          else g.logMsg s!"{pl.name} has no counters"
      | Target.card _ => g.logMsg "The target is no longer legal") sourceId
    (some "The target is no longer legal")

def chooseCardsToHandLoop (g : Game) (p : PlayerId) (remainingIds : Array ObjectId)
    (cause : Option EventCause) (pendingCard : Option (ObjectId × PlayerId × String) := none) :
    Game :=
  g.runMoveBatch remainingIds (.chosenToOwnerHand p) cause pendingCard

def finishChooseCards (g : Game) (p : PlayerId) (chosen : Array ObjectId)
    (action : ObjectChoiceAction) (cause : Option EventCause := none) : Game :=
  let stashed := cause.orElse (fun _ => g.stashedCause.orElse (fun _ => chosen[0]?.bind g.lastMoveCauseOf?))
  let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
  let allocIfResolving (g : Game) : Game × Option EventCause :=
    match g.currentResolvingContext? with
    | some (src, ctrl) =>
      let (g, c) := g.allocDelayedCause (ctrl.orElse (fun _ => some p)) src
      (g, some c)
    | none => (g, none)
  match action with
  | .toHand =>
    let (g, cause?) : Game × Option EventCause :=
      if chosen.isEmpty then (g, none)
      else
        match stashed with
        | some c => (g, some c)
        | none => allocIfResolving g
    let g := g.withBatch cause? fun g => g.chooseCardsToHandLoop p chosen cause?
    let movedIds := chosen.filterMap fun id =>
      (g.followMovedToZone? id (fun z => match z with | .hand _ => true | _ => false)).map (·.id)
    let cardCount := (movedIds.filter fun id =>
      (g.findObject? id).any fun o => !o.printed.isToken && !o.isCopy).size
    let ov : StepOutcome :=
      if movedIds.isEmpty then {}
      else { objects := movedIds, movedCount := movedIds.size, movedCardsCount? := some cardCount, succeeded := true }
    g.deliverStepOutcomeToInterp? ov |>.getD g
  | .creaturesToBattlefield =>
    let valid := chosen.filter fun id =>
      (g.findObject? id).any (fun o => o.zone == .hand o.owner && isDiscardableCard o && g.isCreature o)
    let (g, cause?) : Game × Option EventCause :=
      if valid.isEmpty then (g, none)
      else
        match stashed with
        | some c => (g, some c)
        | none => allocIfResolving g
    g.withBatch cause? fun g =>
      g.putToBattlefieldLoop p valid (entryLog := .enters) (cause := cause?)
  | .landsTappedGainLife life =>
    let valid := chosen.filter fun id =>
      (g.findObject? id).any (fun o => g.isLand o && o.zone == .library o.owner)
    let (g, cause?) : Game × Option EventCause :=
      if valid.isEmpty then (g, none)
      else
        match stashed with
        | some c => (g, some c)
        | none => allocIfResolving g
    let g := g.withBatch cause? fun g =>
      g.putToBattlefieldLoop p valid (tapped := true) (isLandEnters := true)
        (entryLog := .entersTapped) (cause := cause?)
    if g.sbaPaused then
      g.chainWork (.finishPostStep (.shuffleThenGainLife p life))
    else
      g.withContinuationFrame fun g =>
        (g.requestShuffle p (.gainLife p life)).continueIfShuffled
  | .keepDestroyRest =>
    let preBf := g.battlefield
    let doomed := (preBf.filter (fun o => g.isCreature o && !chosen.contains o.id)).map (·.id)
    let (g, cause?) : Game × Option EventCause :=
      if !doomed.isEmpty then
        match stashed with
        | some c => (g, some c)
        | none => allocIfResolving g
      else (g, none)
    g.withBatch cause? fun g =>
      g.destroyPermanentsLoop doomed
        (logMsgAfter := some "Chosen creatures are kept; the rest are destroyed")
        (preBattlefield := some preBf) (cause := cause?)
  | .amassArmy subtype n attach =>
    match chosen[0]? with
    | some id => g.finishAmassOn p id subtype n attach (cause := stashed)
    | none => g.logMsg s!"{g.playerName p} doesn't choose an Army"
  | .putCounters kind n =>
    let liveChosen := chosen.filterMap fun id =>
      (g.findObject? id).filter (·.isOnBattlefield)
    if liveChosen.isEmpty || n == 0 then g
    else
      let (g, cause?) : Game × Option EventCause :=
        match stashed with
        | some c => (g, some c)
        | none => allocIfResolving g
      g.withBatch cause? fun g =>
        liveChosen.foldl (fun g o =>
          g.addCounters o kind n (byPlayer := some p) (cause := cause?)) g
  | _ => g

def offerCardChoice (g : Game) (p : PlayerId) (ids : Array ObjectId) (max : Nat)
    (action : ObjectChoiceAction) (msg : String) (cause : Option EventCause := none)
    (minCount : Nat := 0) : Game :=
  if ids.isEmpty || max == 0 then g.finishChooseCards p #[] action (cause := cause)
  else
    let (prompt, defaultPick, liveZone?, autoSingle) :
        String × ObjectChoiceDefault × Option ZoneKind × Bool :=
      match action with
      | .toHand =>
        let pStr :=
          if minCount > 0 then "choose one card for your hand"
          else s!"choose up to {max} card(s) for your hand"
        (pStr, .first max, none, false)
      | .creaturesToBattlefield =>
        ("put any number of creature cards onto the battlefield", .all, some .hand, false)
      | .landsTappedGainLife _ =>
        ("put any number of land cards onto the battlefield tapped", .all, some .library, false)
      | .keepDestroyRest =>
        (s!"choose up to {max} creature(s) to keep", .ownFirst max, some .battlefield, false)
      | .amassArmy subtype n _ =>
        (s!"choose an Army to amass {subtype}s {n}", .newest, some .battlefield, true)
      | .putCounters kind n =>
        let reqMin := Nat.min minCount ids.size
        let defPick : ObjectChoiceDefault := if reqMin > 0 then .first reqMin else .all
        (s!"choose up to {max} permanent(s) to put {kind.countersPhrase n} on", defPick, some .battlefield, false)
      | _ => (msg, .first max, none, false)
    let reqMin := Nat.min minCount ids.size
    let g := g.beginResolutionChoice p
      (.chooseObjects {
        candidates := ids
        prompt
        policy := .range reqMin max (canDecline := reqMin == 0)
        defaultPick
        action
        liveZone?
        autoResolveOnSingle := autoSingle })
      msg
    match cause with
    | some c => g.change (.stashedCause (some c))
    | none => g

/-- Move milled cards matching `pred` from the public zone they entered into
`p`'s hand (CR 701.17c). -/
def finishMillThenPutFromPublic (g : Game) (p : PlayerId) (preIds : Array ObjectId)
    (pred : ObjectId → GameObject → Bool) (maxPut : Option Nat := none)
    (cause : Option EventCause := none) : Game :=
  let milled :=
    preIds.filterMap fun id =>
      match g.followMilledPublic? id with
      | some o => if isPublicZone o.zone && pred id o then some o.id else none
      | none => none
  if milled.isEmpty then g
  else
    g.withBatch cause fun g =>
      g.movePublicCardsToHandLoop p milled (maxPut.getD milled.size) true cause

def finishMillChooseForHand (g : Game) (p : PlayerId) (preIds : Array ObjectId)
    (pred : ObjectId → GameObject → Bool) (max : Nat) (mustOne : Bool)
    (cause : Option EventCause := none) : Game :=
  let eligible := preIds.filterMap (fun id =>
    match g.followMilledPublic? id with
    | some o => if pred id o then some o.id else none
    | none => none)
  if eligible.isEmpty then g.deliverStepOutcomeToInterp? {} |>.getD g
  else if mustOne && eligible.size == 1 then
    g.finishChooseCards p eligible .toHand (cause := cause)
  else
    g.offerCardChoice p eligible max .toHand
      s!"{g.playerName p} chooses cards to put into their hand"
      (cause := cause) (minCount := if mustOne then 1 else 0)

/-- CR 729.1: Post-mill follow-up for the inherent Radiation triggered ability:
count how many cards in `preIds` were actually milled (moved via `.mill`) and are
nonland cards, remove that many rad counters from `p` (capped by `p`'s current rad
counters), and have `p` lose that much life (or gain that much life under
`Strong, the Brutish Thespian`). -/
def runRadMillFollowUp (g : Game) (p : PlayerId) (preIds : Array ObjectId)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p || preIds.isEmpty then g
  else
    let nonlandMilled : Nat :=
      preIds.foldl (fun acc preId =>
        let matched : Bool :=
          (g.events.findSomeRev? fun ev =>
            match ev.change with
            | .rules (.zone (.moved before after (.library q) _ .mill ..)) =>
              if q == p && before.id == some preId then some (!after.types.contains .land)
              else none
            | _ => none).getD false
        if matched then acc + 1 else acc) 0
    if nonlandMilled == 0 then g
    else
      let effCause := cause.getD (.gameRule .radiation)
      let g :=
        match g.findPlayer? p with
        | some pl =>
          let toRemove := min nonlandMilled (pl.counterCount .rad)
          if toRemove > 0 then
            g.record (GameEvent.playerCounters g.turnNumber p .rad (.removed toRemove)
              (byPlayer := some p) (cause := effCause))
              |>.logMsg s!"{pl.name} loses {toRemove} rad counter(s) (CR 729.1)"
          else g
        | none => g
      if g.playerGainsLifeFromRadiation p then
        g.gainLife p nonlandMilled (cause := some effCause)
      else
        g.loseLife p nonlandMilled (cause := some effCause)

/-- Execute a post-mill CR 701.17c hand-selection follow-up (or CR 729.1 radiation
follow-up) once all cards in `preIds` have been milled. -/
def runMillFollowUp (g : Game) (p : PlayerId) (preIds : Array ObjectId)
    (fu : MillFollowUp) (cause : Option EventCause := none)
    (syncPred? : Option (GameObject → Bool) := none) : Game :=
  if fu.isRadTrigger then
    g.runRadMillFollowUp p preIds cause
  else
    let pred : ObjectId → GameObject → Bool :=
      match syncPred? with
      | some f => fun _ o => f o
      | none =>
        if !fu.types.isEmpty then fun _ o => fu.types.any (g.hasType o ·)
        else fun preId _ => fu.matchedPreIds.contains preId
    if fu.allMatches then
      g.finishMillThenPutFromPublic p preIds pred fu.maxPut cause
    else
      g.finishMillChooseForHand p preIds pred fu.max fu.mustOne (cause := cause)

/-- Put the top `n` cards of `p`'s library into their graveyard (CR 701.17),
applying CR 616.1 mill-modifying replacement effects (e.g., Bruvac) and
optionally running a post-mill CR 701.17c follow-up using the exact cards
milled after all mill-count replacement choices have resolved. -/
def millWithFollowUp (g : Game) (p : PlayerId) (n : Nat)
    (cause : Option EventCause := none)
    (followUp? : Option MillFollowUp := none)
    (syncPred? : Option (GameObject → Bool) := none) : Game :=
  if g.sbaPaused then
    if n == 0 then g
    else g.chainWork (.mill p n cause followUp?)
  else if !g.stillInGame p then g
  else
    let (finalN, cause', applied, choice?) := g.replaceMillCount p n cause
    match choice? with
    | some (chooser, choices) =>
      g.promptChooseReplacement chooser choices (.mill p n cause followUp?)
    | none =>
      let g := g.consumeReplacementOrder applied
      match g.findPlayer? p with
      | none => g
      | some pl =>
        let (g, baseCause?) : Game × Option EventCause :=
          match cause, followUp? with
          | some c, _ => (g, some c)
          | none, some _ =>
            if finalN == 0 || pl.library.isEmpty then (g, none)
            else
              match g.currentResolvingContext? with
              | some (src, ctrl) =>
                let (g, c) := g.allocDelayedCause (ctrl.orElse (fun _ => some p)) src
                (g, some c)
              | none => (g, none)
          | none, none => (g, none)
        let replacedCause :=
          match cause, baseCause? with
          | none, some bc =>
            applied.foldl (fun cur rid => g.wrapReplacedCause rid cur (some p)) (some bc)
          | _, _ => cause'
        let defaultCause :=
          replacedCause.orElse (fun _ =>
            if finalN == 0 || pl.library.isEmpty then none
            else g.currentResolvingContext?.map fun (src, ctrl) =>
              .oneShotEffect none src (ctrl.orElse (fun _ => some p)))
        let count := min finalN pl.library.size
        let tops := (pl.library.extract (pl.library.size - count) pl.library.size).reverse
        let g :=
          g.withBatch defaultCause fun g =>
            if finalN > 0 && pl.library.isEmpty then
              g.logMsg s!"{pl.name} mills nothing (empty library)"
            else
              g.millCardsLoop p tops (emptyTail := count < finalN) (cause := defaultCause)
        match followUp? with
        | none => g
        | some fu =>
          if g.sbaPaused then
            if fu.isRadTrigger then
              g.chainWork (.finishRadMill p tops baseCause?)
            else
              g.chainWork
                (.finishMillChooseForHand p tops fu.types fu.matchedPreIds fu.max fu.mustOne
                  fu.allMatches fu.maxPut baseCause?)
          else
            g.runMillFollowUp p tops fu baseCause? syncPred?

/-- Put the top `n` cards of `p`'s library into their graveyard (CR 701.17),
applying CR 616.1 mill-modifying replacement effects (e.g., Bruvac). -/
def mill (g : Game) (p : PlayerId) (n : Nat) (cause : Option EventCause := none) : Game :=
  g.millWithFollowUp p n (cause := cause)

/-- Mill `n`, then put matching milled cards from the public zone they entered
into hand (CR 701.17c). `maxPut` limits how many are returned (`none` means all
matches). -/
def millThenPutFromGy (g : Game) (p : PlayerId) (n : Nat)
    (pred : GameObject → Bool) (maxPut : Option Nat := none)
    (types : Array CardType := #[]) : Game :=
  let matchedPreIds :=
    if types.isEmpty then
      (((g.findPlayer? p).map (·.library)).getD #[]).filter (fun id => (g.findObject? id).any pred)
    else #[]
  let fu : MillFollowUp :=
    { types, matchedPreIds, allMatches := true, maxPut }
  g.millWithFollowUp p n (followUp? := some fu) (syncPred? := some pred)

def millThenChooseForHand (g : Game) (p : PlayerId) (n : Nat)
    (pred : GameObject → Bool) (max : Nat) (mustOne : Bool)
    (types : Array CardType := #[]) : Game :=
  let matchedPreIds :=
    if types.isEmpty then
      (((g.findPlayer? p).map (·.library)).getD #[]).filter (fun id => (g.findObject? id).any pred)
    else #[]
  let fu : MillFollowUp :=
    { types, matchedPreIds, max, mustOne, allMatches := false }
  g.millWithFollowUp p n (followUp? := some fu) (syncPred? := some pred)

def logIllegalSequenceTargets (g : Game) (targets : Array Target) : Game :=
  if targets.isEmpty then
    g.logMsg "The target is no longer legal"
  else
    targets.foldl (fun g t => g.illegalAbilityTarget t) g

def offerBottomAnyOrder (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p then g
  else
    let (g, cause) : Game × Option EventCause :=
      match cause with
      | some c => (g, some c)
      | none =>
        if ids.isEmpty then (g, none)
        else
          match g.currentResolvingContext? with
          | some (src, ctrl) =>
            let (g, c) := g.allocDelayedCause ctrl src
            (g, some c)
          | none => (g, none)
    if ids.size ≤ 1 then
      g.moveIdsInOrder ids (.library p) (cause := cause)
        (log := s!"{g.playerName p} puts the rest on the bottom of their library")
    else
      let g :=
        g.beginResolutionChoice p
          (.orderObjects ids (.library p)
            s!"put {ids.size} card(s) on the bottom in any order: choose <id> ... with the first card on the bottom"
            (onTop := false))
          s!"{g.playerName p} puts the rest on the bottom of their library in any order"
      match cause with
      | some c => g.change (.stashedCause (some c))
      | none => g

def transformPermanent (g : Game) (controller : PlayerId) (sourceId : Option ObjectId)
    (cause : Option EventCause := none) : Game :=
  g.withSourceOnBattlefield sourceId fun g o =>
    if o.meldCards.isSome then
      g.logMsg s!"{g.name o} is a melded permanent and can't transform (CR 713.1c)"
    else if g.cantTransformFull o then
      g.logMsg s!"{g.name o} can't transform"
    else if o.status.faceDown then
      g.logMsg s!"{g.name o} can't transform while face down (CR 712.12a)"
    else
      -- CR 701.27g: If an activated or triggered ability of a permanent that isn't a
      -- delayed triggered ability of that permanent tries to transform it, the permanent
      -- does so only if it hasn't transformed since the ability was put onto the stack.
      -- If a delayed triggered ability of a permanent tries to transform it, the permanent
      -- does so only if it hasn't transformed since that delayed triggered ability was created.
      let alreadyTransformedSinceOrigin : Bool :=
        match g.resolvingAbility.bind g.findObject? with
        | some abObj =>
          if abObj.sourceId == some o.id then
            match abObj.sourceTransformCount? with
            | some origCount => o.transformCount != origCount
            | none =>
              match abObj.entryEventIdx with
              | some evIdx => Id.run do
                for h : i in [evIdx:g.events.size] do
                  match (g.events[i]'h.upper).change with
                  | .rules (.permanent (.transformed eo _)) =>
                    if eo.id == some o.id then return true
                  | _ => pure ()
                return false
              | none => false
          else false
        | none => false
      if alreadyTransformedSinceOrigin then
        let originLabel :=
          if g.resolvingAbility.any (fun aid => (g.stackEntry? aid).any (·.delayedTrigger.isSome)) then
            "created"
          else "put on the stack"
        g.logMsg s!"{g.name o} already transformed since this ability was {originLabel} (CR 701.27g)"
      else
      match o.printed.otherFace with
      | none => g.logMsg s!"{g.name o} has no other face"
      | some face =>
        let newTransformed := !o.status.transformed
        let newFace := face
        if cardFaceIsInstantOrSorcery newFace then
          g.logMsg s!"{g.name o} can't transform into an instant or sorcery face (CR 701.27e)"
        else
          let oldName := g.name o
          let permCtrl := (g.controllerOf o).getD controller
          let batchCause :=
            cause.orElse (fun _ =>
              g.currentResolvingContext?.map fun (s, c) =>
                .oneShotEffect none (s.orElse (fun _ => some o.id)) (c.orElse (fun _ => some controller)))
          g.withBatch batchCause fun g =>
            let fallback := batchCause.getD (.gameRule .spellCast)
            let pre := g
            let g := g.record
              (GameEvent.transformed g.turnNumber (g.snapshot o) newTransformed
                (cause := fallback))
            let g := g.logMsg s!"{oldName} transforms into {newFace.name}"
            let g :=
              newFace.staticAbilities.foldl (fun g ab =>
                match ab with
                | .replacement _ (.asTransformsCreateEmblem emb) =>
                  if g.stillInGame permCtrl then
                    let embCard : CardDef := {
                      name := s!"{newFace.name} Emblem"
                      staticAbilities := emb.staticAbilities
                      triggeredAbilities := emb.triggeredAbilities
                      activatedAbilities := emb.activatedAbilities
                    }
                    let (g1, _) := g.allocObject embCard permCtrl .command (some permCtrl)
                    g1.logMsg s!"{g1.playerName permCtrl} gets an emblem"
                  else g
                | .replacement _ (.asTransformsChoose .opponent) =>
                  if g.stillInGame permCtrl then
                    let opps := (g.livingOpponents permCtrl).map (·.id)
                    if h1 : opps.size = 1 then
                      let opp := opps[0]'(by omega)
                      (g.changeObject o.id (.chosenPlayer (some opp))).logMsg
                        s!"{g.playerName permCtrl} chooses {g.playerName opp} for {newFace.name}"
                    else if opps.size > 1 then
                      g.beginResolutionChoice permCtrl
                        (.chooseOption (.chooseTransformOpponent o.id opps))
                        s!"{g.playerName permCtrl} chooses an opponent for {newFace.name}"
                    else g
                  else g
                | _ => g) g
            reconcileControlAfterTransition pre g (cause := some fallback)

/-- Transform each permanent in `ids` in order, pausing and chaining
`.finishPostStep (.transformPermanents ...)` whenever `g.sbaPaused` or
`Pending.chooseReplacement` is open before or after transforming a permanent
(CR 701.27 / 712). -/
def transformPermanents (g : Game) (actor : PlayerId) (ids : Array ObjectId)
    (cause : EventCause) : Game :=
  let run (g : Game) : Game := Id.run do
    let mut g := g
    for h : i in [0:ids.size] do
      if g.over then return g
      if g.sbaPaused then
        let rem := ids.extract i ids.size
        return g.chainWork (.finishPostStep (.transformPermanents actor rem cause))
      let prevPending := g.pending
      g := g.transformPermanent actor (some (ids[i]'h.upper)) (cause := some cause)
      if g.sbaPaused || (g.pending != prevPending && g.pending != .none) then
        let rem := ids.extract (i + 1) ids.size
        if !rem.isEmpty then
          g := g.chainWork (.finishPostStep (.transformPermanents actor rem cause))
        return g
    return g
  if ids.size > 1 && g.currentBatch.isNone then g.withBatch (some cause) run else run g

/-- Cards `p` owns outside the game. -/
def outsideCards (g : Game) (p : PlayerId) : Array GameObject :=
  g.objects.filter (fun o => o.zone == .outside p)

/-- Give `p`'s sideboard cards object identities outside the game, so an
effect can reveal or move them (CR 400.11b). -/
def materializeSideboard (g : Game) (p : PlayerId) : Game :=
  let side := ((g.findPlayer? p).map (·.sideboard)).getD #[]
  let g := g.changePlayer p (.sideboard #[])
  side.foldl (fun g card => (g.allocObject card p (.outside p)).1) g

/-- Whether `o` is a Lesson card owned by `p` outside the game
(CR 701.48a / 205.3k / 400.11b / 712.6a). Lesson is a spell subtype (CR 205.3k),
not a creature type, so Changeling does not grant it; double-faced cards outside
the game have only their front-face characteristics (CR 712.6a). -/
def isOutsideLessonCard (p : PlayerId) (o : GameObject) : Bool :=
  o.zone == .outside p && o.owner == p && isDiscardableCard o &&
    o.printed.subtypes.contains .lesson

/-- Lesson cards owned by `p` currently materialized in `Zone.outside p` (CR 701.48a). -/
def outsideLessonCards (g : Game) (p : PlayerId) : Array GameObject :=
  (g.outsideCards p).filter (isOutsideLessonCard p)

/-- Object IDs of Lesson cards owned by `p` currently materialized in `Zone.outside p`
(CR 701.48a). -/
def outsideLessonCardIds (g : Game) (p : PlayerId) : Array ObjectId :=
  (g.outsideLessonCards p).map (·.id)

/-- Whether the decision-maker for `p` may choose a Lesson card from outside the game
(CR 701.48a / 724.5b): another player controlling `p` cannot choose a card from outside
the game for `p`. -/
def canLearnOutsideLesson (g : Game) (p : PlayerId) : Bool :=
  g.canChooseOutsideGame ((g.controllingPlayerOf? p).getD p) p

/-- Whether static ability `ab` on graveyard card `o` owned by `p` is an active
CR 614.1a / 701.48a learn-replacement ability returning `o` to the battlefield
(e.g. *Retriever Phoenix*), returning `some optional` when applicable. -/
def learnReplacementOptional? (g : Game) (p : PlayerId) (o : GameObject)
    (ab : StaticAbility) : Option Bool :=
  let env : EvalEnv := { controller := p, sourceId := some o.id }
  match ab with
  | .replacement cond? spec =>
    if cond?.all (EvalExpr.evalCondition g env) then
      let opts := spec.flatten.filterMap fun
        | .replaceLearnReturnSelf who optional =>
          if EvalExpr.matchesPlayerFilter g env who p then some optional else none
        | _ => none
      if opts.isEmpty then none else some (opts.all id)
    else none
  | _ => none

/-- Eligible `(cardId, optional)` graveyard learn-replacement entries owned by `p`
(CR 614.1a / 614.4 / 701.48a, e.g. *Retriever Phoenix*). Each entry must currently
be a real card in `p`'s graveyard (`Zone.graveyard p`) owned by `p` whose active
Layer-6 static abilities include a matching `replaceLearnReturnSelf`. -/
def learnReplacementEntries (g : Game) (p : PlayerId) : Array (ObjectId × Bool) :=
  match g.findPlayer? p with
  | none => #[]
  | some pl =>
    pl.graveyard.filterMap fun cid =>
      match g.findObject? cid with
      | none => none
      | some o =>
        if o.zone == .graveyard p && o.owner == p && isDiscardableCard o then
          let opts := (g.staticAbilities o).filterMap (g.learnReplacementOptional? p o)
          if opts.isEmpty then none else some (cid, opts.all id)
        else none

/-- Expand an ordered list of players `pids` (e.g., APNAP-ordered by `execPlayer`)
into a per-learn-event queue repeating each player `times` consecutive times (CR 701.48a). -/
def buildLearnQueue (pids : Array PlayerId) (times : Nat) : Array PlayerId :=
  pids.foldl (fun acc p => (List.range times).foldl (fun a _ => a.push p) acc) #[]

/-- Cards named `cardName` in `p`'s graveyard. -/
def graveyardCardsNamed (g : Game) (p : PlayerId) (cardName : String) : Array ObjectId :=
  (((g.findPlayer? p).map (·.graveyard)).getD #[]).filter (fun id =>
    (g.findObject? id).any (fun o => isDiscardableCard o && g.name o == cardName))

/-- Give `p` an emblem or effect object in the command zone (CR 114.1–114.5). -/
def createCommandObject (g : Game) (p : PlayerId) (card : CardDef)
    (untilTurnOf : Option PlayerId := none) : Game :=
  if !g.stillInGame p then g
  else
    let (g, obj) := g.allocObject card p .command (some p)
    match untilTurnOf with
    | some q =>
      let effCause :=
        g.resolveOptionalCause none (fallbackCtrl := some p) (defaultCause := .gameRule .spellCast)
      g.createEffect (.commandEmblemUntilTurnOf obj.id q) (cause := some effCause)
    | none => g

/-- Exile all but the bottom card of each opponent's library, pausing across
`Pending.chooseReplacement` and logging per opponent only when at least one
card arrived in `.exile` (or the library already had at most one card). -/
partial def exileOpponentLibrariesLoop (g : Game) (remainingOpps : Array PlayerId)
    (curOpp : Option PlayerId := none) (curIds : Array ObjectId := #[])
    (movedAnyForCur : Bool := false)
    (pendingId : Option ObjectId := none)
    (keepCount : Nat := 1) (faceDown : Bool := false) : Game := Id.run do
  if g.sbaPaused then
    return g.chainWork
      (.finishPostStep (.exileOpponentLibrariesLoop remainingOpps curOpp curIds movedAnyForCur pendingId keepCount faceDown))
  let mut g := g
  let mut opps := remainingOpps
  let mut cOpp := curOpp
  let mut ids := curIds
  let mut anyMoved := movedAnyForCur
  let logFor (g : Game) (pid : PlayerId) : String :=
    if keepCount == 1 && !faceDown then
      s!"All but the bottom card of {g.playerName pid}'s library are exiled"
    else
      let suffix := if faceDown then " face down" else ""
      let noun := if keepCount == 1 then "card" else s!"{keepCount} cards"
      s!"All but the bottom {noun} of {g.playerName pid}'s library are exiled{suffix}"
  if let some pid := pendingId then
    if (g.followMovedToZone? pid (· == .exile)).isSome then
      anyMoved := true
  while true do
    match cOpp with
    | none =>
      match opps[0]? with
      | none => return g
      | some pid =>
        opps := opps.extract 1 opps.size
        if g.stillInGame pid then
          let lib := ((g.findPlayer? pid).map (·.library)).getD #[]
          cOpp := some pid
          ids := lib.extract keepCount lib.size
          anyMoved := ids.isEmpty
    | some pid =>
      if !g.stillInGame pid then
        if anyMoved then
          g := g.logMsg (logFor g pid)
        cOpp := none
      else
        match ids[0]? with
        | none =>
          if anyMoved then
            g := g.logMsg (logFor g pid)
          cOpp := none
        | some cid =>
          ids := ids.extract 1 ids.size
          let (g', _) := g.move cid .exile none (faceDown? := if faceDown then some true else none)
          g := g'
          if g.sbaPaused then
            return g.chainWork
              (.finishPostStep (.exileOpponentLibrariesLoop opps (some pid) ids anyMoved (some cid) keepCount faceDown))
          if (g.followMovedToZone? cid (· == .exile)).isSome then
            anyMoved := true
  return g

/-- Return each still-present permanent in `remainingIds` to its owner's hand
sequentially inside an open or standalone batch, pausing on
`Pending.chooseReplacement` or `sbaPaused` (CR 611.2 / 616.1). -/
def returnPermanentsToHandLoop (g : Game) (remainingIds : Array ObjectId)
    (cause : Option EventCause := none) : Game :=
  if remainingIds.isEmpty then g
  else if remainingIds.size > 1 && g.currentBatch.isNone && !g.sbaPaused then
    g.withBatch cause fun g => g.runMoveBatch remainingIds .returnPermanentToOwnerHand cause
  else
    g.runMoveBatch remainingIds .returnPermanentToOwnerHand cause

def returnCreaturesNotOfType (g : Game) (chosen : CardSubtype) : Game :=
  let ids := (g.battlefield.filter (fun o => g.isCreature o && !g.hasSubtype o chosen)).map (·.id)
  if ids.isEmpty then g
  else
    g.withBatch none fun g =>
      g.returnPermanentsToHandLoop ids

/-- Begin a CR 701.30 clash between `actor` and `opp`: both reveal the top card of their
libraries simultaneously, winner is determined by strictly greater mana value (CR 701.30d),
and each player who revealed a card chooses in APNAP order whether to leave it on top or put
it on the bottom of their library (CR 701.30a/c). Returns `(g, outcome?)`, where `outcome?`
is `some` only when neither player revealed a card (no placement prompt needed). -/
def startClashWithOpponent (g : Game) (actor opp : PlayerId) (cause : EventCause) :
    Game × Option StepOutcome :=
  let peekTop (g0 : Game) (pid : PlayerId) : Option GameObject :=
    (g0.findPlayer? pid).bind fun pl => pl.library.back?.bind g0.findObject?
  let actorTop? := peekTop g actor
  let oppTop? := peekTop g opp
  let revealOne (g0 : Game) (pid : PlayerId) (top? : Option GameObject) : Game :=
    match top? with
    | some c =>
      let mv := g0.objectManaValue c
      (g0.record (GameEvent.revealed g0.turnNumber pid #[c.id] (cause := some cause)))
        |>.logMsg s!"{g0.playerName pid} reveals {g0.name c} (mana value {mv}) for clash (CR 701.30)"
    | none =>
      g0.logMsg s!"{g0.playerName pid}'s library is empty for clash (CR 701.30)"
  let g := revealOne (revealOne g actor actorTop?) opp oppTop?
  let (actorWon, winner?) : Bool × Option PlayerId :=
    match actorTop?, oppTop? with
    | some a, some b =>
      let ma := g.objectManaValue a
      let mb := g.objectManaValue b
      if ma > mb then (true, some actor)
      else if mb > ma then (false, some opp)
      else (false, none)
    | some _, none => (true, some actor)
    | none, some _ => (false, some opp)
    | none, none => (false, none)
  let placementQueue : Array (PlayerId × ObjectId) :=
    (g.apnapOrder.filter fun q => q == actor || q == opp).filterMap fun q =>
      let top? := if q == actor then actorTop? else oppTop?
      top?.map (q, ·.id)
  match placementQueue[0]? with
  | none =>
    let g := g.logMsg s!"{g.playerName actor} does not win the clash (CR 701.30d)"
    (g, some { clashWon := false, succeeded := false })
  | some (firstP, firstCid) =>
    let nm := ((g.findObject? firstCid).map g.name).getD "revealed card"
    let g := g.beginResolutionChoice firstP
      (.chooseOption (.clashPlacement placementQueue #[] actor actorWon cause winner?))
      s!"{g.playerName firstP} may put {nm} on the bottom of their library (CR 701.30a)"
    (g, none)

end Game
end Mtg.Engine
