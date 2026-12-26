import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Card.Counter
import Mtg.Engine.Game.Entering
import Mtg.Engine.Game.Tokens

/-!
# Pumps, grants, and counters (CR 613.4c / 122)

Until-end-of-turn pumps and keyword grants, +1/+1 counters and amass
(CR 701.47), finality counters, hand-size effects, improvise
(CR 702.126).
-/

namespace Mtg.Engine
namespace Game

/-- Until-end-of-turn +P/+T on `o` (CR 613.4c / 611.2a). `trample` also grants
trample until end of turn (e.g. Oliphaunt). -/
def pumpPermanent (g : Game) (o : GameObject) (p t : Int) (trample := false) : Game :=
  let g :=
    if trample then
      g.withBatch none fun g =>
        let g := g.createEffect (.pump o.id p t)
        g.createEffect (.keywordsUntilEot o.id #[Keyword.trample])
    else
      g.createEffect (.pump o.id p t)
  let gain := if trample then " and gains trample" else ""
  g.logMsg s!"{g.name o} gets {signedStat p}/{signedStat t}{gain} until end of turn"

/-- Grant each keyword in `kws` until end of turn, re-reading `o` after each. -/
def grantUntilEotKeywords (g : Game) (o : GameObject) (kws : List KeywordAbility) : Game :=
  g.withBatch none fun g =>
    kws.foldl (fun g kw =>
      if (g.findObject? o.id).isSome then g.createEffect (.keywordsUntilEot o.id #[kw])
      else g) g

/-- Grant `k` until end of turn and log the standard “gains … until end of turn”. -/
def grantUntilEotLogged (g : Game) (o : GameObject) (k : Array KeywordAbility) : Game :=
  (g.createEffect (.keywordsUntilEot o.id k))
    |>.logMsg s!"{g.name o} gains {KeywordAbility.joinedAnd k} until end of turn"

/-- Grant `k` to `o` until end of turn, logged. -/
def grantKeywordsUntilEot (g : Game) (o : GameObject) (k : Array KeywordAbility) : Game :=
  if k.isEmpty then g else g.grantUntilEotLogged o k

/-- Ask `p` which of `options` the permanent `id` gains until end of turn. -/
def beginChooseKeyword (g : Game) (p : PlayerId) (id : ObjectId) (options : Array KeywordAbility) : Game :=
  match g.findObject? id with
  | some o =>
    if !o.isOnBattlefield then g
    else
      let names := String.intercalate ", " (options.toList.map fun k => ToOracle.toOracle {} k)
      g.beginResolutionChoice p (.chooseOption (.keyword id options))
        s!"{g.playerName p} chooses {names} for {g.name o}"
  | none => g

/-- Set base P/T, optional creature types, and keywords until end of turn. -/
def setUntilEotForm (g : Game) (o : GameObject) (pt : Int × Int)
    (kws : Array KeywordAbility) (msg : String)
    (types : Option (Array CardSubtype) := none)
    (additionalCreature := false) (additionalArtifact := false)
    (pumpPerArtifact := false) : Game :=
  g.withBatch none fun g =>
    let g := g.createEffect (.setBasePTUntilEot o.id pt)
    let g :=
      match types with
      | some subs => g.createEffect (.replacedCreatureTypesUntilEot o.id subs)
      | none => g
    let g := if !kws.isEmpty then g.createEffect (.keywordsUntilEot o.id kws) else g
    let g := if additionalCreature then g.createEffect (.additionalCreature o.id true) else g
    let g := if additionalArtifact then g.createEffect (.additionalArtifactUntilEot o.id) else g
    let g := if pumpPerArtifact then g.createEffect (.pumpPerArtifactUntilEot o.id) else g
    g.logMsg msg

/-- Static rule preventing `o` from untapping during its controller's untap step
(CR 502.3; e.g. Enchanted River's Grasp, Infinite Coursework). -/
def hostSkipsUntapStep (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule (.cantUntap tid _) (.untilControllersNextUntap _) =>
      tid == o.id && g.durationActive (.untilControllersNextUntap tid)
    | _ => false) ||
  g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
    match r with
    | .game (.doesntUntapDuringUntapStep rs unlessCond?) =>
      g.ruleScopeMatches src srcCtrl o outerScope? rs &&
        !(unlessCond?.any fun u =>
          let hostCtrl := (g.controllerOf o).getD o.owner
          let uEnv : EvalEnv := {
            controller := srcCtrl
            sourceId := some src.id
            triggerPlayers := #[(.actor, hostCtrl)]
          }
          EvalExpr.evalCondition g uEnv u)
    | _ => false

/-- Timestamp-ordered maximum hand size (CR 613.7a; MSH 184 / 376; Jin-Gitaxias MUL).
`none` is "no maximum"; relative deltas (`maxHandSizeDelta`) adjust a numeric limit
clamped at 0 and leave `none` ("no maximum hand size") unchanged. -/
def effectiveMaxHandSize (g : Game) (p : PlayerId) : Option Nat :=
  let entries : Array ((Nat × Nat) × Sum (Option Nat) Int) :=
    g.battlefield.foldl (fun acc o =>
      let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
      (g.evalLayer6 o).staticsWithTs.foldl (fun acc (ab, ts) =>
        let pushRules (acc : Array ((Nat × Nat) × Sum (Option Nat) Int)) (cond? : Option Condition)
            (r : RuleModification) : Array ((Nat × Nat) × Sum (Option Nat) Int) :=
          if !cond?.all (EvalExpr.evalCondition g env) then acc
          else
            r.flatten.foldl (fun acc rm =>
              match rm with
              | .player (.maxHandSize who limit?) =>
                if EvalExpr.matchesPlayerFilter g env who p then acc.push (ts, .inl limit?) else acc
              | .player (.maxHandSizeDelta who delta) =>
                if EvalExpr.matchesPlayerFilter g env who p then acc.push (ts, .inr delta) else acc
              | .player (.maxHandSizeExpr who valExpr) =>
                if EvalExpr.matchesPlayerFilter g env who p then
                  let v := EvalExpr.evalValue g env valExpr
                  acc.push (ts, .inl (some (if v < 0 then 0 else v.toNat)))
                else acc
              | _ => acc) acc
        match ab with
        | .ruleModifying cond? r => pushRules acc cond? r
        | .continuous cond? _ mod =>
          mod.flatten.foldl (fun acc m =>
            match m with
            | .applyRule r => pushRules acc cond? r
            | _ => acc) acc
        | _ => acc) acc) #[]
  let effEntries : Array ((Nat × Nat) × Sum (Option Nat) Int) := Id.run do
    let mut acc := entries
    for h : i in [0:g.activeEffects.size] do
      let (eid, eff) := g.activeEffects[i]'h.upper
      match eff with
      | .playerRule q (.maxHandSize limit?) d =>
        if q == p && g.durationActive d then
          acc := acc.push (g.effectTimestamp eid i, .inl limit?)
      | _ => pure ()
    return acc
  let sorted :=
    effEntries.qsort (fun a b =>
      decide (a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2)))
  sorted.foldl (fun cur (_, mod) =>
    match mod with
    | .inl maxHs => maxHs
    | .inr delta =>
      match cur with
      | none => none
      | some n =>
        let next := Int.ofNat n + delta
        some (if next ≤ 0 then 0 else next.toNat))
    (((g.findPlayer? p).map (·.maxHandSize)).getD (some 7))

/-- Reduce generic mana in `cost` by `n` (improvise taps artifacts for {1}). -/
def improviseReduce (cost : ManaCost) (n : Nat) : ManaCost :=
  cost.reduceGeneric n

/-- Whether `face` (or `spellObj?` on the stack) has improvise after Layer 6
continuous grants/removals (CR 702.126 / 613.1f). -/
def spellHasImprovise (g : Game) (face : CardDef) (caster : PlayerId)
    (spellObj? : Option GameObject := none) : Bool :=
  let spellObj : GameObject :=
    match spellObj? with
    | some obj =>
      let isFaceDown := face.name == "" || (obj.zone != .exile && obj.status.faceDown)
      { obj with
        printed := face
        zone := .stack
        controller := some caster
        status := { obj.status with faceDown := isFaceDown } }
    | none =>
      let isFaceDown := face.name == ""
      { id := noSourceSentinelId
        owner := caster
        controller := some caster
        zone := .stack
        printed := face
        status := { faceDown := isFaceDown } }
  KeywordAbility.hasSimple (g.currentKeywords spellObj) .improvise

/-- Tap untapped artifacts you control for improvise. Each pays {1}. -/
def tapArtifactsForImprovise (g : Game) (p : PlayerId) (ids : Array ObjectId) :
    Except String Game := do
  let cause := some (EventCause.costPayment .tap p (g.proposedSpell.map (·.spellId)))
  let g ← g.withBatchM cause fun g => do
    let mut g := g
    let mut seen : Array ObjectId := #[]
    for id in ids do
      if seen.contains id then
        throw "An artifact cannot be tapped twice for the same improvise payment"
      seen := seen.push id
      let some o := g.findObject? id | throw "no such object"
      if !(o.isOnBattlefield && g.isArtifact o && g.controlledBy o p) then
        throw s!"{g.name o} is not an artifact you control"
      if o.status.tapped then
        throw s!"{g.name o} is already tapped"
      g := g.becomeTapped o (cause := cause)
    return g
  return g.logMsg s!"{g.playerName p} taps {ids.size} artifact(s) for improvise"

/-- Put `n` counters of `kind` on `o`. Burden counters keep the total in the log. -/
def addCounters (g : Game) (o : GameObject) (kind : CounterKind) (n : Nat := 1)
    (entersWith := false) (byPlayer : Option PlayerId := none)
    (cause : Option EventCause := none) : Game :=
  let logKind : PutCounterLog :=
    if entersWith then .entersWith
    else if kind == .burden then .getsWithTotal
    else .gets
  g.putCountersCore o.id kind n (byPlayer := byPlayer) (cause := cause)
    (log? := some logKind) (entersWith := entersWith)

/-- Log and optionally attach `attach` once `finishAmassOn`'s counter placement finishes. -/
private def finishAmassOnPost (g : Game) (controller : PlayerId) (armyId : ObjectId)
    (subtype : CardSubtype) (n : Nat) (attach : Option ObjectId := none)
    (cause : Option EventCause := none) : Game :=
  let armyName := (g.findObject? armyId).map g.name |>.getD "Army"
  let g := g.logMsg
    s!"{g.playerName controller} amasses {subtype}s {n} ({armyName} is the amassed Army)"
  match attach with
  | none => g
  | some sid =>
    match g.findObject? sid, g.findObject? armyId with
    | some src, some army =>
      if src.isOnBattlefield && army.isOnBattlefield &&
          (!g.isEquipment src || g.canAttachEquipmentTo src army) then
        g.attachSourceTo src army (cause := cause)
      else g
    | _, _ => g

/-- Put the amass counters and subtype on `armyId`. -/
def finishAmassOn (g : Game) (controller : PlayerId) (armyId : ObjectId)
    (subtype : CardSubtype) (n : Nat) (attach : Option ObjectId := none)
    (stage : AmassStage := .putCounters) (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    g.chainWork (.finishAmassOn controller armyId subtype n attach stage cause)
  else if stage == .postCounters then
    g.finishAmassOnPost controller armyId subtype n attach cause
  else
    match g.findObject? armyId with
    | none => g.logMsg "That Army is no longer on the battlefield"
    | some army =>
      if !army.isOnBattlefield || !g.controlledBy army controller || !g.hasSubtype army .army then
        g.logMsg "That Army is no longer on the battlefield"
      else
        let (g, cause) : Game × Option EventCause :=
          match cause with
          | some c => (g, some c)
          | none =>
            match g.currentResolvingContext? with
            | some (src, ctrl) =>
              let (g, c) := g.allocDelayedCause (ctrl.orElse (fun _ => some controller)) src
              (g, some c)
            | none => (g, none)
        let g :=
          if g.hasSubtype army subtype then g
          else g.createEffect (.additionalSubtype army.id subtype) (cause := cause)
        let army := (g.findObject? army.id).getD army
        let g := g.addPlusOnePlusOneTo army n (cause := cause)
        if g.sbaPaused then
          g.chainWork (.finishAmassOn controller armyId subtype n attach .postCounters cause)
        else
          g.finishAmassOnPost controller armyId subtype n attach cause

/-- Finish a freshly-created Army amass once `createToken` completes (synchronously
or after a `Pending.chooseReplacement` pause). When `multiplyTokenCreation`
created multiple Army tokens (CR 614.6 / 701.47a), prompts `controller` to
choose which Army to amass rather than hardcoding the first token. -/
def finishFreshAmass (g : Game) (controller : PlayerId) (subtype : CardSubtype)
    (n : Nat) (attach : Option ObjectId) (cause : Option EventCause := none)
    (startEventIdx : Nat := 0) : Game :=
  let createdIds := g.tokensCreatedSince startEventIdx
  let freshArmies :=
    (g.permanentsOf controller).filter (fun o =>
      createdIds.contains o.id && g.hasSubtype o .army)
  if freshArmies.size > 1 then
    let g := freshArmies.foldl (fun acc o => acc.afterPermanentEntersInBatch o) g
    let g := g.logMsg s!"the amassed Army entered as a 0/0 creature"
    let ids := freshArmies.map (fun (o : GameObject) => o.id)
    let g :=
      g.beginResolutionChoice controller
        (.chooseObjects {
          candidates := ids
          prompt := s!"choose an Army to amass {subtype}s {n}"
          policy := .range 1 1 false
          defaultPick := .newest
          action := .amassArmy subtype n attach
          liveZone? := some .battlefield
          autoResolveOnSingle := true })
        s!"{g.playerName controller} chooses an Army to amass"
    match cause with
    | some c => g.change (.stashedCause (some c))
    | none => g
  else
    match freshArmies[0]? with
    | none => g
    | some army =>
      let g := freshArmies.foldl (fun acc o => acc.afterPermanentEnters o) g
      let g := g.logMsg s!"the amassed Army entered as a 0/0 creature"
      g.finishAmassOn controller army.id subtype n attach (cause := cause)

/-- Amass `subtype` `n`, choosing which Army when `controller` controls more
than one (CR 701.47). -/
def amass (g : Game) (controller : PlayerId) (subtype : CardSubtype) (n : Nat)
    (attach : Option ObjectId := none)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    g.chainWork (.amass controller subtype n attach cause)
  else
  let (g, cause) : Game × Option EventCause :=
    match cause with
    | some c => (g, some c)
    | none =>
      match g.currentResolvingContext? with
      | some (src, ctrl) =>
        let (g, c) := g.allocDelayedCause (ctrl.orElse (fun _ => some controller)) src
        (g, some c)
      | none => (g, none)
  let armies := (g.permanentsOf controller).filter (fun o => g.hasSubtype o .army)
  if armies.size > 1 then
    let ids := armies.map (fun (o : GameObject) => o.id)
    let g :=
      g.beginResolutionChoice controller
        (.chooseObjects {
          candidates := ids
          prompt := s!"choose an Army to amass {subtype}s {n}"
          policy := .range 1 1 false
          defaultPick := .newest
          action := .amassArmy subtype n attach
          liveZone? := some .battlefield
          autoResolveOnSingle := true })
        s!"{g.playerName controller} chooses an Army to amass"
    match cause with
    | some c => g.change (.stashedCause (some c))
    | none => g
  else
    match armies[0]? with
    | some army =>
      g.finishAmassOn controller army.id subtype n attach (cause := cause)
    | none =>
      let startEventIdx := g.events.size
      let (g, _) := g.createToken controller (armyToken subtype) (cause := cause)
      if g.sbaPaused then
        g.chainWork (.finishFreshAmass controller subtype n attach cause startEventIdx)
      else
        g.finishFreshAmass controller subtype n attach (cause := cause) (startEventIdx := startEventIdx)

/-- Amass Goblins `n` (CR 701.47). -/
def amassGoblins (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option EventCause := none) : Game :=
  g.amass controller .goblin n (cause := cause)

/-- Amass Orcs `n` (CR 701.47). -/
def amassOrcs (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option EventCause := none) : Game :=
  g.amass controller .orc n (cause := cause)

/-- Amass Zombies `n` (CR 701.47). -/
def amassZombies (g : Game) (controller : PlayerId) (n : Nat)
    (cause : Option EventCause := none) : Game :=
  g.amass controller .zombie n (cause := cause)

/-- Until-end-of-turn “can't be blocked” (CR 509.1b / 611.2a). -/
def grantCantBeBlockedThisTurn (g : Game) (o : GameObject) : Game :=
  let g := g.createEffect (.cantBeBlockedUntilEot o.id)
  g.logMsg s!"{g.name o} can't be blocked this turn"

def grantTypeCostLessThisTurn (g : Game) (p : PlayerId) (ty : CardType) (n : Nat) : Game :=
  g.createEffect (.typeSpellCostLessThisTurn p ty n)
    |>.logMsg s!"{ty} spells {g.playerName p} casts this turn cost \{{n}} less"

def grantSupertypeCostLessThisTurn (g : Game) (p : PlayerId) (s : Supertype) (n : Nat) : Game :=
  g.createEffect (.supertypeSpellCostLessThisTurn p s n)
    |>.logMsg s!"{s} spells {g.playerName p} casts this turn cost \{{n}} less"

partial def finishProliferateEachKind (g : Game) (controller : PlayerId)
    (targetId : ObjectId) (remainingKinds : Array CounterKind)
    (hasPlusOne : Bool) (effCause : EventCause) : Game :=
  if hasPlusOne then
    let g :=
      match g.findObject? targetId with
      | some o => g.addPlusOnePlusOneTo o 1 (byPlayer := some controller) (cause := some effCause)
      | none => g
    if g.sbaPaused then
      g.chainWork (.finishProliferateEachKind controller targetId remainingKinds false effCause)
    else
      g.finishProliferateEachKind controller targetId remainingKinds false effCause
  else
    match remainingKinds[0]? with
    | some kind =>
      let restKinds := remainingKinds.extract 1 remainingKinds.size
      let g := g.recordPutCounters targetId kind 1 (byPlayer := some controller) (cause := some effCause)
      if g.sbaPaused then
        g.chainWork (.finishProliferateEachKind controller targetId restKinds false effCause)
      else
        g.finishProliferateEachKind controller targetId restKinds false effCause
    | none =>
      let g := g.syncImpendingNotACreature targetId (cause := some effCause)
      let oName := ((g.findObject? targetId).map g.name).getD "permanent"
      (g.record (GameEvent.proliferated g.turnNumber controller (permanents := #[targetId]) (cause := some effCause))).logMsg
        s!"{oName} gets another counter of each kind"

end Game
end Mtg.Engine
