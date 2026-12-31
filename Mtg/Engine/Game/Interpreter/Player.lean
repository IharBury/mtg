import Mtg.Engine.Game.CastExtras
import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.Designations
import Mtg.Engine.Game.Interpreter.MoveZoneHelpers
import Mtg.Engine.Game.LibrarySearch
import Mtg.Engine.Game.Phasing
import Mtg.Engine.Game.ResolutionEffects
import Mtg.Engine.Game.ResolutionHelpers
import Mtg.Engine.Game.SacrificeDiscard

/-!
# Interpreter Action Family 6: `player`

Player actions including draw, discard, scry/surveil, explore, discover,
library inspection, library search, and reveal loops.
-/

namespace Mtg.Engine
namespace Game

/-! ### Action Family 6: `player` -/

/-- CR 614.1a / 701.44 (*Twists and Turns* ruling 12655): count active `replaceExploreScry`
static replacements applying to `explorer`. Each active copy causes a separate scry 1 before
the explore takes place. -/
def exploreScryCount (g : Game) (explorer : GameObject) : Nat :=
  g.battlefieldAndEmblems.foldl (fun acc src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    if !g.stillInGame srcCtrl then acc
    else
      (g.staticAbilities src).foldl (fun a ab =>
        let hits :=
          ab.anyReplacement fun cond? spec =>
            match spec with
            | .replaceExploreScry subj =>
              cond?.all (g.evalStaticCondFull src srcCtrl) &&
                match subj with
                | .self => explorer.id == src.id
                | .matching sc => g.matchesStaticScopeFull src srcCtrl explorer sc
            | _ => false
        if hits then a + 1 else a) acc) 0

/-- Execute CR 701.44a/c & CR 400.3 Explore for `explorer?` (live permanent or LKI),
applying *Twists and Turns* `replaceExploreScry` when `!skipScry` and emitting
`PermanentEvent.explored` with the revealed card's LKI snapshot (or `none` on empty library). -/
def execExploreOne (g : Game) (ctx : InterpCtx) (explorer? : Option GameObject)
    (explorerLki? : Option EventObject) (cause : EventCause) (skipScry : Bool := false) :
    Game × Option InterpCont :=
  let explorerCtrl :=
    match explorer? with
    | some o => (g.controllerOf o).getD ctx.controller
    | none =>
      (explorerLki?.bind (fun eo => eo.controller.orElse (fun _ => some eo.owner))).getD ctx.controller
  let explorerForRepl? : Option GameObject :=
    explorer?.orElse fun _ => explorerLki?.map Game.lkiEventObjectAsGameObject
  let explorerSnap : EventObject :=
    match explorer? with
    | some o => g.snapshot o
    | none =>
      explorerLki?.getD { id := none, owner := explorerCtrl, controller := some explorerCtrl, zone := .battlefield }
  if !g.stillInGame explorerCtrl then (g, none)
  else
    let scryCopies : Nat :=
      if skipScry then 0
      else match explorerForRepl? with
        | some eo => g.exploreScryCount eo
        | none => 0
    if scryCopies > 0 then
      let oid := (explorer?.map (·.id)).orElse (fun _ => explorerLki?.bind (·.id)) |>.getD ⟨0⟩
      let g1 := g.beginScry explorerCtrl 1
      (g1, some (.ext (.afterExploreScry oid explorerLki? (scryCopies - 1) cause)))
    else
    match g.findPlayer? explorerCtrl with
    | none => (g, none)
    | some explorerPl =>
      let lib := explorerPl.library
      match lib.back? with
      | none =>
        let g := g.logMsg s!"{explorerPl.name} explores (empty library)"
        let g :=
          match explorer? with
          | some o =>
            if o.isOnBattlefield then
              g.addPlusOnePlusOneTo o 1 (byPlayer := some explorerCtrl) (cause := some cause)
            else g
          | none => g
        let g := g.record (GameEvent.explored g.turnNumber explorerSnap explorerCtrl none cause)
        (g, none)
      | some top =>
        match g.findObject? top with
        | none => (g, none)
        | some card =>
          let cName := g.name card
          let cardSnap := g.snapshot card
          let g := g.record (GameEvent.revealed g.turnNumber explorerCtrl #[top]
            (cause := some cause))
          let g := g.record (GameEvent.explored g.turnNumber explorerSnap explorerCtrl (some cardSnap) cause)
          if g.isLand card then
            let destOwner := card.owner
            let (g, _) := g.move top (.hand destOwner) none (cause := some cause)
            if g.sbaPaused then
              (g, some (.exploreAfterLandMove explorerCtrl top destOwner cName))
            else if (g.followMovedToZone? top (· == .hand destOwner)).isSome then
              let destDesc :=
                if destOwner == explorerCtrl then "their hand"
                else s!"{g.playerName destOwner}'s hand"
              (g.logMsg s!"{explorerPl.name} explores and puts {cName} into {destDesc}", none)
            else (g, none)
          else
            let g := g.logMsg s!"{explorerPl.name} explores and reveals {cName}"
            let g :=
              match explorer? with
              | some o =>
                if o.isOnBattlefield then
                  g.addPlusOnePlusOneTo o 1 (byPlayer := some explorerCtrl) (cause := some cause)
                else g
              | none => g
            if g.sbaPaused then
              (g, some (.exploreOfferGraveyard explorerCtrl top (some cause)))
            else
              (g.offerExploreMayGraveyard explorerCtrl top (cause := some cause), none)

/-- CR 614.5 / 701.44 (*Topography Tracker*): count active `replaceExploreDouble` static
replacements applying to `explorer`, returning `2^k` explore occurrences. -/
def exploreDoubleCount (g : Game) (explorer : GameObject) : Nat :=
  let doublers : Nat :=
    g.battlefieldAndEmblems.foldl (fun acc src =>
      let srcCtrl := (g.controllerOf src).getD src.owner
      if !g.stillInGame srcCtrl then acc
      else
        (g.staticAbilities src).foldl (fun a ab =>
          let hits :=
            ab.anyReplacement fun cond? spec =>
              match spec with
              | .replaceExploreDouble subj =>
                cond?.all (g.evalStaticCondFull src srcCtrl) &&
                  match subj with
                  | .self => explorer.id == src.id
                  | .matching sc => g.matchesStaticScopeFull src srcCtrl explorer sc
              | _ => false
          if hits then a + 1 else a) acc) 0
  Nat.pow 2 doublers

/-- Pause-safe multi-creature CR 701.44 Explore loop. Runs all remaining
*Topography Tracker* repeats for `current?` together (tracking the remaining
count in the continuation rather than materializing a `2^k` array), then
prompts the next controller in APNAP order to choose which remaining creature
explores next whenever they control two or more creatures in `remainingPool`
(LCC ruling 12416). -/
def execExploreLoopStep (g : Game) (ctx : InterpCtx)
    (current? : Option (ObjectId × Nat)) (remainingPool : Array ObjectId)
    (cause : EventCause) (baseTimes : Nat := 1) : Game × Array InterpCont := Id.run do
  let mut g := g
  let mut cur? := current?
  let mut pool := remainingPool
  repeat do
    match cur? with
    | some (_, 0) =>
      cur? := none
    | some (oid, rem + 1) =>
      let explorer? := (g.findObject? oid).filter (·.isOnBattlefield)
      let explorerLki? := if explorer?.isNone then g.lastKnownBefore? oid else none
      if explorer?.isNone && explorerLki?.isNone then
        cur? := none
      else
        let prevPending := g.pending
        let prevRandom := g.afterRandom
        let (g', cont?) := execExploreOne g ctx explorer? explorerLki? cause
        g := g'
        let openedPause :=
          g.sbaPaused ||
          (g.pending != prevPending && g.pending != .none) ||
          (g.afterRandom != prevRandom && g.afterRandom != .none)
        if openedPause || cont?.isSome then
          let nextCur? := if rem > 0 then some (oid, rem) else none
          let mut cs : Array InterpCont := #[]
          if nextCur?.isSome || !pool.isEmpty then
            cs := cs.push (.afterExploreLoop nextCur? pool cause baseTimes)
          if let some c := cont? then cs := cs.push c
          return (g, cs)
        else
          cur? := if rem > 0 then some (oid, rem) else none
    | none =>
      let livePool := pool.filter fun id =>
        (g.findObject? id).any (·.isOnBattlefield)
      if livePool.isEmpty then
        match pool[0]? with
        | none => return (g, #[])
        | some oid =>
          pool := pool.extract 1 pool.size
          match g.lastKnownBefore? oid with
          | none => pure ()
          | some eo =>
            let reps := baseTimes * g.exploreDoubleCount (lkiEventObjectAsGameObject eo)
            cur? := some (oid, reps)
      else
        let apnap := g.apnapOrder
        let nextCtrl : PlayerId :=
          (apnap.find? fun pid =>
            livePool.any fun id => (g.findObject? id).any (fun o => (g.controllerOf o).getD o.owner == pid))
            |>.getD ((livePool[0]?.bind g.findObject?).map (fun o => (g.controllerOf o).getD o.owner) |>.getD ctx.controller)
        let ctrlIds := livePool.filter fun id =>
          (g.findObject? id).any (fun o => (g.controllerOf o).getD o.owner == nextCtrl)
        if ctrlIds.size ≤ 1 then
          match ctrlIds[0]? with
          | none => return (g, #[])
          | some oid =>
            pool := pool.filter (· != oid)
            let reps := baseTimes * (match g.findObject? oid with
              | some o => g.exploreDoubleCount o
              | none => 1)
            cur? := some (oid, reps)
        else
          let g1 := g.beginResolutionChoice nextCtrl
            (.chooseObjects {
              candidates := ctrlIds
              prompt := "choose which creature explores next"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .chooseNextExplorer pool cause
              liveZone? := some .battlefield
            })
            s!"{g.playerName nextCtrl} chooses which creature explores next"
          return (g1, #[])

/-- Pause-safe multi-creature CR 701.50 Connive loop. Pauses cleanly whenever
an earlier creature's draw or discard opens `g.pending` (including
`Pending.resolutionChoice` for connive discard or Abundance `replaceDraw`)
or `g.sbaPaused`, preventing `g.conniveSource` or `g.pending` clobbering. -/
def execConniveLoopStep (g : Game) (remaining : Array (PlayerId × ObjectId))
    (count : Nat := 1) : Game × Array InterpCont := Id.run do
  let mut g := g
  for i in [0:remaining.size] do
    if let some (fallbackCtrl, oid) := remaining[i]? then
      let rem := remaining.extract (i + 1) remaining.size
      let ctrl : PlayerId :=
        match g.findObject? oid with
        | some cur =>
          if cur.isOnBattlefield then (g.controllerOf cur).getD fallbackCtrl
          else fallbackCtrl
        | none =>
          match g.lastKnownBefore? oid with
          | some lki => (lki.controller.orElse (fun _ => some lki.owner)).getD fallbackCtrl
          | none => fallbackCtrl
      if g.stillInGame ctrl then
        g := g.applyConnive ctrl (some oid) count
        if (g.pending != .none || g.sbaPaused) && !rem.isEmpty then
          return (g, #[.afterConniveLoop rem count])
  return (g, #[])

/-- Pause-safe multi-player CR 701.47 Amass loop. Pauses cleanly whenever a
player's amass opens `Pending.resolutionChoice` (e.g. `ObjectChoiceAction.amassArmy`
when they control more than one Army) or `g.sbaPaused`, preventing `g.pending`
or `g.stashedCause` from being clobbered by subsequent players. -/
def execAmassLoopStep (g : Game) (remainingPids : Array PlayerId)
    (subtype : CardSubtype) (n : Nat) (cause : EventCause) :
    Game × Array InterpCont := Id.run do
  let mut g := g
  for i in [0:remainingPids.size] do
    if let some p := remainingPids[i]? then
      let rem := remainingPids.extract (i + 1) remainingPids.size
      if g.stillInGame p then
        g := g.amass p subtype n (cause := some cause)
        if (g.pending != .none || g.sbaPaused) && !rem.isEmpty then
          return (g, #[.afterAmassLoop rem subtype n cause])
  return (g, #[])

/-- Filter evaluated player IDs to living players and order multi-player lists
in APNAP order (CR 101.4 / 805.6–7). -/
def apnapLivingPlayers (g : Game) (rawPids : Array PlayerId) : Array PlayerId :=
  let living := rawPids.filter g.stillInGame
  if living.size > 1 then g.apnapOrder.filter living.contains
  else living

/-- Phase 1 of CR 106.4 / CR 106.13: empty the mana pool of every living player
in `fromPlayers`, recording `GameEvent.manaEmptied` for each non-empty pool and
returning the exact `ManaUnit`s lost in order. -/
def emptyPlayerManaPools (g : Game) (fromPlayers : Array PlayerId)
    (cause : EventCause) : Game × Array ManaUnit :=
  fromPlayers.foldl (fun (acc : Game × Array ManaUnit) p =>
    let (g, lost) := acc
    if !g.stillInGame p then (g, lost)
    else
      let pool := ((g.findPlayer? p).map (·.manaPool)).getD {}
      if pool.isEmpty then (g, lost)
      else
        let units := pool.toUnits
        let g' :=
          (g.record (GameEvent.manaEmptied g.turnNumber p units false (cause := some cause)))
            |>.logMsg s!"{g.playerName p} loses all unspent mana"
        (g', lost ++ units)) (g, #[])

/-- Phase 2 of CR 106.13: put the exact `lostUnits` emptied from the losing
player(s) into each living player in `toPlayers`'s mana pool verbatim without
altering producing-source provenance, spending restrictions, spell riders, or
step-retention flags. -/
def addTransferredMana (g : Game) (toPlayers : Array PlayerId)
    (lostUnits : Array ManaUnit) (cause : EventCause) : Game :=
  if lostUnits.isEmpty then g
  else
    toPlayers.foldl (fun g q =>
      if !g.stillInGame q then g
      else
        (g.record (GameEvent.manaAdded g.turnNumber q lostUnits (cause := some cause)))
          |>.logMsg s!"{g.playerName q} adds the mana lost this way") g

/-- CR 106.13: empty all unspent mana from living players in `fromPlayers` and
put the exact mana lost this way into living players in `toPlayers`'s mana pool(s)
within a single atomic event batch. Preserves which permanents, spells, and/or
abilities produced that mana as well as every spending restriction and additional
effect associated with it (including when `fromPlayers` and `toPlayers` overlap or
name the same player). -/
def loseAndTransferUnspentMana (g : Game) (fromPlayers toPlayers : Array PlayerId)
    (cause : EventCause) : Game × Array ManaUnit :=
  let livingFrom := apnapLivingPlayers g fromPlayers
  let hasAnyMana := livingFrom.any fun p =>
    ((g.findPlayer? p).map (!·.manaPool.isEmpty)).getD false
  if !hasAnyMana then (g, #[])
  else
    let livingTo := apnapLivingPlayers g toPlayers
    g.withBatchCoreReturn (some cause) fun g =>
      let (g1, lostUnits) := g.emptyPlayerManaPools livingFrom cause
      let g2 := g1.addTransferredMana livingTo lostUnits cause
      (g2, lostUnits)

/-- Pause-safe APNAP draw loop for `PlayerOp.discardHandThenDrawDelta` (Dark Deal,
CR 101.4 / 121.2). -/
def execDiscardHandDrawLoopStep (g : Game) (remaining : Array (PlayerId × Nat))
    (cause : EventCause) : Game × Array InterpCont := Id.run do
  let mut g := g
  for i in [0:remaining.size] do
    if let some (p, n) := remaining[i]? then
      let rem := remaining.extract (i + 1) remaining.size
      if n > 0 && g.stillInGame p then
        g := g.draw p n (cause := some cause)
        if (g.pending != .none || g.sbaPaused) && !rem.isEmpty then
          return (g, #[.afterDiscardHandDrawLoop rem cause])
  return (g, #[])

/-- Compute each living player's actual discarded count since `startEventIdx`, apply
`delta` (clamped at 0; Dark Deal ruling 4854), and start the APNAP draw loop. -/
def finishDiscardHandThenDrawDelta (g : Game) (pids : Array PlayerId) (delta : Int)
    (startEventIdx : Nat) (cause : EventCause) : Game × Array InterpCont :=
  let counts : Array (PlayerId × Nat) := pids.filterMap fun q =>
    if !g.stillInGame q then none
    else
      let discN : Nat :=
        (g.events.extract startEventIdx g.events.size).foldl (fun acc e =>
          match e.change with
          | .rules (.zone (.moved _ _ _ _ .discard (some actor) _ _)) =>
            if actor == q then acc + 1 else acc
          | _ => acc) 0
      let raw : Int := Int.ofNat discN + delta
      let drawN : Nat := if raw > 0 then raw.toNat else 0
      if drawN > 0 then some (q, drawN) else none
  if counts.isEmpty then (g, #[])
  else execDiscardHandDrawLoopStep g counts cause

/-- Pause-safe multi-player APNAP CR 701.22 Scry loop. -/
def execScryLoopStep (g : Game) (remainingPids : Array PlayerId) (n : Nat) :
    Game × Array InterpCont := Id.run do
  let mut g := g
  for i in [0:remainingPids.size] do
    if let some p := remainingPids[i]? then
      let rem := remainingPids.extract (i + 1) remainingPids.size
      if g.stillInGame p then
        g := g.beginScry p n
        if (g.pending != .none || g.sbaPaused) && !rem.isEmpty then
          return (g, #[.afterScryLoop rem n])
  return (g, #[])

/-- Pause-safe multi-player APNAP CR 701.25 Surveil loop. -/
def execSurveilLoopStep (g : Game) (remainingPids : Array PlayerId) (n : Nat) :
    Game × Array InterpCont := Id.run do
  let mut g := g
  for i in [0:remainingPids.size] do
    if let some p := remainingPids[i]? then
      let rem := remainingPids.extract (i + 1) remainingPids.size
      if g.stillInGame p then
        g := g.beginSurveil p n
        if (g.pending != .none || g.sbaPaused) && !rem.isEmpty then
          return (g, #[.afterSurveilLoop rem n])
  return (g, #[])

/-- Pause-safe multi-player APNAP CR 701.29a Fateseal loop. -/
def execFatesealLoopStep (g : Game) (remainingPids : Array PlayerId) (n : Nat) :
    Game × Array InterpCont := Id.run do
  let mut g := g
  for i in [0:remainingPids.size] do
    if let some p := remainingPids[i]? then
      let rem := remainingPids.extract (i + 1) remainingPids.size
      if g.stillInGame p then
        g := g.beginFateseal p n
        if (g.pending != .none || g.sbaPaused) && !rem.isEmpty then
          return (g, #[.afterFatesealLoop rem n])
  return (g, #[])

/-- Multiplicative CR 614.5 proliferate count modifier from active battlefield
`StaticReplacementSpec.modifyProliferate` abilities (e.g. Tekuthal, Inquiry Dominus). -/
def proliferateFactor (g : Game) (p : PlayerId) : Nat :=
  g.battlefieldAndEmblems.foldl (fun acc o =>
    let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
    (g.staticAbilities o).foldl (fun acc ab =>
      match ab with
      | .replacement cond? (.modifyProliferate who factor) =>
        if EvalExpr.matchesPlayerFilter g env who p && cond?.all (EvalExpr.evalCondition g env) then
          acc * factor
        else acc
      | _ => acc) acc) 1

/-- Pause-safe multi-player APNAP CR 701.34 Proliferate loop. -/
def execProliferateLoopStep (g : Game) (remainingPids : Array PlayerId) (times : Nat) :
    Game × Array InterpCont := Id.run do
  let mut g := g
  for i in [0:remainingPids.size] do
    if let some p := remainingPids[i]? then
      let rem := remainingPids.extract (i + 1) remainingPids.size
      if g.stillInGame p then
        let effTimes := times * g.proliferateFactor p
        if effTimes > 0 then
          g := (g.change (.pending (.chooseProliferate p effTimes))).logMsg
            s!"{g.playerName p} proliferates {effTimes} time(s)"
          if (g.pending != .none || g.sbaPaused) && !rem.isEmpty then
            return (g, #[.afterProliferateLoop rem times])
  return (g, #[])

/-- Pause-safe multi-player APNAP CR 701.56a Time Travel loop. -/
def execTimeTravelLoopStep (g : Game) (remainingPids : Array PlayerId) (times : Nat)
    (cause : Option EventCause := none) : Game × Array InterpCont := Id.run do
  let mut g := g
  for i in [0:remainingPids.size] do
    if let some p := remainingPids[i]? then
      let rem := remainingPids.extract (i + 1) remainingPids.size
      if g.stillInGame p && times > 0 then
        g := g.continueTimeTravel p times cause
        if (g.pending != .none || g.sbaPaused) && !rem.isEmpty then
          return (g, #[.afterTimeTravelLoop rem times])
  return (g, #[])

/-- Pause-safe multi-player `.addMana` loop prompting interactively whenever
`.oneOf`, `.combination`, or `.colorAmong` offers multiple producible mana types,
preserving restrictions, spell riders, `dontLoseUntilEot`, and `damageYou`. -/
def execAddManaLoop (g : Game) (ctx : InterpCtx) (pids : Array PlayerId)
    (out : ManaOutput) (mp : ManaProductionSpec) (cause : EventCause) :
    Game × Array InterpCont := Id.run do
  let srcObj? := ctx.sourceId.bind g.findObject?
  let chosenSub? : Option CardSubtype := srcObj?.bind (·.status.chosenCreatureType)
  let chosenColor? : Option Color := srcObj?.bind (·.status.chosenColor)
  let resolvedRest := mp.restriction.map fun r =>
    (r.resolveChosenSubtype chosenSub?).resolveChosenColor chosenColor?
  let dedup (ts : Array ManaType) : Array ManaType :=
    ts.foldl (fun acc t => if acc.contains t then acc else acc.push t) #[]
  let addFixed (g : Game) (p : PlayerId) (manaTypes : Array ManaType) : Game :=
    if manaTypes.isEmpty then g
    else
      let units := manaTypes.map fun t =>
        { mana := t, source := ctx.sourceId, restriction := resolvedRest,
          riders := mp.allRiders, keepUntilEndOfTurn := mp.dontLoseUntilEot,
          keepUntilEndOfCombat := mp.dontLoseUntilEndOfCombat : ManaUnit }
      let g := g.addManaUnits p units (cause := some cause)
      let g :=
        if mp.damageYou > 0 then
          g.dealDamageToPlayer p mp.damageYou
            (source := ctx.sourceId.bind g.damageSourceById?) (cause := some cause)
        else g
      g.logMsg s!"{g.playerName p} adds mana ({String.intercalate "" (manaTypes.toList.map toString)})"
  let formatOptions (opts : Array ManaType) : String :=
    let parts := opts.mapIdx fun i t =>
      let nm := match t with | .colored c => c.englishName.toLower | .colorless => "colorless"
      s!"{i} {nm}"
    let rSuffix := match resolvedRest with | some r => s!" ({r.label})" | none => ""
    s!"choose a color{rSuffix}: {String.intercalate ", " parts.toList}"
  let restLog := match resolvedRest with | some r => s!" ({r.label})" | none => ""
  let mut g := g
  for i in [0:pids.size] do
    if let some p := pids[i]? then
      let rem := pids.extract (i + 1) pids.size
      if g.stillInGame p then
        match out with
        | .fixed ts =>
          g := addFixed g p ts
          if mp.isFirebending then
            g := g.record (GameEvent.bent g.turnNumber p .firebend cause)
          if g.sbaPaused && !rem.isEmpty then
            return (g, #[.afterAddManaLoop rem out mp cause])
        | .oneOf rawTs n =>
          let ts := dedup rawTs
          if n > 0 && !ts.isEmpty then
            if h1 : ts.size = 1 then
              g := addFixed g p (Array.replicate n (ts[0]'(by omega)))
              if g.sbaPaused && !rem.isEmpty then
                return (g, #[.afterAddManaLoop rem out mp cause])
            else
              let addSpec : ManaAddChoiceSpec := {
                options := ts
                perPick := n
                riders := mp.allRiders
                dontLoseUntilEot := mp.dontLoseUntilEot
                dontLoseUntilEndOfCombat := mp.dontLoseUntilEndOfCombat
                damageYou := mp.damageYou
                sourceId := ctx.sourceId
                cause? := some cause
              }
              g := g.beginResolutionChoice p
                (.chooseOption (.color 1 resolvedRest (formatOptions ts) addSpec))
                s!"{g.playerName p} chooses a color for {englishNumber n} mana{restLog}"
              return (g, if rem.isEmpty then #[] else #[.afterAddManaLoop rem out mp cause])
        | .combination rawTs n =>
          let ts := dedup rawTs
          if n > 0 && !ts.isEmpty then
            if h1 : ts.size = 1 then
              g := addFixed g p (Array.replicate n (ts[0]'(by omega)))
              if g.sbaPaused && !rem.isEmpty then
                return (g, #[.afterAddManaLoop rem out mp cause])
            else
              let addSpec : ManaAddChoiceSpec := {
                options := ts
                perPick := 1
                riders := mp.allRiders
                dontLoseUntilEot := mp.dontLoseUntilEot
                dontLoseUntilEndOfCombat := mp.dontLoseUntilEndOfCombat
                damageYou := mp.damageYou
                sourceId := ctx.sourceId
                cause? := some cause
              }
              g := g.beginResolutionChoice p
                (.chooseOption (.color n resolvedRest (formatOptions ts) addSpec))
                s!"{g.playerName p} chooses the colors of {englishNumber n} mana{restLog}"
              return (g, if rem.isEmpty then #[] else #[.afterAddManaLoop rem out mp cause])
        | .distinctColors rawTs n =>
          let ts := dedup rawTs
          if n > 0 && ts.size ≥ n then
            if ts.size == n then
              g := addFixed g p ts
              if g.sbaPaused && !rem.isEmpty then
                return (g, #[.afterAddManaLoop rem out mp cause])
            else
              let addSpec : ManaAddChoiceSpec := {
                options := ts
                perPick := 1
                riders := mp.allRiders
                dontLoseUntilEot := mp.dontLoseUntilEot
                dontLoseUntilEndOfCombat := mp.dontLoseUntilEndOfCombat
                damageYou := mp.damageYou
                sourceId := ctx.sourceId
                cause? := some cause
                distinctColors := true
              }
              g := g.beginResolutionChoice p
                (.chooseOption (.color n resolvedRest (formatOptions ts) addSpec))
                s!"{g.playerName p} chooses {englishNumber n} different colors of mana{restLog}"
              return (g, if rem.isEmpty then #[] else #[.afterAddManaLoop rem out mp cause])
        | .colorAmong _ _ =>
          let ts := out.producibleTypes
          if !ts.isEmpty then
            if h1 : ts.size = 1 then
              g := addFixed g p #[ts[0]'(by omega)]
              if g.sbaPaused && !rem.isEmpty then
                return (g, #[.afterAddManaLoop rem out mp cause])
            else
              let addSpec : ManaAddChoiceSpec := {
                options := ts
                perPick := 1
                riders := mp.allRiders
                dontLoseUntilEot := mp.dontLoseUntilEot
                dontLoseUntilEndOfCombat := mp.dontLoseUntilEndOfCombat
                damageYou := mp.damageYou
                sourceId := ctx.sourceId
                cause? := some cause
              }
              g := g.beginResolutionChoice p
                (.chooseOption (.color 1 resolvedRest (formatOptions ts) addSpec))
                s!"{g.playerName p} chooses a color for one mana{restLog}"
              return (g, if rem.isEmpty then #[] else #[.afterAddManaLoop rem out mp cause])
  return (g, #[])

/-- Count how many cards among `ids` have the same mana value as at least one other
card in `ids` (`Vault 21: House Gambit` Ch III, PIP ruling). -/
def countMatchingManaValues (g : Game) (ids : Array ObjectId) : Nat :=
  let mvs : Array Nat := ids.filterMap fun id => (g.findObject? id).map g.objectManaValue
  mvs.foldl (fun acc mv => if (mvs.filter (· == mv)).size ≥ 2 then acc + 1 else acc) 0

/-- Multi-player `.reveal` loop attributing each player's `GameEvent.revealed`
event to that player and combining all revealed objects and players into a single
`StepOutcome` (pausing cleanly for interactive `count?` choices). -/
def execRevealLoopStep (g : Game) (env : EvalEnv) (_ctx : InterpCtx)
    (pids : Array PlayerId) (whoExpr : PlayerExpr) (objsExpr : ObjectExpr)
    (count? : Option ExprCountRange) (cause : EventCause)
    (accumObjs : Array ObjectId := #[]) (accumPlayers : Array PlayerId := #[]) :
    Game × Option StepOutcome × Array InterpCont := Id.run do
  let isFullHand :=
    match objsExpr with
    | .inZones (.handOf _) .anyObject | .inZones .yourHand .anyObject => true
    | _ => false
  let multiPlayer :=
    pids.size > 1 || !accumPlayers.isEmpty ||
      match whoExpr with
      | .matching .. => true
      | _ => false
  let mut g := g
  let mut objs := accumObjs
  let mut players := accumPlayers
  for i in [0:pids.size] do
    if let some p := pids[i]? then
      let rem := pids.extract (i + 1) pids.size
      if g.stillInGame p then
        match isFullHand, count? with
        | true, none =>
          let hand := g.discardableHandIds p
          g := g.revealHand p
          objs := objs ++ hand
          if !hand.isEmpty then players := players.push p
        | _, _ =>
          let rawIds : Array ObjectId :=
            if isFullHand then g.discardableHandIds p
            else
              match objsExpr with
              | .topOfLibrary pe cntExpr =>
                if multiPlayer || pe == whoExpr then
                  g.scryLookedIds p (EvalExpr.evalValue g env cntExpr).toNat
                else
                  (resolveObjectIds g env objsExpr).filter fun id =>
                    (g.findObject? id).any fun o => o.isOnBattlefield || isDiscardableCard o
              | _ =>
                let base :=
                  (resolveObjectIds g env objsExpr).filter fun id =>
                    (g.findObject? id).any fun o => o.isOnBattlefield || isDiscardableCard o
                if multiPlayer then
                  base.filter fun id => (g.findObject? id).any (·.owner == p)
                else base
          match count? with
          | none =>
            if !rawIds.isEmpty then
              g := g.record (GameEvent.revealed g.turnNumber p rawIds (cause := some cause))
              g := rawIds.foldl (fun g id =>
                match g.findObject? id with
                | some c => g.logMsg s!"{g.playerName p} reveals {g.name c}"
                | none => g) g
              objs := objs ++ rawIds
              players := players.push p
          | some cr =>
            let (lo, hi) := evalInterpCountRange g env cr
            let loEff := min lo rawIds.size
            let hiEff := min hi rawIds.size
            if rawIds.isEmpty || hiEff == 0 then
              if isFullHand then
                g := g.logMsg s!"{g.playerName p} reveals 0 card(s) (all, if fewer than {hi})"
            else if rawIds.size ≤ loEff && loEff == hiEff then
              g := g.record (GameEvent.revealed g.turnNumber p rawIds (cause := some cause))
              g := rawIds.foldl (fun g id =>
                match g.findObject? id with
                | some c => g.logMsg s!"{g.playerName p} reveals {g.name c}"
                | none => g) g
              if isFullHand then
                g := g.logMsg s!"{g.playerName p} reveals {rawIds.size} card(s) (all, if fewer than {hi})"
              objs := objs ++ rawIds
              players := players.push p
            else
              let canDecline := loEff == 0
              let prompt :=
                if canDecline then s!"may reveal up to {hiEff} card(s), or decline"
                else if loEff == hiEff then
                  if loEff == 1 then "choose a card to reveal"
                  else s!"choose {loEff} card(s) to reveal"
                else s!"choose {loEff} to {hiEff} card(s) to reveal"
              let logMsg :=
                if canDecline then s!"{g.playerName p} may reveal up to {hiEff} card(s)"
                else if loEff == hiEff then s!"{g.playerName p} chooses {loEff} card(s) to reveal"
                else s!"{g.playerName p} chooses {loEff} to {hiEff} card(s) to reveal"
              let liveObjs := rawIds.filterMap g.findObject?
              g := g.beginResolutionChoice p
                (.chooseObjects {
                  candidates := rawIds
                  prompt
                  policy := .range loEff hiEff canDecline
                  defaultPick := if loEff > 0 then .first loEff else .decline
                  action := .resumeInterp
                  liveZone? := if isFullHand then some .hand else uniformLiveZone p liveObjs
                  autoResolveOnSingle := loEff > 0 && loEff == hiEff
                })
                logMsg
              return (g, none,
                #[.onObjectsChoice (.revealObjects p cause rem whoExpr objsExpr count? objs players)])
  return (g, some {
    objects := objs, players,
    movedCount := objs.size,
    matchingManaValueCount := countMatchingManaValues g objs,
    succeeded := !objs.isEmpty || count? == some .anyNumber
  }, #[])

/-- Put `chosen` from the revealed cards onto the battlefield, then the other
revealed cards on the bottom of their owner's library in a random order. -/
def resolveRandomCreatureReveal (g : Game) (p : PlayerId) (revealed : Array ObjectId)
    (chosen : ObjectId) (cause : Option EventCause := none) : Game :=
  let stashed :=
    cause.orElse (fun _ => g.stashedCause.orElse (fun _ => revealed[0]?.bind g.lastMoveCauseOf?))
  let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
  let (g, cause) : Game × Option EventCause :=
    match stashed with
    | some c => (g, some c)
    | none =>
      let (g, c) := g.allocDelayedCause (some p)
      (g, some c)
  let rest := revealed.filter (fun id => id != chosen && (g.findObject? id).isSome)
  let libraryOwner :=
    match rest[0]?.bind g.findObject? with
    | some o => o.owner
    | none => p
  match g.findObject? chosen with
  | some _ =>
    let (g, newId) := g.putOntoBattlefield chosen p (cause := cause)
    if g.sbaPaused then
      g.chainWork
        (.finishPostStep (.enteredBattlefieldPutRestBottomRandom libraryOwner chosen rest cause))
    else
      let g :=
        match g.findObject? newId with
        | some entered =>
          if entered.isOnBattlefield then
            (g.logMsg s!"{g.name entered} enters the battlefield").afterPermanentEnters entered
          else g
        | none => g
      g.putRestOnBottomRandom libraryOwner rest (cause := cause)
  | none =>
    g.putRestOnBottomRandom libraryOwner rest (cause := cause)

def distinctSearchMoveStep (g : Game) (ctx : InterpCtx) (controller : PlayerId)
    (remainingIds : Array ObjectId) (cause : EventCause) : Game := Id.run do
  if !g.stillInGame controller then return g
  let mut g := g
  for i in [0:remainingIds.size] do
    if let some id := remainingIds[i]? then
      match g.findObject? id with
      | some o =>
        let name := g.name o
        g := g.logMsg s!"{g.playerName controller} reveals {name}"
        let (g', _) := g.move id (.hand o.owner) none (cause := some cause)
        g := g'
        if g.sbaPaused then
          let rem := remainingIds.extract (i + 1) remainingIds.size
          if !rem.isEmpty then
            g := g.chainTask (.interp {
              ctx, queue := #[], stack := #[.afterDistinctSearchMove controller rem cause] })
          return g
        if !g.stillInGame controller then return g
      | none => pure ()
  return g

/-- Place the remaining `rest` cards from `execInspectLibrary` after the chosen-cards
move batch has closed, opening a fresh batch for `.graveyard`/`.exile` (CR 608.2c / 616.1). -/
def finishInspectLibraryRest (g : Game) (p : PlayerId) (restSpec : RestPlacement)
    (rest : Array ObjectId) (cause : EventCause) : Game :=
  if !g.stillInGame p then g
  else
  match restSpec with
  | .bottomRandom =>
    let liveRest := rest.filter fun id => (g.findObject? id).isSome
    g.putRestOnBottomRandom p liveRest (cause := some cause)
  | .bottomAnyOrder => g.offerBottomAnyOrder p rest (cause := some cause)
  | .topAnyOrder =>
    if rest.size ≤ 1 then g
    else g.beginResolutionChoice p
      (.orderObjects rest (.library p) "order the cards on top of your library (last listed on top)" (onTop := true))
      s!"{g.playerName p} puts the cards back on top of their library in any order"
  | .shuffleIntoLibrary =>
    let toLib := rest.filter fun id => (g.findObject? id).any (·.zone != .library p)
    let g :=
      if toLib.isEmpty then g
      else g.withBatch (some cause) fun g =>
        g.moveCardsToLibraryLoop p toLib (cause := some cause)
    g.shuffleThen p .none
  | .graveyard =>
    g.withBatch (some cause) fun g =>
      g.moveCardsToGraveyardLoop rest (cause := some cause)
  | .optionalGraveyard =>
    match rest[0]? with
    | none => g
    | some cid =>
      let cname := ((g.findObject? cid).map g.name).getD "the card"
      g.beginResolutionChoice p
        (.chooseBool s!"may put {cname} into your graveyard, or decline"
          (defaultAns := .decline) (kind := .optionalGraveyard cid (some cause)))
        s!"{g.playerName p} may put {cname} into their graveyard"
  | .optionalBottom =>
    match rest[0]? with
    | none => g
    | some cid =>
      let cname := ((g.findObject? cid).map g.name).getD "the card"
      g.beginResolutionChoice p
        (.chooseBool s!"may put {cname} on the bottom of your library, or decline"
          (defaultAns := .decline) (kind := .optionalBottom cid (some cause)))
        s!"{g.playerName p} may put the top card of their library on the bottom of their library"
  | .exile =>
    g.withBatch (some cause) fun g =>
      g.exileCardsLoop rest (cause := some cause)
  | .hand =>
    if rest.isEmpty then g
    else
      g.withBatch (some cause) fun g =>
        g.runMoveBatch rest (.publicToHand p rest.size true false) (cause := some cause)
  | .leaveInPlace => g

/-- Sanar, Innovative First-Year: step through controlled colors `remainingColors`,
offering to exile up to 1 revealed card of each color; once finished, exile all chosen
cards, grant `castPerm`, and place the unchosen cards per `rest` (CR 608.2c). -/
def stepExileOnePerControlledColor (g : Game) (p : PlayerId)
    (remainingColors : Array Color) (revealedIds exiledIds : Array ObjectId)
    (castPerm : GrantPlayPermSpec) (rest : RestPlacement) (cause : EventCause) : Game := Id.run do
  if !g.stillInGame p then return g
  for i in [0:remainingColors.size] do
    if let some col := remainingColors[i]? then
      let tail := remainingColors.extract (i + 1) remainingColors.size
      let cands := revealedIds.filter fun cid =>
        !exiledIds.contains cid &&
          (g.findObject? cid).any fun o => (g.colors o).contains col
      if !cands.isEmpty then
        return g.beginResolutionChoice p
          (.chooseObjects {
            candidates := cands
            prompt := s!"may exile a {col.englishName} card from among the revealed cards, or decline"
            policy := .range 0 1 true
            defaultPick := .first 1
            action := .exileOnePerControlledColor p tail revealedIds exiledIds castPerm rest cause
          })
          s!"{g.playerName p} may exile a {col.englishName} card from among the revealed cards"
  let mut g := g
  let mut movedExiled : Array ObjectId := #[]
  if !exiledIds.isEmpty then
    let (g1, moved) := g.withBatchReturn (some cause) fun g => Id.run do
      let mut g := g
      let mut out : Array ObjectId := #[]
      for cid in exiledIds do
        if let some o := g.findObject? cid then
          let nm := g.name o
          let (g', _) := g.move cid .exile none (verb := some .exile) (actor := some p) (cause := some cause)
          g := g'
          if let some ex := g.followMovedToZone? cid (· == .exile) then
            g := g.logMsg s!"{g.playerName p} exiles {nm}"
            out := out.push ex.id
      return (g, out)
    g := g1
    movedExiled := moved
  let env : EvalEnv := { controller := p }
  let (perm0, dur0) := resolvePlayPerm g env castPerm (beneficiaryOverride? := some p)
  for eid in movedExiled do
    let turnEnds :=
      match dur0 with
      | .untilEndOfNextTurnOf _ | .untilEndOfStepOnNextTurnOf _ _ => 2
      | .whileInZone _ .exile | .indefinite => 0
      | _ => 1
    g := g.createEffect (.playPermission eid perm0 (turnEnds := turnEnds) (d := dur0)) (cause := some cause)
  let restIds := revealedIds.filter fun id =>
    !exiledIds.contains id && (g.findObject? id).isSome
  if rest != .leaveInPlace && (!restIds.isEmpty || rest == .shuffleIntoLibrary) then
    g := g.finishInspectLibraryRest p rest restIds cause
  return g

/-- CR 300.1 / Atraxa, Grand Unifier: canonical card types offered for `takeOnePerCardType`. -/
def atraxaCardTypes : Array CardType :=
  #[.artifact, .battle, .creature, .enchantment, .instant, .land, .planeswalker, .sorcery, .kindred]

/-- Atraxa, Grand Unifier: step through card types `remainingTypes`, offering to choose up to
1 revealed card of each card type (not already chosen); once finished, move all chosen cards
to `dest` simultaneously and place the unchosen cards per `rest` (CR 300.1 / 608.2c). -/
def stepTakeOnePerCardType (g : Game) (p : PlayerId)
    (remainingTypes : Array CardType) (revealedIds takenIds : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause) : Game := Id.run do
  if !g.stillInGame p then return g
  for i in [0:remainingTypes.size] do
    if let some ct := remainingTypes[i]? then
      let tail := remainingTypes.extract (i + 1) remainingTypes.size
      let cands := revealedIds.filter fun cid =>
        !takenIds.contains cid &&
          (g.findObject? cid).any fun o => (g.types o).contains ct
      if !cands.isEmpty then
        let destDesc :=
          match dest with
          | .hand _ => "into your hand"
          | .exile => "into exile"
          | _ => "from among the revealed cards"
        return g.beginResolutionChoice p
          (.chooseObjects {
            candidates := cands
            prompt := s!"may put a {ct.oracleWord} card {destDesc}, or decline"
            policy := .range 0 1 true
            defaultPick := .first 1
            action := .takeOnePerCardType p tail revealedIds takenIds dest rest cause
          })
          s!"{g.playerName p} may choose a {ct.oracleWord} card from among the revealed cards"
  let mut g := g
  if !takenIds.isEmpty then
    g := g.withBatch (some cause) fun g0 => Id.run do
      let mut g := g0
      for cid in takenIds do
        if let some o := g.findObject? cid then
          let nm := g.name o
          -- CR 400.3: a card can enter only its owner's hand, graveyard, or library.
          let dstZone : Zone :=
            match dest with
            | .hand _ => .hand o.owner
            | .exile => .exile
            | .graveyard => .graveyard o.owner
            | .command => .command
            | .battlefield _ => .battlefield
            | .library _ _ _ _ => .library o.owner
          let (g', _) := g.move cid dstZone none (actor := some p) (cause := some cause)
          let destText :=
            match dstZone with
            | .hand q => if q == p then "their hand" else s!"{g'.playerName q}'s hand"
            | .library q => if q == p then "their library" else s!"{g'.playerName q}'s library"
            | .graveyard q => if q == p then "their graveyard" else s!"{g'.playerName q}'s graveyard"
            | _ => toString dstZone
          g := g'.logMsg s!"{g'.playerName p} puts {nm} into {destText}"
      return g
  let restIds := revealedIds.filter fun id =>
    !takenIds.contains id && (g.findObject? id).isSome
  if rest != .leaveInPlace && (!restIds.isEmpty || rest == .shuffleIntoLibrary) then
    g := g.finishInspectLibraryRest p rest restIds cause
  return g

/-- Canonical ten Guild color pairs offered for `takeOnePerExactColorPair` (Niv-Mizzet Reborn). -/
def allTenColorPairs : Array (Color × Color) :=
  #[(.white, .blue), (.white, .black), (.white, .red), (.white, .green),
    (.blue, .black), (.blue, .red), (.blue, .green),
    (.black, .red), (.black, .green), (.red, .green)]

/-- Niv-Mizzet Reborn (Ruling 12174): step through `remainingPairs`, choosing one revealed card
that is exactly that two-color pair (auto-taking when exactly one matches, prompting when two or
more match); once finished, move all chosen cards to `dest` simultaneously and place the rest
per `rest`. -/
def stepTakeOnePerExactColorPair (g : Game) (p : PlayerId)
    (remainingPairs : Array (Color × Color)) (revealedIds takenIds : Array ObjectId)
    (dest : DestZoneSpec) (rest : RestPlacement) (cause : EventCause) : Game := Id.run do
  if !g.stillInGame p then return g
  let mut takenIds := takenIds
  for i in [0:remainingPairs.size] do
    if let some (c1, c2) := remainingPairs[i]? then
      let tail := remainingPairs.extract (i + 1) remainingPairs.size
      let cands := revealedIds.filter fun cid =>
        !takenIds.contains cid &&
          (g.findObject? cid).any fun o =>
            let cols := g.colors o
            cols.contains c1 && cols.contains c2 &&
              Color.all.all fun c => !cols.contains c || c == c1 || c == c2
      if h1 : cands.size = 1 then
        takenIds := takenIds.push (cands[0]'(by omega))
      else if cands.size > 1 then
        let destDesc :=
          match dest with
          | .hand _ => "into your hand"
          | .exile => "into exile"
          | _ => "from among the revealed cards"
        return g.beginResolutionChoice p
          (.chooseObjects {
            candidates := cands
            prompt := s!"choose a {c1.englishName} and {c2.englishName} card to put {destDesc}"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .takeOnePerExactColorPair p tail revealedIds takenIds dest rest cause
          })
          s!"{g.playerName p} chooses a {c1.englishName} and {c2.englishName} card from among the revealed cards"
  let mut g := g
  if !takenIds.isEmpty then
    g := g.withBatch (some cause) fun g0 => Id.run do
      let mut g := g0
      for cid in takenIds do
        if let some o := g.findObject? cid then
          let nm := g.name o
          -- CR 400.3: a card can enter only its owner's hand, graveyard, or library.
          let dstZone : Zone :=
            match dest with
            | .hand _ => .hand o.owner
            | .exile => .exile
            | .graveyard => .graveyard o.owner
            | .command => .command
            | .battlefield _ => .battlefield
            | .library _ _ _ _ => .library o.owner
          let (g', _) := g.move cid dstZone none (actor := some p) (cause := some cause)
          let destText :=
            match dstZone with
            | .hand q => if q == p then "their hand" else s!"{g'.playerName q}'s hand"
            | .library q => if q == p then "their library" else s!"{g'.playerName q}'s library"
            | .graveyard q => if q == p then "their graveyard" else s!"{g'.playerName q}'s graveyard"
            | _ => toString dstZone
          g := g'.logMsg s!"{g'.playerName p} puts {nm} into {destText}"
      return g
  let restIds := revealedIds.filter fun id =>
    !takenIds.contains id && (g.findObject? id).isSome
  if rest != .leaveInPlace && (!restIds.isEmpty || rest == .shuffleIntoLibrary) then
    g := g.finishInspectLibraryRest p rest restIds cause
  return g

/-- Nicol Bolas, Dragon-God (+1) (Rulings 12074 & 12141): step through living players in
`remainingPids` (APNAP order), having each choose a matching card from their hand or a matching
permanent they control; once all players have chosen, exile all chosen objects simultaneously. -/
def stepEachExilesCardOrPermanent (g : Game) (remainingPids : Array PlayerId)
    (cardPred permPred : ObjectPred) (chosenIds : Array ObjectId) (cause : EventCause) : Game := Id.run do
  for i in [0:remainingPids.size] do
    if let some p := remainingPids[i]? then
      if g.stillInGame p then
        let tail := remainingPids.extract (i + 1) remainingPids.size
        let envP : EvalEnv := { controller := p }
        let handCands := (((g.findPlayer? p).map (·.hand)).getD #[]).filter fun hid =>
          !chosenIds.contains hid &&
            (g.findObject? hid).any fun o =>
              o.zone == .hand p && isDiscardableCard o && EvalExpr.evalObjectPred g envP (.live o) cardPred
        let bfCands := ((g.permanentsOf p).filter fun o =>
          !chosenIds.contains o.id && EvalExpr.evalObjectPred g envP (.live o) permPred).map (·.id)
        let cands := handCands ++ bfCands
        if !cands.isEmpty then
          return g.beginResolutionChoice p
            (.chooseObjects {
              candidates := cands
              prompt := "choose a card from your hand or a permanent you control to exile"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .eachExilesCardOrPermanent tail cardPred permPred chosenIds cause
            })
            s!"{g.playerName p} chooses a card from their hand or a permanent they control to exile"
  let liveChosen := chosenIds.filter fun cid =>
    (g.findObject? cid).any fun o =>
      o.isOnBattlefield || (match o.zone with | .hand q => g.stillInGame q | _ => false)
  if liveChosen.isEmpty then return g
  return g.withBatch (some cause) fun g0 => Id.run do
    let mut g := g0
    for cid in liveChosen do
      if let some o := g.findObject? cid then
        if o.isOnBattlefield || (match o.zone with | .hand q => g.stillInGame q | _ => false) then
          let nm := g.name o
          let actor := match o.zone with | .hand q => q | _ => (g.controllerOf o).getD o.owner
          let (g', _) := g.move cid .exile none (verb := some .exile) (actor := some actor) (cause := some cause)
          g := g'.logMsg s!"{g'.playerName actor} exiles {nm}"
    return g

/-- CR 701.68a: step through players in APNAP order, having each living player who controls
at least one creature that can have `n` -1 / -1 counters put on it choose a creature to blight `n`.
Chains `.afterBlightLoop` whenever counter placement pauses on a replacement choice or SBA
so remaining players still blight and CR 701.68c `"the blighted creature"` receives all
blighted creature IDs as the step outcome. -/
def stepBlightPlayers (g : Game) (remainingPlayers : Array PlayerId) (n : Nat)
    (cause : EventCause) (blightedIds : Array ObjectId := #[]) :
    Game × Option StepOutcome × Array InterpCont := Id.run do
  if n == 0 then
    return (g, some { objects := blightedIds, succeeded := !blightedIds.isEmpty }, #[])
  let mut g := g
  let mut blighted := blightedIds
  for i in [0:remainingPlayers.size] do
    if let some p := remainingPlayers[i]? then
      if g.stillInGame p then
        let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
        let cands := ((g.permanentsOf p).filter fun o =>
          g.isCreature o && !g.cantPutCountersOn o .minusOneMinusOne n).map (·.id)
        if !cands.isEmpty then
          if h1 : cands.size = 1 then
            let cid := cands[0]'(by omega)
            g := g.putCountersDeferredLog cid .minusOneMinusOne n (some p) (.playerPutsOn p)
              (cause := some cause)
            blighted := blighted.push cid
            if g.pending != .none || g.sbaPaused then
              return (g, none, #[.afterBlightLoop tail n cause blighted])
          else
            let g1 := g.beginResolutionChoice p
              (.chooseObjects {
                candidates := cands
                prompt := s!"choose a creature you control to blight {n}"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .chooseBlightTarget p n cause tail blighted
              })
              s!"{g.playerName p} chooses a creature to blight {n}"
            return (g1, none, #[])
  return (g, some { objects := blighted, succeeded := !blighted.isEmpty }, #[])

/-- Destined Confrontation: each player in APNAP order chooses any number of creatures they
control with total power `maxPower` or less (negative powers subtract), then all players
simultaneously sacrifice all other creatures they control. -/
def stepChooseSubsetTotalPower (g : Game) (maxPower : Int)
    (remainingPlayers : Array PlayerId) (chosen : Array (PlayerId × Array ObjectId))
    (cause : EventCause) : Game := Id.run do
  let mut chosen := chosen
  for i in [0:remainingPlayers.size] do
    if let some p := remainingPlayers[i]? then
      if g.stillInGame p then
        let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
        let creas := ((g.permanentsOf p).filter (g.isCreature ·)).map (·.id)
        if !creas.isEmpty then
          return g.beginResolutionChoice p
            (.chooseObjects {
              candidates := creas
              prompt := s!"choose any number of creatures you control with total power {maxPower} or less"
              policy := .maxTotalPower maxPower
              defaultPick := .decline
              action := .chooseSubsetTotalPower maxPower tail chosen cause
              liveZone? := some .battlefield
            })
            s!"{g.playerName p} chooses creatures with total power {maxPower} or less to keep"
  -- All players have chosen; simultaneously sacrifice all unchosen creatures.
  let mut toSac : Array (PlayerId × ObjectId) := #[]
  for p in g.apnapOrder do
    if g.stillInGame p then
      let kept := (chosen.find? (·.1 == p)).map Prod.snd |>.getD #[]
      for o in g.permanentsOf p do
        if g.isCreature o && !kept.contains o.id then
          toSac := toSac.push (p, o.id)
  if toSac.isEmpty then return g
  return g.withBatch (some cause) fun g => Id.run do
    let mut g := g
    for (p, oid) in toSac do
      if let some cur := g.findObject? oid then
        if cur.isOnBattlefield then
          let nm := g.name cur
          let (g', _) := g.move oid (.graveyard cur.owner) none (verb := some .sacrifice) (actor := some p) (cause := some cause)
          g := g'.logMsg s!"{g.playerName p} sacrifices {nm}"
    return g

/-- Planetary Annihilation: each player in APNAP order chooses `keepCount` matching permanents
they control (players controlling `≤ keepCount` matching permanents keep all of them), then all
players simultaneously sacrifice all other matching permanents they control (CR 608.2d / 101.4). -/
def stepChooseUpToKeepThenSacrificeRest (g : Game) (filter : ObjectPred) (keepCount : Nat)
    (remainingPlayers : Array PlayerId) (chosen : Array (PlayerId × Array ObjectId))
    (cause : EventCause) (destroyInstead : Bool := false)
    (destroyFilter? : Option ObjectPred := none) : Game := Id.run do
  let mut chosen := chosen
  for i in [0:remainingPlayers.size] do
    if let some p := remainingPlayers[i]? then
      if g.stillInGame p then
        let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
        let env : EvalEnv := { controller := p }
        let matched := ((g.permanentsOf p).filter fun o =>
          EvalExpr.evalObjectPred g env (.live o) filter).map (·.id)
        if matched.size > keepCount then
          return g.beginResolutionChoice p
            (.chooseObjects {
              candidates := matched
              prompt := s!"choose {keepCount} matching permanent(s) you control to keep"
              policy := .range keepCount keepCount false
              defaultPick := .first keepCount
              action := .chooseUpToKeepThenSacrificeRest filter keepCount tail chosen cause destroyInstead destroyFilter?
              liveZone? := some .battlefield
            })
            s!"{g.playerName p} chooses {keepCount} matching permanent(s) to keep"
        else
          chosen := chosen.push (p, matched)
  if destroyInstead then
    -- Fall of the First Civilization Ch III / Urza's Sylex: destroy all other matching permanents.
    let effDestroyFilter := destroyFilter?.getD filter
    let allKept : Array ObjectId := chosen.foldl (fun acc (_, ids) => acc ++ ids) #[]
    let mut toDestroy : Array ObjectId := #[]
    for o in g.battlefield do
      let ctrl := (g.controllerOf o).getD o.owner
      let env : EvalEnv := { controller := ctrl }
      if EvalExpr.evalObjectPred g env (.live o) effDestroyFilter && !allKept.contains o.id then
        toDestroy := toDestroy.push o.id
    if toDestroy.isEmpty then return g
    return g.destroyPermanentsLoop toDestroy (cause := some cause)
  -- All players have chosen; simultaneously sacrifice all unchosen matching permanents.
  let causeCtrl? : Option PlayerId :=
    match cause.unreplaced with
    | .oneShotEffect _ _ c? => c?
    | _ => none
  let mut toSac : Array (PlayerId × ObjectId) := #[]
  for p in g.apnapOrder do
    if g.stillInGame p then
      let env : EvalEnv := { controller := p }
      let kept := (chosen.find? (·.1 == p)).map Prod.snd |>.getD #[]
      for o in g.permanentsOf p do
        if EvalExpr.evalObjectPred g env (.live o) filter && !kept.contains o.id &&
            !g.cantSacrificeObject p o (causeCtrl? := causeCtrl?) then
          toSac := toSac.push (p, o.id)
  if toSac.isEmpty then return g
  return g.withBatch (some cause) fun g => Id.run do
    let mut g := g
    for (p, oid) in toSac do
      if let some cur := g.findObject? oid then
        if cur.isOnBattlefield && !g.cantSacrificeObject p cur (causeCtrl? := causeCtrl?) then
          let nm := g.name cur
          let (g', _) := g.move oid (.graveyard cur.owner) none (verb := some .sacrifice) (actor := some p) (cause := some cause)
          g := g'.logMsg s!"{g.playerName p} sacrifices {nm}"
    return g

/-- Eumidian Wastewaker: each player in `remainingPlayers` in order chooses a matching card in
their hand to discard or a matching permanent they control to sacrifice (CR 608.2d; forced to
the legal option if one is empty), then all chosen discards and sacrifices happen simultaneously.
Returns `(g', some outcome)` upon completion where `outcome.objects` contains the post-move
graveyard object IDs actually put into a graveyard this way. -/
def stepEachDiscardOrSacrifice (g : Game) (cardPred permPred : ObjectPred)
    (remainingPlayers : Array PlayerId) (chosen : Array (PlayerId × ObjectId))
    (cause : EventCause) : Game × Option StepOutcome := Id.run do
  for i in [0:remainingPlayers.size] do
    if let some p := remainingPlayers[i]? then
      if g.stillInGame p then
        let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
        let env : EvalEnv := { controller := p }
        let handCands := (((g.findPlayer? p).map (·.hand)).getD #[]).filter fun cid =>
          (g.findObject? cid).any fun o =>
            isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) cardPred
        let causeCtrl? : Option PlayerId :=
          match cause.unreplaced with
          | .oneShotEffect _ _ c? => c?
          | _ => none
        let permCands := ((g.permanentsOf p).filter fun o =>
          !g.cantSacrificeObject p o (causeCtrl? := causeCtrl?) &&
            EvalExpr.evalObjectPred g env (.live o) permPred).map (·.id)
        let cands := handCands ++ permCands
        if !cands.isEmpty then
          let prompt :=
            if !handCands.isEmpty && !permCands.isEmpty then
              "choose a card in your hand to discard or a permanent you control to sacrifice"
            else if !handCands.isEmpty then
              "choose a card in your hand to discard"
            else
              "choose a permanent you control to sacrifice"
          let g1 := g.beginResolutionChoice p
            (.chooseObjects {
              candidates := cands
              prompt
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .eachDiscardOrSacrifice cardPred permPred tail chosen cause
              acceptDiscardAlias := !handCands.isEmpty
              acceptSacrificeAlias := !permCands.isEmpty
            })
            s!"{g.playerName p} chooses to discard a card or sacrifice a permanent"
          return (g1, none)
  if chosen.isEmpty then
    return (g, some { objects := #[], movedCount := 0, succeeded := false })
  let (g1, (gyMoved, movedObjCount)) := g.withBatchReturn (some cause) fun g => Id.run do
    let mut g := g
    let mut gyIds : Array ObjectId := #[]
    let mut objCnt : Nat := 0
    for (p, oid) in chosen do
      if let some cur := g.findObject? oid then
        let nm := g.name cur
        if cur.zone == .hand cur.owner && cur.owner == p && isDiscardableCard cur then
          let (g', _) := g.move oid (.graveyard cur.owner) none (verb := some .discard) (actor := some p) (cause := some cause)
          g := g'.logMsg s!"{g.playerName p} discards {nm}"
          let arrived := g.followMovedAllToZone oid (fun z => match z with | .graveyard _ => true | _ => false)
          if !arrived.isEmpty then
            objCnt := objCnt + 1
            for gyObj in arrived do
              gyIds := gyIds.push gyObj.id
        else if cur.isOnBattlefield && g.controlledBy cur p &&
            !g.cantSacrificeObject p cur (causeCtrl? := match cause.unreplaced with | .oneShotEffect _ _ c? => c? | _ => none) then
          let (g', _) := g.move oid (.graveyard cur.owner) none (verb := some .sacrifice) (actor := some p) (cause := some cause)
          g := g'.logMsg s!"{g.playerName p} sacrifices {nm}"
          let arrived := g.followMovedAllToZone oid (fun z => match z with | .graveyard _ => true | _ => false)
          if !arrived.isEmpty then
            objCnt := objCnt + 1
            for gyObj in arrived do
              gyIds := gyIds.push gyObj.id
    return (g, (gyIds, objCnt))
  if g1.sbaPaused || (match g1.pending with | .chooseReplacement .. => true | _ => false) then
    return (g1, none)
  return (g1, some { objects := gyMoved, movedCount := movedObjCount, succeeded := !gyMoved.isEmpty })

/-- The Legend of Yangchen Ch I / Druid of Purification: starting with `controller` in turn order,
each player chooses up to `maxPerPlayer` permanent(s) matching `filter` from among permanents
`controller` doesn't control (or opponents control when exiling), then exile or destroy all chosen
permanents simultaneously. -/
def stepEachPlayerChooseExile (g : Game) (controller : PlayerId) (filter : ObjectPred)
    (maxPerPlayer : Nat) (remainingPlayers : Array PlayerId) (chosen : Array ObjectId)
    (cause : EventCause) (destroyInstead : Bool := false)
    (ownControlOnly : Bool := false) (exactCount : Bool := false)
    (untilSourceLeaves : Bool := false) (sourceId? : Option ObjectId := none)
    (phaseOutUnchosen : Bool := false) : Game := Id.run do
  let verbStr := if destroyInstead then "destroy" else "exile"
  let mut chosenAcc := chosen
  if ownControlOnly then
    for i in [0:remainingPlayers.size] do
      if let some p := remainingPlayers[i]? then
        if g.stillInGame p then
          let pEnv : EvalEnv := { controller := p, sourceId := sourceId? }
          let pCands : Array ObjectId :=
            ((g.permanentsOf p).filter fun o =>
              EvalExpr.evalObjectPred g pEnv (.live o) filter).map (·.id)
          if exactCount && pCands.size ≤ maxPerPlayer then
            chosenAcc := chosenAcc ++ pCands
          else if !pCands.isEmpty then
            let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
            let need := min maxPerPlayer pCands.size
            let policy : ObjectChoicePolicy :=
              if exactCount then .range need need false else .range 0 need true
            let prompt :=
              if phaseOutUnchosen then s!"choose up to {need} permanent(s) you control to keep phased in"
              else if exactCount then s!"choose {need} matching permanent(s) you control to {verbStr}"
              else s!"choose up to {need} matching permanent(s) you control to {verbStr}, or decline"
            return g.beginResolutionChoice p
              (.chooseObjects {
                candidates := pCands
                prompt
                policy
                defaultPick := .first (if exactCount || phaseOutUnchosen then need else min 1 need)
                action := .eachPlayerChooseExile controller filter maxPerPlayer tail chosenAcc cause
                  destroyInstead ownControlOnly exactCount untilSourceLeaves sourceId? phaseOutUnchosen
                liveZone? := some .battlefield
              })
              (if phaseOutUnchosen then s!"{g.playerName p} chooses up to {need} permanent(s) to keep phased in"
               else s!"{g.playerName p} chooses {if exactCount then s!"{need}" else s!"up to {need}"} permanent(s) to {verbStr}")
  else
    let env : EvalEnv := { controller := controller, sourceId := sourceId? }
    let cands : Array ObjectId :=
      (g.battlefield.filter fun o =>
        (if destroyInstead then !g.controlledBy o controller
         else (g.controllerOf o).any (g.isLivingOpponentOf controller ·)) &&
          EvalExpr.evalObjectPred g env (.live o) filter).map (·.id)
    if !cands.isEmpty then
      for i in [0:remainingPlayers.size] do
        if let some p := remainingPlayers[i]? then
          if g.stillInGame p then
            let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
            return g.beginResolutionChoice p
              (.chooseObjects {
                candidates := cands
                prompt := s!"choose up to {maxPerPlayer} matching permanent(s) to {verbStr}, or decline"
                policy := .range 0 maxPerPlayer true
                defaultPick := .first (min 1 maxPerPlayer)
                action := .eachPlayerChooseExile controller filter maxPerPlayer tail chosenAcc cause
                  destroyInstead ownControlOnly exactCount untilSourceLeaves sourceId? phaseOutUnchosen
                liveZone? := some .battlefield
              })
              s!"{g.playerName p} chooses up to {maxPerPlayer} permanent(s) to {verbStr}"
  let uniq : Array ObjectId := chosenAcc.foldl (fun acc id => if acc.contains id then acc else acc.push id) #[]
  if phaseOutUnchosen then
    let toPhaseOut := g.battlefield.filter fun o =>
      sourceId? != some o.id && !uniq.contains o.id
    return g.phaseOutPermanents toPhaseOut (cause := some cause)
  if uniq.isEmpty then return g
  if destroyInstead then
    return g.destroyPermanentsLoop uniq (cause := some cause)
  if untilSourceLeaves then
    -- CR 610.3 / Foreboding Steamboat ruling 53: if the source already left the battlefield, nothing is exiled.
    if !(sourceId?.bind g.findObject? |>.any (·.isOnBattlefield)) then
      return g.logMsg "Source left the battlefield; chosen permanents are not exiled (CR 610.3)"
    return g.withBatch (some cause) fun g => Id.run do
      let mut g := g
      for oid in uniq do
        if let some cur := g.findObject? oid then
          if cur.isOnBattlefield then
            g := g.exileUntilSourceLeaves sourceId? cur (cause := some cause)
      return g
  return g.withBatch (some cause) fun g => Id.run do
    let mut g := g
    for oid in uniq do
      if let some cur := g.findObject? oid then
        if cur.isOnBattlefield then
          let nm := g.name cur
          let (g', _) := g.move oid .exile none (verb := some .exile) (actor := some controller) (cause := some cause)
          g := g'.logMsg s!"{nm} is exiled"
    return g

/-- Agitator Ant / Orzhov Advokist (rulings 15, 63, 69, 130, 131, 191): in turn order each player
may choose a creature they control that can receive `kind` counters, then simultaneously put
`amount` `kind` counters on each chosen creature; optionally goad creatures that actually received
counters and/or bar choosing players' creatures from attacking `controller` and planeswalkers they
control until `controller`'s next turn. -/
def stepEachPlayerMayPutCounters (g : Game) (controller : PlayerId) (kind : CounterKind)
    (amount : Nat) (goadChosen : Bool) (cantAttackControllerUntilNextTurn : Bool)
    (remainingPlayers : Array PlayerId) (chosen : Array (PlayerId × ObjectId))
    (cause : EventCause) : Game := Id.run do
  for i in [0:remainingPlayers.size] do
    if let some p := remainingPlayers[i]? then
      if g.stillInGame p then
        let pCands : Array ObjectId :=
          ((g.permanentsOf p).filter fun o =>
            g.isCreature o && !g.cantHaveCountersPutOn o kind).map (·.id)
        if !pCands.isEmpty then
          let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
          return g.beginResolutionChoice p
            (.chooseObjects {
              candidates := pCands
              prompt := s!"may choose a creature you control to put {kind.countersPhrase amount} on, or decline"
              policy := .range 0 1 true
              defaultPick := .first 1
              action := .eachPlayerMayPutCounters controller kind amount goadChosen
                cantAttackControllerUntilNextTurn tail chosen cause
              liveZone? := some .battlefield
            })
            s!"{g.playerName p} may choose a creature to put {kind.countersPhrase amount} on"
  if chosen.isEmpty || amount == 0 then return g
  let startIdx := g.events.size
  let g1 := g.withBatch (some cause) fun g =>
    chosen.foldl (fun acc (chooserP, cid) =>
      match acc.findObject? cid with
      | some cur =>
        if cur.isOnBattlefield && !acc.cantHaveCountersPutOn cur kind then
          acc.addCounters cur kind amount (byPlayer := some chooserP) (cause := some cause)
        else acc
      | none => acc) g
  -- Ruling 63 (Agitator Ant): only creatures that actually received counters become goaded.
  let actuallyPutIds : Array ObjectId := Id.run do
    let mut out : Array ObjectId := #[]
    for h : idx in [startIdx:g1.events.size] do
      let ev := g1.events[idx]
      match ev.change with
      | .rules (.permanent (.counters (.object eo) k (.put n) _)) =>
        if k == kind && n > 0 then
          if let some oid := eo.id then
            if !out.contains oid then out := out.push oid
      | _ => pure ()
    return out
  let g2 :=
    if !goadChosen || actuallyPutIds.isEmpty then g1
    else
      g1.withBatch (some cause) fun g =>
        actuallyPutIds.foldl (fun acc oid =>
          match acc.findObject? oid with
          | some cur =>
            if cur.isOnBattlefield then
              (acc.record (GameEvent.designation acc.turnNumber (acc.snapshot cur)
                (.goaded controller true) true (cause := cause))).logMsg
                s!"{acc.name cur} is goaded"
            else acc
          | none => acc) g
  if !cantAttackControllerUntilNextTurn then return g2
  let mut g3 := g2
  let mut restrictedPlayers : Array PlayerId := #[]
  for (chooserP, cid) in chosen do
    if actuallyPutIds.contains cid && chooserP != controller && !restrictedPlayers.contains chooserP then
      restrictedPlayers := restrictedPlayers.push chooserP
      g3 := (g3.createEffect
        (.gameRule (.cantAttackPlayerMatching controller (.hasType .creature) controller true true none (some chooserP))
          (.untilNextTurnOf controller))
        (cause := some cause)).logMsg
        s!"Creatures controlled by {g3.playerName chooserP} can't attack {g3.playerName controller} or planeswalkers they control until {g3.playerName controller}'s next turn"
  return g3

/-- Secret council vote (`Mob Verdict`, rulings 35, 186): each player in `remaining` secretly votes
for another living player (no abstaining); once all votes are collected, reveal them simultaneously,
deal `damagePerOppVote` per vote to each voted opponent and each creature they control, and draw
`drawPerYourVote` cards per vote received by `controller`. -/
def stepSecretCouncilVoteOtherPlayer (g : Game) (controller : PlayerId)
    (sourceId? : Option ObjectId) (damagePerOppVote drawPerYourVote : Nat)
    (remaining : Array (PlayerId × Bool)) (votes : Array (PlayerId × PlayerId))
    (cause : EventCause) : Game := Id.run do
  let living := g.apnapOrder.filter g.stillInGame
  let mut votesAcc := votes
  for i in [0:remaining.size] do
    if let some (p, isOptional) := remaining[i]? then
      if g.stillInGame p then
        let others := living.filter (· != p)
        if !isOptional then
          if h1 : others.size = 1 then
            votesAcc := votesAcc.push (p, others[0]'(by omega))
          else if others.size > 1 then
            let tail := remaining.extract (i + 1) remaining.size
            return g.beginResolutionChoice p
              (.chooseOption (.secretCouncilVoteOtherPlayer controller sourceId?
                damagePerOppVote drawPerYourVote tail votesAcc cause false))
              s!"{g.playerName p} secretly votes for another player (secret council)"
        else if !others.isEmpty then
          let tail := remaining.extract (i + 1) remaining.size
          return g.beginResolutionChoice p
            (.chooseOption (.secretCouncilVoteOtherPlayer controller sourceId?
              damagePerOppVote drawPerYourVote tail votesAcc cause true))
            s!"{g.playerName p} may secretly vote an additional time for another player (secret council)"
  if votesAcc.isEmpty then return g
  let mut g := g.logMsg "Secret council votes are revealed"
  for (voter, nominee) in votesAcc do
    g := g.logMsg s!"{g.playerName voter} voted for {g.playerName nominee}"
  g := g.record (GameEvent.finishedVoting g.turnNumber
    (votesAcc.map fun (voter, nominee) => (voter, .player nominee)) (cause := some cause))
  let srcObj? := sourceId?.bind g.findObject?
  let srcSnap? := srcObj?.map g.snapshotDamageSource |>.orElse (fun _ => sourceId?.bind g.lastKnownBefore?)
  let srcName := srcObj?.map g.name |>.orElse (fun _ => srcSnap?.map (·.name)) |>.getD "Spell"
  let dmgTargets : Array (PlayerId × Nat) := living.filterMap fun pl =>
    if g.isLivingOpponentOf controller pl then
      let cnt := (votesAcc.filter (·.2 == pl)).size
      if cnt > 0 && damagePerOppVote > 0 then some (pl, cnt * damagePerOppVote) else none
    else none
  if !dmgTargets.isEmpty then
    g := g.withBatch (some cause) fun gB => Id.run do
      let mut gCur := gB
      for (opp, amt) in dmgTargets do
        gCur := gCur.dealDamageToPlayer opp (Int.ofNat amt) (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
        let oppCreatures := (gCur.permanentsOf opp).filter gCur.isCreature
        for cr in oppCreatures do
          gCur := gCur.dealDamageFrom srcName cr (Int.ofNat amt)
            (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
      return gCur
  let yourVotes := (votesAcc.filter (·.2 == controller)).size
  if yourVotes > 0 && drawPerYourVote > 0 && g.stillInGame controller then
    g := g.draw controller (yourVotes * drawPerYourVote) (cause := some cause)
  return g

/-- Círdan the Shipwright (ruling 13036): in APNAP order, each player in `remaining` may put a
permanent card from their hand onto the battlefield under their control. -/
def stepEachMayPutPermanentFromHand (g : Game) (remaining : Array PlayerId)
    (cause : EventCause) : Game := Id.run do
  for i in [0:remaining.size] do
    if let some p := remaining[i]? then
      if g.stillInGame p then
        let cands : Array ObjectId :=
          (g.discardableHandIds p).filter fun cid =>
            (g.findObject? cid).any fun c => (g.playBaseCard c).types.any CardType.isPermanentType
        if !cands.isEmpty then
          let tail := remaining.extract (i + 1) remaining.size
          return g.beginResolutionChoice p
            (.chooseObjects {
              candidates := cands
              prompt := "may put a permanent card from your hand onto the battlefield, or decline"
              policy := .range 0 1 true
              defaultPick := .first 1
              action := .eachMayPutPermanentFromHand tail cause
            })
            s!"{g.playerName p} may put a permanent card from their hand onto the battlefield"
  return g

/-- Secret council vote for any living player (`Círdan the Shipwright`, ruling 13036):
each player secretly votes for any living player (including themselves), then votes are revealed;
in APNAP order each player draws a card for each vote received, then in APNAP order each player
who received no votes may put a permanent card from their hand onto the battlefield. -/
def stepSecretCouncilVotePlayer (g : Game) (controller : PlayerId)
    (remaining : Array (PlayerId × Bool)) (votes : Array (PlayerId × PlayerId))
    (cause : EventCause) : Game := Id.run do
  let living := g.apnapOrder.filter g.stillInGame
  if living.isEmpty then return g
  let mut votesAcc := votes
  for i in [0:remaining.size] do
    if let some (p, isOptional) := remaining[i]? then
      if g.stillInGame p then
        if !isOptional then
          if h1 : living.size = 1 then
            votesAcc := votesAcc.push (p, living[0]'(by omega))
          else
            let tail := remaining.extract (i + 1) remaining.size
            return g.beginResolutionChoice p
              (.chooseOption (.secretCouncilVotePlayer controller tail votesAcc cause false))
              s!"{g.playerName p} secretly votes for a player (secret council)"
        else
          let tail := remaining.extract (i + 1) remaining.size
          return g.beginResolutionChoice p
            (.chooseOption (.secretCouncilVotePlayer controller tail votesAcc cause true))
            s!"{g.playerName p} may secretly vote an additional time for a player (secret council)"
  if votesAcc.isEmpty then return g
  let mut g := g.logMsg "Secret council votes are revealed"
  for (voter, nominee) in votesAcc do
    g := g.logMsg s!"{g.playerName voter} voted for {g.playerName nominee}"
  g := g.record (GameEvent.finishedVoting g.turnNumber
    (votesAcc.map fun (voter, nominee) => (voter, .player nominee)) (cause := some cause))
  -- First, in APNAP order, each player draws a card for each vote they received.
  let mut zeroVotePlayers : Array PlayerId := #[]
  for q in living do
    let cnt := (votesAcc.filter (·.2 == q)).size
    if cnt > 0 then
      if g.stillInGame q && !g.over then
        if g.pending != .none then
          g := g.chainWork (.draw q cnt (some cause))
        else
          g := g.draw q cnt (cause := some cause)
    else
      zeroVotePlayers := zeroVotePlayers.push q
  -- Then, in APNAP order, each player who received no votes may put a permanent card from hand onto the battlefield.
  if !zeroVotePlayers.isEmpty && !g.over then
    if g.pending != .none then
      g := g.chainWork (.continueEachMayPutPermanentFromHand zeroVotePlayers cause)
    else
      g := g.stepEachMayPutPermanentFromHand zeroVotePlayers cause
  return g

/-- Secret council vote for a battlefield permanent (`Trap the Trespassers`, rulings 13184, 13186):
each player secretly votes for a candidate permanent; after reveal, for each permanent with one or
more votes, put that many `counterKind` counters on it and (when `tapAfter`) tap it. -/
def stepSecretCouncilVotePermanent (g : Game) (controller : PlayerId)
    (candidates : Array ObjectId) (counterKind : CounterKind) (tapAfter : Bool)
    (remaining : Array (PlayerId × Bool)) (votes : Array (PlayerId × ObjectId))
    (cause : EventCause) : Game := Id.run do
  let liveCands := candidates.filter fun cid => (g.findObject? cid).any (·.isOnBattlefield)
  if liveCands.isEmpty && votes.isEmpty then
    return g.logMsg "No legal permanents to vote for"
  let mut votesAcc := votes
  for i in [0:remaining.size] do
    if let some (p, isOptional) := remaining[i]? then
      if g.stillInGame p && !liveCands.isEmpty then
        if !isOptional then
          if h1 : liveCands.size = 1 then
            votesAcc := votesAcc.push (p, liveCands[0]'(by omega))
          else
            let tail := remaining.extract (i + 1) remaining.size
            return g.beginResolutionChoice p
              (.chooseObjects {
                candidates := liveCands
                prompt := "secretly vote for a creature"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .secretCouncilVotePermanent controller liveCands counterKind tapAfter tail votesAcc cause false
                liveZone? := some .battlefield
              })
              s!"{g.playerName p} secretly votes for a creature (secret council)"
        else
          let tail := remaining.extract (i + 1) remaining.size
          return g.beginResolutionChoice p
            (.chooseObjects {
              candidates := liveCands
              prompt := "may secretly vote an additional time for a creature, or decline"
              policy := .range 0 1 true
              defaultPick := .first 1
              action := .secretCouncilVotePermanent controller liveCands counterKind tapAfter tail votesAcc cause true
              liveZone? := some .battlefield
            })
            s!"{g.playerName p} may secretly vote an additional time for a creature (secret council)"
  if votesAcc.isEmpty then return g
  let mut g := g.logMsg "Secret council votes are revealed"
  for (voter, oid) in votesAcc do
    let nm := ((g.findObject? oid).map g.name).getD "a creature"
    g := g.logMsg s!"{g.playerName voter} voted for {nm}"
  g := g.record (GameEvent.finishedVoting g.turnNumber
    (votesAcc.map fun (voter, oid) => (voter, .object oid)) (cause := some cause))
  let counts : Array (ObjectId × Nat) :=
    votesAcc.foldl (fun acc (_, oid) =>
      match acc.findIdx? (·.1 == oid) with
      | some idx => acc.modify idx fun (x, c) => (x, c + 1)
      | none => acc.push (oid, 1)) #[]
  return g.withBatch (some cause) fun gB =>
    counts.foldl (fun acc (oid, cnt) =>
      match acc.findObject? oid with
      | some cur =>
        if cur.isOnBattlefield then
          let acc1 := if cnt > 0 then acc.addCounters cur counterKind cnt (byPlayer := some controller) (cause := some cause) else acc
          if tapAfter then
            match acc1.findObject? oid with
            | some cur2 => if cur2.isOnBattlefield then acc1.becomeTapped cur2 (cause := some cause) else acc1
            | none => acc1
          else acc1
        else acc
      | none => acc) gB

/-- `Olórin's Searing Light` (rulings 13073, 13100, 13235): in APNAP order each opponent chooses a
creature with the greatest power among creatures they control; then all chosen creatures are exiled
simultaneously, and when `dealPowerDamage` is true, `sourceId?` deals damage to each opponent equal
to the last-known power of the creature they exiled. -/
def stepEachOpponentExilesGreatestPower (g : Game) (controller : PlayerId)
    (sourceId? : Option ObjectId) (dealPowerDamage : Bool)
    (remaining : Array PlayerId) (chosen : Array (PlayerId × ObjectId))
    (cause : EventCause) : Game := Id.run do
  let mut chosenAcc := chosen
  for i in [0:remaining.size] do
    if let some opp := remaining[i]? then
      if g.stillInGame opp then
        let oppCreatures := (g.permanentsOf opp).filter g.isCreature
        if h0 : 0 < oppCreatures.size then
          let maxP : Int := oppCreatures.foldl (fun m o => max m (g.power o)) (g.power (oppCreatures[0]'h0))
          let ties : Array ObjectId := (oppCreatures.filter fun o => g.power o == maxP).map (·.id)
          if h1 : ties.size = 1 then
            chosenAcc := chosenAcc.push (opp, ties[0]'(by omega))
          else if ties.size > 1 then
            let tail := remaining.extract (i + 1) remaining.size
            return g.beginResolutionChoice opp
              (.chooseObjects {
                candidates := ties
                prompt := "choose a creature you control with the greatest power to exile"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .eachOpponentExilesGreatestPower controller sourceId? dealPowerDamage tail chosenAcc cause
                liveZone? := some .battlefield
              })
              s!"{g.playerName opp} chooses a greatest-power creature to exile"
  if chosenAcc.isEmpty then return g
  let toExile : Array (PlayerId × ObjectId × Nat) := chosenAcc.filterMap fun (opp, cid) =>
    match g.findObject? cid with
    | some cr =>
      if cr.isOnBattlefield then
        let pwr := g.power cr
        some (opp, cid, if pwr > 0 then pwr.toNat else 0)
      else none
    | none => none
  if toExile.isEmpty then return g
  let (g1, dmgList) := g.withBatchReturn (some cause) fun gB => Id.run do
    let mut gCur := gB
    let mut dmgs : Array (PlayerId × Nat) := #[]
    for (opp, cid, pwrNat) in toExile do
      if let some cur := gCur.findObject? cid then
        if cur.isOnBattlefield then
          let nm := gCur.name cur
          let (g', _) := gCur.move cid .exile none (verb := some .exile) (actor := some opp) (cause := some cause)
          gCur := g'.logMsg s!"{nm} is exiled"
          if (gCur.followMovedToZone? cid (· == .exile)).isSome && pwrNat > 0 then
            dmgs := dmgs.push (opp, pwrNat)
    return (gCur, dmgs)
  if !dealPowerDamage || dmgList.isEmpty then return g1
  let srcObj? := sourceId?.bind g1.findObject?
  let srcSnap? := srcObj?.map g1.snapshotDamageSource |>.orElse (fun _ => sourceId?.bind g1.lastKnownBefore?)
  return g1.withBatch (some cause) fun gB =>
    dmgList.foldl (fun acc (opp, amt) =>
      if amt > 0 && acc.stillInGame opp then
        acc.dealDamageToPlayer opp (Int.ofNat amt) (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
      else acc) gB

/-- `Sail into the West` (ruling 13126): in APNAP order each player chooses up to `maxCount` cards
from their graveyard, then all chosen cards are returned to their owners' hands simultaneously. -/
def stepEachPlayerReturnsFromGraveyard (g : Game) (maxCount : Nat)
    (remaining : Array PlayerId) (chosen : Array (PlayerId × Array ObjectId))
    (cause : EventCause) : Game := Id.run do
  for i in [0:remaining.size] do
    if let some p := remaining[i]? then
      if g.stillInGame p then
        let cands : Array ObjectId :=
          (((g.findPlayer? p).map (·.graveyard)).getD #[]).filter fun id =>
            (g.findObject? id).any isDiscardableCard
        if !cands.isEmpty && maxCount > 0 then
          let tail := remaining.extract (i + 1) remaining.size
          return g.beginResolutionChoice p
            (.chooseObjects {
              candidates := cands
              prompt := s!"choose up to {maxCount} card(s) from your graveyard to return to your hand"
              policy := .range 0 maxCount true
              defaultPick := .first (min maxCount cands.size)
              action := .eachPlayerReturnsFromGraveyard maxCount tail chosen cause
            })
            s!"{g.playerName p} chooses up to {maxCount} card(s) from their graveyard to return to their hand"
  let flatIds : Array (PlayerId × ObjectId) :=
    chosen.foldl (fun acc (p, ids) => acc ++ ids.map (p, ·)) #[]
  if flatIds.isEmpty then return g
  return g.withBatch (some cause) fun gB =>
    flatIds.foldl (fun acc (p, cid) =>
      match acc.findObject? cid with
      | some cur =>
        if cur.zone == .graveyard cur.owner && isDiscardableCard cur then
          let nm := acc.name cur
          let (acc', _) := acc.move cid (.hand cur.owner) none (verb := some .returnToHand)
            (actor := some p) (cause := some cause)
          acc'.logMsg s!"{acc'.playerName cur.owner} returns {nm} to their hand"
        else acc
      | none => acc) gB

/-- `Fell Beast's Shriek`: in APNAP order each opponent chooses a matching permanent they control,
returning all chosen `ObjectId`s as a `StepOutcome` for downstream tap/goad instructions. -/
def stepEachOpponentChoosesPermanent (g : Game) (controller : PlayerId) (pred : ObjectPred)
    (remaining : Array PlayerId) (chosen : Array ObjectId)
    (cause : EventCause) : Game × Option StepOutcome := Id.run do
  let mut chosenAcc := chosen
  let env : EvalEnv := { controller }
  for i in [0:remaining.size] do
    if let some opp := remaining[i]? then
      if g.stillInGame opp then
        let cands : Array ObjectId :=
          ((g.permanentsOf opp).filter fun o => EvalExpr.evalObjectPred g env (.live o) pred).map (·.id)
        if h1 : cands.size = 1 then
          chosenAcc := chosenAcc.push (cands[0]'(by omega))
        else if cands.size > 1 then
          let tail := remaining.extract (i + 1) remaining.size
          let g1 := g.beginResolutionChoice opp
            (.chooseObjects {
              candidates := cands
              prompt := "choose a creature you control"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .eachOpponentChoosesPermanent controller pred tail chosenAcc cause
              liveZone? := some .battlefield
            })
            s!"{g.playerName opp} chooses a creature they control"
          return (g1, none)
  return (g, some { objects := chosenAcc, succeeded := !chosenAcc.isEmpty })

/-- *Two Streams Facility*: step through `remaining` players in APNAP order, prompting each
to choose one of `options` (e.g. `"green anchor"` or `"red waterfall"`). -/
def stepChooseNamedAnchor (g : Game) (options : Array String) (remaining : Array PlayerId)
    (cause : EventCause) : Game × Option StepOutcome := Id.run do
  if options.isEmpty then
    return (g, some { succeeded := false })
  for i in [0:remaining.size] do
    if let some p := remaining[i]? then
      if g.stillInGame p then
        let tail := remaining.extract (i + 1) remaining.size
        let labels := options.toList.mapIdx fun idx nm => s!"{nm} ({idx})"
        let g1 := g.beginResolutionChoice p
          (.chooseOption (.chooseNamedAnchor options tail cause))
          s!"{g.playerName p} chooses {String.intercalate " or " labels}"
        return (g1, none)
  return (g, some { succeeded := true })

/-- *Caught in a Parallel Universe*: step through `remaining` players in APNAP order,
prompting each to choose a creature controlled by the living player to their left; once
all players have chosen, each creates a token copy of the creature they chose (with menace
when `grantMenace`). -/
def stepChooseLeftCreatureToCopy (g : Game) (grantMenace : Bool)
    (remaining : Array PlayerId) (chosen : Array (PlayerId × ObjectId))
    (cause : EventCause) : Game × Option StepOutcome := Id.run do
  let n := g.players.size
  for i in [0:remaining.size] do
    if let some p := remaining[i]? then
      if g.stillInGame p then
        let leftP? : Option PlayerId := Id.run do
          for k in [1:n] do
            let q : PlayerId := ⟨(p.idx + k) % n⟩
            if g.stillInGame q then return some q
          return none
        if let some leftP := leftP? then
          let cands : Array ObjectId :=
            (g.battlefield.filter fun o => g.controlledBy o leftP && g.isCreature o).map (·.id)
          if !cands.isEmpty then
            let tail := remaining.extract (i + 1) remaining.size
            let g1 := g.beginResolutionChoice p
              (.chooseObjects {
                candidates := cands
                prompt := s!"choose a creature controlled by {g.playerName leftP} to copy"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .chooseLeftCreatureToCopy grantMenace tail chosen cause
                liveZone? := some .battlefield
              })
              s!"{g.playerName p} chooses a creature controlled by {g.playerName leftP}"
            return (g1, none)
  let (gFinal, createdIds) := chosen.foldl (fun (acc, ids) (p, cid) =>
    if !acc.stillInGame p then (acc, ids)
    else
      match acc.findObject? cid with
      | none => (acc, ids)
      | some o =>
        let baseCard := acc.copiableValues o
        let tokCard : CardDef :=
          { baseCard with
            isToken := true
            keywords := if grantMenace then KeywordAbility.merge baseCard.keywords #[Keyword.menace] else baseCard.keywords }
        let (acc1, tok) := acc.createToken p tokCard (cause := some cause)
        (acc1, ids.push tok.id)) (g, #[])
  return (gFinal, some { objects := createdIds, createdCount := createdIds.size, succeeded := !createdIds.isEmpty })

/-- *Human–Time Lord Meta-Crisis*: step through `remaining` players in APNAP order, prompting
each to choose a first creature they control (then optionally a second creature via
`stepMetaCrisisChooseSecond`); once all players have chosen, each creates a nonlegendary
token copy of their first creature and puts `+1/+1` counters equal to their second creature's
power (if chosen) onto that token. -/
def stepMetaCrisisChooseFirst (g : Game) (remaining : Array PlayerId)
    (chosen : Array (PlayerId × ObjectId × Option ObjectId))
    (cause : EventCause) : Game × Option StepOutcome := Id.run do
  for i in [0:remaining.size] do
    if let some p := remaining[i]? then
      if g.stillInGame p then
        let cands : Array ObjectId :=
          (g.battlefield.filter fun o => g.controlledBy o p && g.isCreature o).map (·.id)
        if !cands.isEmpty then
          let tail := remaining.extract (i + 1) remaining.size
          let g1 := g.beginResolutionChoice p
            (.chooseObjects {
              candidates := cands
              prompt := "choose the first creature you control (to create a nonlegendary token copy of)"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .metaCrisisChooseFirst tail chosen cause
              liveZone? := some .battlefield
            })
            s!"{g.playerName p} chooses a creature they control to copy (Human–Time Lord Meta-Crisis)"
          return (g1, none)
  let (gFinal, createdIds) := chosen.foldl (fun (acc, ids) (p, firstId, secondId?) =>
    if !acc.stillInGame p then (acc, ids)
    else
      match acc.findObject? firstId with
      | none => (acc, ids)
      | some first =>
        let baseCard := acc.copiableValues first
        let tokCard : CardDef :=
          { baseCard with
            isToken := true
            supertypes := baseCard.supertypes.filter (· != .legendary) }
        let extraCtrs : CounterBag :=
          match secondId?.bind acc.findObject? with
          | some second =>
            let pw := acc.power second
            if pw > 0 then #[(.plusOnePlusOne, pw.toNat)] else #[]
          | none => #[]
        let (acc1, tok) := acc.createToken p tokCard (extraCounters := extraCtrs) (cause := some cause)
        (acc1, ids.push tok.id)) (g, #[])
  return (gFinal, some { objects := createdIds, createdCount := createdIds.size, succeeded := !createdIds.isEmpty })

/-- *Human–Time Lord Meta-Crisis*: after `p` chooses `firstId`, prompt `p` to optionally choose
a second distinct creature they control (whose power sets `+1/+1` counters on the copy token). -/
def stepMetaCrisisChooseSecond (g : Game) (p : PlayerId) (firstId : ObjectId)
    (remaining : Array PlayerId) (chosen : Array (PlayerId × ObjectId × Option ObjectId))
    (cause : EventCause) : Game × Option StepOutcome :=
  let otherCands : Array ObjectId :=
    (g.battlefield.filter fun o => g.controlledBy o p && g.isCreature o && o.id != firstId).map (·.id)
  if otherCands.isEmpty then
    g.stepMetaCrisisChooseFirst remaining (chosen.push (p, firstId, none)) cause
  else
    let g1 := g.beginResolutionChoice p
      (.chooseObjects {
        candidates := otherCands
        prompt := "may choose a second creature you control (its power gives +1/+1 counters to the copy), or decline"
        policy := .range 0 1 true
        defaultPick := .first 1
        action := .metaCrisisChooseSecond firstId remaining chosen cause
        liveZone? := some .battlefield
      })
      s!"{g.playerName p} may choose a second creature they control (Human–Time Lord Meta-Crisis)"
    (g1, none)

/-- Secret binary choice by each opponent (`Prisoner's Dilemma`, ruling 22): each opponent in
`remaining` secretly chooses `optA` (`true`) or `optB` (`false`); once all choices are collected,
reveal them simultaneously and deal `dmgAllA` (all A), `dmgAllB` (all B), or `dmgMixedA` (to each
opponent who chose A when choices differ). -/
def stepSecretBinaryChoiceDamage (g : Game) (controller : PlayerId)
    (sourceId? : Option ObjectId) (optA optB : String)
    (dmgAllA dmgAllB dmgMixedA : Nat) (remaining : Array PlayerId)
    (choices : Array (PlayerId × Bool)) (cause : EventCause) : Game := Id.run do
  for i in [0:remaining.size] do
    if let some p := remaining[i]? then
      if g.stillInGame p then
        let tail := remaining.extract (i + 1) remaining.size
        return g.beginResolutionChoice p
          (.chooseOption (.secretBinaryChoiceDamage controller sourceId? optA optB
            dmgAllA dmgAllB dmgMixedA tail choices cause))
          s!"{g.playerName p} secretly chooses {optA} (0) or {optB} (1)"
  let liveChoices := choices.filter fun (opp, _) => g.isLivingOpponentOf controller opp
  if liveChoices.isEmpty then return g
  let mut g := g.logMsg "Secret choices are revealed"
  for (opp, choseA) in liveChoices do
    g := g.logMsg s!"{g.playerName opp} chose {if choseA then optA else optB}"
  let allA := liveChoices.all (·.2)
  let allB := liveChoices.all (!·.2)
  let dmgList : Array (PlayerId × Nat) :=
    if allA then liveChoices.map (fun (p, _) => (p, dmgAllA))
    else if allB then liveChoices.map (fun (p, _) => (p, dmgAllB))
    else liveChoices.filterMap (fun (p, choseA) => if choseA then some (p, dmgMixedA) else none)
  let srcObj? := sourceId?.bind g.findObject?
  let srcSnap? := srcObj?.map g.snapshotDamageSource |>.orElse (fun _ => sourceId?.bind g.lastKnownBefore?)
  if !dmgList.isEmpty then
    g := g.withBatch (some cause) fun gB =>
      dmgList.foldl (fun acc (opp, amt) =>
        if amt > 0 then
          acc.dealDamageToPlayer opp (Int.ofNat amt) (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
        else acc) gB
  return g

/-- Rejoin the Fight: starting with the next opponent in turn order, each opponent chooses a
distinct matching card in `zones`, then all chosen cards return to the battlefield under
`controller`'s control simultaneously. -/
def stepEachOpponentChooseDistinctToBattlefield (g : Game) (controller : PlayerId)
    (zones : ZoneSetSpec) (filter : ObjectPred) (remainingPlayers : Array PlayerId)
    (chosen : Array ObjectId) (cause : EventCause) : Game := Id.run do
  let env : EvalEnv := { controller := controller }
  let cands : Array ObjectId :=
    (EvalExpr.evalObjects g env (.inZones zones filter)).filterMap fun
      | .live o => if chosen.contains o.id then none else some o.id
      | .lki _ => none
  if !cands.isEmpty then
    for i in [0:remainingPlayers.size] do
      if let some p := remainingPlayers[i]? then
        if g.stillInGame p then
          let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
          return g.beginResolutionChoice p
            (.chooseObjects {
              candidates := cands
              prompt := "choose a card that hasn't been chosen"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .eachOpponentChooseDistinctToBattlefield controller zones filter tail chosen cause
            })
            s!"{g.playerName p} chooses a card to return to the battlefield"
  let uniq : Array ObjectId := chosen.foldl (fun acc id => if acc.contains id then acc else acc.push id) #[]
  if uniq.isEmpty || !g.stillInGame controller then return g
  return g.withBatch (some cause) fun g =>
    g.enterBattlefieldBatch controller uniq
      (entryLog := .enters) (cause := some cause)

/-- Snort / Ruin Grinder / Step Between Worlds (`shuffleHandGraveyard := true`, ruling 10498):
in APNAP order, each eligible player decides whether to discard their hand (or shuffle their
hand and graveyard into their library, even if both are empty) and draw `drawCount` cards;
all YES players then act together and draw `drawCount` cards, returning those YES players in
`StepOutcome.players`. -/
def stepEachMayDiscardHandAndDraw (g : Game) (drawCount : Nat)
    (remainingPlayers : Array PlayerId) (choseYes : Array PlayerId)
    (cause : EventCause) (shuffleHandGraveyard : Bool := false) : Game × Option StepOutcome := Id.run do
  for i in [0:remainingPlayers.size] do
    if let some p := remainingPlayers[i]? then
      if g.stillInGame p then
        let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
        let prompt :=
          if shuffleHandGraveyard then
            s!"{g.playerName p} may shuffle their hand and graveyard into their library and draw {drawCount} cards"
          else
            s!"{g.playerName p} may discard their hand and draw {drawCount} cards"
        let g1 := g.beginResolutionChoice p
          (.chooseOption (.eachMayDiscardHandAndDraw drawCount tail choseYes cause shuffleHandGraveyard))
          prompt
        return (g1, none)
  let yesLiving := choseYes.filter g.stillInGame
  if yesLiving.isEmpty then
    return (g, some { players := #[], succeeded := false })
  let mut g := g
  if shuffleHandGraveyard then
    g := g.withBatch (some cause) fun g => Id.run do
      let mut g := g
      for q in yesLiving do
        if let some pl := g.findPlayer? q then
          let moveIds := pl.hand ++ pl.graveyard
          for cid in moveIds do
            if (g.findObject? cid).isSome then
              let (g', _) := g.move cid (.library q) none (verb := some .shuffleIntoLibrary)
                (actor := some q) (cause := some cause)
              g := g'
          g := g.logMsg s!"{pl.name} shuffles their hand and graveyard ({moveIds.size} card(s)) into their library"
      return g
    for q in yesLiving do
      if g.stillInGame q && !g.over then
        g := g.shuffleThen q .none
    if drawCount > 0 then
      for q in yesLiving do
        if g.stillInGame q && !g.over then
          if g.pending != .none then
            g := g.chainWork (.draw q drawCount (some cause))
          else
            g := g.draw q drawCount (cause := some cause)
    return (g, some { players := yesLiving, succeeded := true })
  let pairs : Array (PlayerId × ObjectId) :=
    yesLiving.foldl (fun acc q => acc ++ (g.discardableHandIds q).map (q, ·)) #[]
  g :=
    if pairs.isEmpty then g
    else g.withBatch (some cause) fun g =>
      g.discardMultiHandIdsLoop pairs (logEach := true) (cause := some cause)
  for q in yesLiving do
    if !pairs.any (·.1 == q) then
      g := g.logMsg s!"{g.playerName q} discards their hand (0 cards)"
  if drawCount > 0 then
    for q in yesLiving do
      if g.stillInGame q && !g.over then
        g := g.draw q drawCount (cause := some cause)
  return (g, some { players := yesLiving, succeeded := true })

/-- Hollow Marauder (OTJ ruling 10732): in APNAP order, each still-legal target opponent with
cards in hand secretly chooses a card in hand; once all have chosen, all chosen cards are
discarded simultaneously, and `controller` draws a card for each still-legal target opponent
who did not discard a card matching `pred` (including opponents with empty hands). -/
def stepEachDiscardThenDrawIfNot (g : Game) (controller : PlayerId) (pred : ObjectPred)
    (allTargets remainingPlayers : Array PlayerId) (chosen : Array (PlayerId × ObjectId))
    (cause : EventCause) : Game × Option StepOutcome := Id.run do
  for i in [0:remainingPlayers.size] do
    if let some p := remainingPlayers[i]? then
      if g.stillInGame p then
        let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
        let handCands := g.discardableHandIds p
        if !handCands.isEmpty then
          let g1 := g.beginResolutionChoice p
            (.chooseObjects {
              candidates := handCands
              prompt := "choose a card in your hand to discard"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .eachDiscardThenDrawIfNot controller pred allTargets tail chosen cause
              acceptDiscardAlias := true
            })
            s!"{g.playerName p} chooses a card to discard"
          return (g1, none)
  let (g1, (discIds, matchedPlayers)) := g.withBatchReturn (some cause) fun g => Id.run do
    let mut g := g
    let mut ids : Array ObjectId := #[]
    let mut matched : Array PlayerId := #[]
    for (p, oid) in chosen do
      if let some cur := g.findObject? oid then
        if cur.zone == .hand cur.owner && cur.owner == p && isDiscardableCard cur then
          let nm := g.name cur
          let matchesPred := EvalExpr.evalObjectPred g { controller := p } (.live cur) pred
          let (g', _) := g.move oid (.graveyard cur.owner) none (verb := some .discard)
            (actor := some p) (cause := some cause)
          g := g'.logMsg s!"{g.playerName p} discards {nm}"
          if (g.followMovedToZone? oid (· != .hand p)).isSome then
            ids := ids.push oid
            if matchesPred && !matched.contains p then
              matched := matched.push p
    return (g, (ids, matched))
  let drawCount := (allTargets.filter fun q => g1.stillInGame q && !matchedPlayers.contains q).size
  let g2 :=
    if drawCount > 0 && g1.stillInGame controller && !g1.over then
      if g1.pending != .none then
        g1.chainWork (.draw controller drawCount (some cause))
      else
        g1.draw controller drawCount (cause := some cause)
    else g1
  return (g2, some { objects := discIds, movedCount := discIds.size, succeeded := !discIds.isEmpty })

/-- Sundering Titan: for each subtype in `remainingSubtypes` that has at least one matching
permanent in `pool`, have `chooser` pick one (auto-picking if exactly 1 candidate, skipping
if 0 candidates, never excluding already-chosen lands so a dual/triome land can be chosen
more than once). Once all subtypes are processed, return the deduplicated chosen ids in
`StepOutcome.objects` so the following destroy happens simultaneously with no priority window. -/
def stepChooseOnePerSubtype (g : Game) (chooser : PlayerId) (pool : ObjectFilter)
    (remainingSubtypes : Array CardSubtype) (chosen : Array ObjectId) :
    Game × Option StepOutcome := Id.run do
  let env : EvalEnv := { controller := chooser }
  let poolObjs := (resolveLiveObjects g env pool.toExpr).filter (·.isOnBattlefield)
  let mut chosen := chosen
  for i in [0:remainingSubtypes.size] do
    if let some sub := remainingSubtypes[i]? then
      let tail := remainingSubtypes.extract (i + 1) remainingSubtypes.size
      let cands := (poolObjs.filter (g.hasSubtype · sub)).map (·.id)
      if !cands.isEmpty then
        if h1 : cands.size = 1 then
          chosen := chosen.push (cands[0]'(by omega))
        else if g.stillInGame chooser then
          let g1 := g.beginResolutionChoice chooser
            (.chooseObjects {
              candidates := cands
              prompt := s!"choose a {sub.englishName}"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .chooseOnePerSubtype chooser pool tail chosen
            })
            s!"{g.playerName chooser} chooses a {sub.englishName}"
          return (g1, none)
  let deduped := chosen.foldl (fun acc id => if acc.contains id then acc else acc.push id) #[]
  let gLog :=
    if deduped.isEmpty then g
    else
      let names := String.intercalate ", " (deduped.toList.map fun id => (g.findObject? id).map g.name |>.getD "a land")
      g.logMsg s!"{g.playerName chooser} chooses {names}"
  return (gLog, some { objects := deduped, succeeded := !deduped.isEmpty })

/-- Winnowing: for each living player in `remainingPlayers` who controls at least one
permanent matching `filter`, have `chooser` pick one; once all players have been chosen for,
each player simultaneously sacrifices all other matching permanents they control that don't
share a creature type with their chosen permanent (CR 205.3m). -/
def stepChooseOnePerPlayerUnshared (g : Game) (chooser : PlayerId) (filter : ObjectPred)
    (remainingPlayers : Array PlayerId) (chosen : Array (PlayerId × ObjectId))
    (cause : EventCause) : Game := Id.run do
  let env : EvalEnv := { controller := chooser }
  let mut chosen := chosen
  for i in [0:remainingPlayers.size] do
    if let some targetP := remainingPlayers[i]? then
      if g.stillInGame targetP then
        let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
        let cands := ((g.permanentsOf targetP).filter fun o =>
          EvalExpr.evalObjectPred g env (.live o) filter).map (·.id)
        if !cands.isEmpty then
          if h1 : cands.size = 1 then
            chosen := chosen.push (targetP, cands[0]'(by omega))
          else if g.stillInGame chooser then
            return g.beginResolutionChoice chooser
              (.chooseObjects {
                candidates := cands
                prompt := s!"choose a creature {g.playerName targetP} controls"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .chooseOnePerPlayerUnshared chooser filter tail chosen cause
                subjectPlayer? := some targetP
              })
              s!"{g.playerName chooser} chooses a creature {g.playerName targetP} controls"
  let mut toSac : Array GameObject := #[]
  for (p, keepId) in chosen do
    if g.stillInGame p then
      let keepTypes : Array CardSubtype :=
        match g.findObject? keepId with
        | some ko => (g.subtypes ko).filter CardSubtype.isCreatureType
        | none => #[]
      for o in g.permanentsOf p do
        if o.id != keepId && EvalExpr.evalObjectPred g env (.live o) filter then
          let oTypes := (g.subtypes o).filter CardSubtype.isCreatureType
          if !oTypes.any (keepTypes.contains ·) then
            toSac := toSac.push o
  if toSac.isEmpty then return g
  let preBf := g.battlefield
  return g.withBatch (some cause) fun g =>
    toSac.foldl (fun g o =>
      match g.findObject? o.id with
      | some cur =>
        if cur.isOnBattlefield then
          let ownerCtrl := (g.controllerOf cur).getD cur.owner
          g.sacrificeToGraveyard cur s!"{g.playerName ownerCtrl} sacrifices {g.name cur}"
            (cause := some cause) (preBattlefield := some preBf)
        else g
      | none => g) g

/-- Prompt `chooser` to pick `loEff..hiEff` cards from `eligible` and place them into `dest`
with `mods`, then place each owner's remaining cards according to `rest`. -/
def promptInspectTakeMatching (g : Game) (chooser : PlayerId)
    (ownersLooked : Array (PlayerId × Array ObjectId)) (eligible : Array ObjectId)
    (lo hi : Nat) (dest : DestZoneSpec) (mods : MoveMods) (rest : RestPlacement)
    (cause : EventCause) (revealTaken : Bool)
    (secondTake? : Option (ObjectPred × ExprCountRange × DestZoneSpec × MoveMods) := none)
    (splitDest? : Option (ObjectPred × DestZoneSpec × MoveMods) := none)
    (distinctNames : Bool := false)
    (maxTotalManaValue? : Option Nat := none)
    (attachEquipmentTo? : Option ObjectExpr := none)
    (distinctPowers : Bool := false)
    (splitDestOptional : Bool := false)
    (requireAtLeastOne : Bool := false)
    (pendingFirstPicks : Array ObjectId := #[]) :
    Game × Option StepOutcome × Array InterpCont :=
  let loEff := min lo eligible.size
  let hiEff := min hi eligible.size
  let canDecline := loEff == 0
  let anyNum := canDecline && hi ≥ 100
  let prompt :=
    match dest with
    | .hand _ =>
      if canDecline then
        if revealTaken then
          if hiEff == 1 then "may reveal a matching card and put it into your hand, or decline"
          else s!"may reveal up to {hiEff} matching card(s) and put them into your hand, or decline"
        else
          if hiEff == 1 then "may put a matching card into your hand, or decline"
          else s!"may put up to {hiEff} matching card(s) into your hand, or decline"
      else if loEff == hiEff then
        if loEff == 1 then
          if revealTaken then "reveal a matching card and put it into your hand"
          else "put a matching card into your hand"
        else s!"choose {loEff} matching card(s) to put into your hand"
      else s!"choose {loEff} to {hiEff} matching card(s) to put into your hand"
    | .battlefield _ =>
      if mods.assimilateOnEnter then
        if canDecline then s!"may choose up to {hiEff} revealed card(s) to assimilate, or decline"
        else if loEff == 1 && hiEff == 1 then "choose a revealed card to assimilate"
        else if loEff == hiEff then s!"choose {loEff} revealed card(s) to assimilate"
        else s!"choose {loEff} to {hiEff} revealed card(s) to assimilate"
      else
        let tapStr := if mods.tapped then " tapped" else ""
        if anyNum then s!"may put any number of matching cards onto the battlefield{tapStr}, or decline"
        else if canDecline then
          if hiEff == 1 then s!"may put a matching card onto the battlefield{tapStr}, or decline"
          else s!"may put up to {hiEff} matching card(s) onto the battlefield{tapStr}, or decline"
        else if loEff == hiEff then
          if loEff == 1 then s!"put a matching card onto the battlefield{tapStr}"
          else s!"put {loEff} matching card(s) onto the battlefield{tapStr}"
        else s!"put {loEff} to {hiEff} matching card(s) onto the battlefield{tapStr}"
    | _ =>
      if canDecline then s!"may choose up to {hiEff} matching card(s), or decline"
      else if loEff == hiEff then s!"choose {loEff} matching card(s)"
      else s!"choose {loEff} to {hiEff} matching card(s)"
  let logMsg :=
    match dest with
    | .hand _ =>
      if canDecline then
        if revealTaken then s!"{g.playerName chooser} may reveal a card from among them and put it into their hand"
        else s!"{g.playerName chooser} may put a card from among them into their hand"
      else s!"{g.playerName chooser} chooses card(s) from among them to put into their hand"
    | .battlefield _ =>
      if mods.assimilateOnEnter then
        s!"{g.playerName chooser} chooses a revealed card to assimilate"
      else if anyNum then s!"{g.playerName chooser} may put any number of matching cards onto the battlefield"
      else if canDecline then s!"{g.playerName chooser} may put a card from among them onto the battlefield"
      else s!"{g.playerName chooser} puts card(s) from among them onto the battlefield"
    | _ =>
      s!"{g.playerName chooser} chooses card(s) from among them"
  let defaultPick : ObjectChoiceDefault :=
    if mods.mayTransformOnEnter && canDecline then .decline
    else if distinctPowers then .distinctPowers hiEff
    else if distinctNames then .distinctNames hiEff
    else if anyNum then .all
    else .first (if loEff > 0 then loEff else hiEff)
  (g.beginResolutionChoice chooser
    (.chooseObjects {
      candidates := eligible
      prompt
      policy := .range loEff hiEff canDecline distinctNames maxTotalManaValue?
      defaultPick
      action := .resumeInterp
      autoResolveOnSingle := loEff > 0 && loEff == hiEff
      distinctPowers := distinctPowers
    })
    logMsg,
   none,
   #[.onObjectsChoice (.putLookedAndRest chooser ownersLooked dest mods rest cause revealTaken secondTake? splitDest? attachEquipmentTo? splitDestOptional requireAtLeastOne pendingFirstPicks)])

/-- Advance one step of a `.sequentialPicks` sequence (CR 608.2c, e.g. Memories Returning):
when `byChosenOpponent[0]?` is `true` and `chosenOpp?` is `none`, first have the controller
choose an opponent (auto-selecting when there is only one living opponent), then prompt
the active chooser to pick one card for `picks[0]` (auto-moving when only 1 card remains). -/
def stepSequentialPick (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (chooser? : Option PlayerId) (owner : PlayerId) (remaining : Array ObjectId)
    (picks : Array (DestZoneSpec × MoveMods)) (rest : RestPlacement)
    (cause : EventCause) (byChosenOpponent : Array Bool := #[])
    (chosenOpp? : Option PlayerId := none) : Game × Array InterpCont :=
  let liveRem := remaining.filter fun id => (g.findObject? id).isSome
  match picks[0]? with
  | none =>
    let g :=
      if rest == .leaveInPlace || (liveRem.isEmpty && rest != .shuffleIntoLibrary) || !g.stillInGame owner then g
      else g.finishInspectLibraryRest owner rest liveRem cause
    (g, #[])
  | some (dest, mods) =>
    if liveRem.isEmpty then
      let g :=
        if rest == .shuffleIntoLibrary && g.stillInGame owner then
          g.finishInspectLibraryRest owner rest #[] cause
        else g
      (g, #[])
    else if h1 : liveRem.size = 1 then
      let oid := liveRem[0]'(by omega)
      let (g1, (moveCs, paused)) := g.withBatchReturn (some cause) fun g =>
        let (g', cs) := execMoveLoopStep g env ctx #[oid] dest .put mods cause
        (g', (cs, g'.sbaPaused || g'.pending != .none || g'.afterRandom != .none))
      if paused || !moveCs.isEmpty then
        let restConts :=
          if rest == .shuffleIntoLibrary && g1.stillInGame owner then
            #[.afterRevealUntil owner #[] true #[] cause (some rest)]
          else #[]
        (g1, restConts ++ moveCs)
      else if rest == .shuffleIntoLibrary && g1.stillInGame owner then
        (g1.finishInspectLibraryRest owner rest #[] cause, #[])
      else
        (g1, #[])
    else
      let isOppStep := byChosenOpponent[0]?.getD false
      if isOppStep && chosenOpp?.isNone then
        let opps := (g.livingOpponents ctx.controller).map (·.id)
        if h1 : opps.size = 1 then
          let opp := opps[0]'(by omega)
          let destDesc :=
            match dest with
            | .hand _ => "put into hand"
            | .exile => "exile"
            | .library _ .bottom _ _ => "put on the bottom of library"
            | .library _ .top _ _ => "put on top of library"
            | .library _ _ _ _ => "put into library"
            | .graveyard => "put into graveyard"
            | .command => "put into the command zone"
            | .battlefield _ => "put onto the battlefield"
          let baseChooser := chooser?.getD ctx.controller
          let g1 := g.beginResolutionChoice opp
            (.chooseObjects {
              candidates := liveRem
              prompt := s!"choose one of the looked-at cards to {destDesc}"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .resumeInterp
              subjectPlayer? := some owner
            })
            s!"{g.playerName opp} chooses a card to {destDesc}"
          (g1, #[.onObjectsChoice (.sequentialPickStep baseChooser owner liveRem picks rest cause byChosenOpponent (some opp))])
        else if opps.size > 1 && g.stillInGame ctx.controller then
          let baseChooser := chooser?.getD ctx.controller
          let g1 := g.beginResolutionChoice ctx.controller
            (.chooseOption (.player opps none "choose an opponent to choose one of the looked-at cards"))
            s!"{g.playerName ctx.controller} chooses an opponent to choose one of the looked-at cards"
          (g1, #[.afterChooseSeqPickOpponent baseChooser owner liveRem picks byChosenOpponent rest cause])
        else
          let g :=
            if rest == .leaveInPlace || !g.stillInGame owner then g
            else g.finishInspectLibraryRest owner rest liveRem cause
          (g, #[])
      else
        let effChooser? :=
          if isOppStep then chosenOpp?.filter g.stillInGame
          else chooser?.filter g.stillInGame
        match effChooser? with
        | none =>
          let g :=
            if rest == .leaveInPlace || !g.stillInGame owner then g
            else g.finishInspectLibraryRest owner rest liveRem cause
          (g, #[])
        | some activeChooser =>
          let baseChooser := chooser?.getD ctx.controller
          let destDesc :=
            match dest with
            | .hand _ => "put into hand"
            | .exile => "exile"
            | .library _ .bottom _ _ => "put on the bottom of library"
            | .library _ .top _ _ => "put on top of library"
            | .library _ _ _ _ => "put into library"
            | .graveyard => "put into graveyard"
            | .command => "put into the command zone"
            | .battlefield _ => "put onto the battlefield"
          let g1 := g.beginResolutionChoice activeChooser
            (.chooseObjects {
              candidates := liveRem
              prompt := s!"choose one of the looked-at cards to {destDesc}"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .resumeInterp
              subjectPlayer? := some owner
            })
            s!"{g.playerName activeChooser} chooses a card to {destDesc}"
          (g1, #[.onObjectsChoice (.sequentialPickStep baseChooser owner liveRem picks rest cause byChosenOpponent chosenOpp?)])

/-- Execute `action` and `rest` placement on the `(player, hits, missed)` tuples
collected by `.revealUntil` (both revealing and `exileWhileRevealing := true`),
preserving post-replacement `StepOutcome` attribution across CR 616.1 pauses. -/
def finishRevealUntilAction (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (perPlayer : Array (PlayerId × Array ObjectId × Array ObjectId))
    (action : InspectAction) (rest : RestPlacement) (chooser? : Option PlayerId)
    (effCause : EventCause) :
    Game × Option StepOutcome × Array InterpCont :=
  let allHits : Array ObjectId := perPlayer.foldl (fun acc (_, hs, _) => acc ++ hs) #[]
  let totalShown : Nat := perPlayer.foldl (fun acc (_, hs, rs) => acc + hs.size + rs.size) 0
  let ownersLooked : Array (PlayerId × Array ObjectId) :=
    perPlayer.map fun (p, hs, rs) => (p, hs ++ rs)
  let shuffle := rest == .shuffleIntoLibrary
  let restContsFor (skipIds : Array ObjectId) : Array InterpCont :=
    if rest == .leaveInPlace then #[]
    else
      ownersLooked.reverse.filterMap fun (ownerP, shown) =>
        let pRest := shown.filter (!skipIds.contains ·)
        if pRest.isEmpty && !shuffle then none
        else some (.afterRevealUntil ownerP pRest shuffle #[] effCause (some rest))
  match action with
  | .none =>
    if rest == .bottomAnyOrder then
      -- Goblin Charbelcher pattern: no action on hits; return ALL revealed cards (nonlands + hit)
      -- to the bound continuation and place ALL revealed cards on the bottom in any order afterwards.
      let allShown : Array ObjectId := perPlayer.foldl (fun acc (_, hs, rs) => acc ++ rs ++ hs) #[]
      let postConts : Array InterpCont :=
        perPlayer.reverse.filterMap fun (p, hs, rs) =>
          let shown := rs ++ hs
          if shown.isEmpty then none
          else some (.afterRevealUntil p shown false #[] effCause (some rest))
      (g, some { objects := allShown, movedCount := allShown.size, revealedCount := totalShown, succeeded := !allShown.isEmpty }, postConts)
    else
      let g :=
        if rest == .leaveInPlace then
          match ctx.sourceId with
          | some sid =>
            let allExiled := perPlayer.foldl (fun acc (_, hs, rs) => acc ++ hs ++ rs) #[]
            allExiled.foldl (fun g oid =>
              if (g.findObject? oid).any (·.zone == .exile) then
                let g := g.changeObject oid (.exiledBy (some sid))
                g.changeObject sid (.pushLeaveTriggerExile oid)
              else g) g
          | none => g
        else g
      let postConts : Array InterpCont :=
        if rest == .leaveInPlace then #[]
        else
          perPlayer.reverse.filterMap fun (p, _, rs) =>
            if rs.isEmpty && !shuffle then none
            else some (.afterRevealUntil p rs shuffle #[] effCause (some rest))
      (g, some { objects := allHits, movedCount := allHits.size, revealedCount := totalShown, succeeded := !allHits.isEmpty }, postConts)
  | .moveAll (.battlefield under) mods filter =>
    let hits :=
      if filter == .anyObject then allHits
      else allHits.filter fun id =>
        (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) filter
    let moveStartIdx := g.events.size
    let simpleBf :=
      under == .controller && !mods.assimilateOnEnter && mods.enterCounters.isEmpty &&
        mods.enterCountersIf.isEmpty && mods.enterTypeMod?.isNone && mods.enterColorMod?.isNone && !mods.goaded &&
        !mods.attacking && !mods.enterLoseAllAbilities && !mods.mayTransformOnEnter &&
        mods.attachTo?.isNone && mods.enterAsPredefined?.isNone &&
        !mods.enterFaceDown && !mods.enterAsManifest &&
        mods.enterKeywords.all (· == Keyword.haste)
    let (g, moveCs, paused) : Game × Array InterpCont × Bool :=
      if simpleBf then
        let g1 := g.putHitsToBattlefield ctx.controller hits
          (haste := mods.enterKeywords.contains Keyword.haste)
          (tapped := mods.tapped) (cause := some effCause)
        (g1, #[], g1.sbaPaused || g1.pending != .none || g1.afterRandom != .none)
      else
        let (g1, (cs, p)) := g.withBatchReturn (some effCause) fun g =>
          let (g', cs) := execMoveLoopStep g env ctx hits (.battlefield under) .put mods effCause
          (g', (cs, g'.sbaPaused || g'.pending != .none || g'.afterRandom != .none))
        (g1, cs, p || !cs.isEmpty)
    if paused || !moveCs.isEmpty then
      let restConts :=
        match perPlayer.toList with
        | [(p, _, rs)] =>
          let pRest := if filter == .anyObject then rs else (allHits ++ rs).filter (!hits.contains ·)
          if rest == .leaveInPlace || (pRest.isEmpty && !shuffle) || !g.stillInGame p then #[]
          else #[.afterRevealUntil p pRest shuffle #[] effCause (some rest)]
        | _ => restContsFor hits
      (g, none, restConts ++ #[.afterInspectBattlefieldMove moveStartIdx] ++ moveCs)
    else
      let placedIds : Array ObjectId := (g.events.extract moveStartIdx g.events.size).filterMap fun e =>
        match e.change with
        | .rules (.zone (.moved _ after _ .battlefield ..)) => after.id
        | _ => none
      let ov : StepOutcome := {
        objects := placedIds
        movedCount := placedIds.size
        revealedCount := totalShown
        succeeded := !placedIds.isEmpty
      }
      match perPlayer.toList with
      | [(p, _, rs)] =>
        let pRest := if filter == .anyObject then rs else (allHits ++ rs).filter (!hits.contains ·)
        let g :=
          if rest == .leaveInPlace || (pRest.isEmpty && !shuffle) || !g.stillInGame p then g
          else g.finishInspectLibraryRest p rest pRest effCause
        (g, some ov, #[])
      | _ =>
        (g, some ov, restContsFor hits)
  | .distributeEachOpponent _ _ =>
    let p := perPlayer[0]?.map (·.1) |>.getD ctx.controller
    let pRest := perPlayer[0]?.map (·.2.2) |>.getD #[]
    let g := g.putHitsToBattlefield p allHits (cause := some effCause)
    if g.sbaPaused || g.pending != .none then
      (g, none, #[.afterRevealUntil p pRest shuffle allHits effCause])
    else
      let g := applyDackOnHits g p allHits effCause
      (g.restBottomCards p pRest shuffle (cause := some effCause), none, #[])
  | .moveAll dest mods filter =>
    let hits :=
      if filter == .anyObject then
        if dest == .graveyard && rest == .leaveInPlace then
          perPlayer.foldl (fun acc (_, hs, rs) => acc ++ rs ++ hs) #[]
        else allHits
      else allHits.filter fun id =>
        (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) filter
    -- Jodah, the Unifier (`revealUntil ... (exileWhileRevealing := true)` with `.moveAll .exile` + `castNow`):
    -- matched hits are already in exile; offer to cast them now while leaving uncast hits in exile
    -- and placing only the remaining (`pRest`) exiled cards on the bottom of the library.
    let alreadyInExileCastNow :=
      dest == .exile && !hits.isEmpty &&
        hits.all (fun id => (g.findObject? id).any (·.zone == .exile)) &&
        mods.grantPlayPerm?.any (·.castNow)
    let inLibraryCastNow :=
      dest == .exile && !hits.isEmpty &&
        hits.all (fun id => (g.findObject? id).any (fun o => match o.zone with | .library _ => true | _ => false)) &&
        mods.grantPlayPerm?.any (·.castNow)
    if alreadyInExileCastNow || inLibraryCastNow then
      match mods.grantPlayPerm? with
      | some gpp =>
        let g1 := offerResolutionCastOrPlay g env ctx (hits.filterMap g.findObject?) gpp effCause
        let opened := g1.pending != g.pending && g1.pending != .none
        match perPlayer.toList with
        | [(p, _, rs)] =>
          -- When casting directly from the library (e.g. Treasure Keeper), any uncast matched card
          -- also goes to the bottom of the library in random order alongside the other revealed cards;
          -- if the card was cast, its library `ObjectId` no longer exists and is filtered out.
          let pRest :=
            if inLibraryCastNow then allHits ++ rs
            else if filter == .anyObject then rs
            else (allHits ++ rs).filter (!hits.contains ·)
          if rest == .leaveInPlace || (pRest.isEmpty && !shuffle) || !g1.stillInGame p then
            (g1, none, #[])
          else if opened || g1.sbaPaused then
            (g1, none, #[.afterRevealUntil p pRest shuffle #[] effCause (some rest)])
          else
            (g1.finishInspectLibraryRest p rest pRest effCause, none, #[])
        | _ =>
          (g1, none, restContsFor hits)
      | none => (g, none, #[])
    else
    let (g, (moveCs, paused)) := g.withBatchReturn (some effCause) fun g =>
      let (g', cs) := execMoveLoopStep g env ctx hits dest .put mods effCause
      (g', (cs, g'.sbaPaused || g'.pending != .none || g'.afterRandom != .none))
    match perPlayer.toList with
    | [(p, _, rs)] =>
      let pRest := if filter == .anyObject then rs else (allHits ++ rs).filter (!hits.contains ·)
      if rest == .leaveInPlace || (pRest.isEmpty && !shuffle) || !g.stillInGame p then
        let ov? : Option StepOutcome :=
          match dest with
          | .hand _ =>
            if rest == .leaveInPlace then
              let movedHand := hits.filterMap fun id =>
                (g.followMovedToZone? id (fun | .hand _ => true | _ => false)).map (·.id)
              some { objects := movedHand, movedCount := movedHand.size, succeeded := !movedHand.isEmpty }
            else none
          | _ => none
        (g, ov?, moveCs)
      else if paused || !moveCs.isEmpty then
        (g, none, #[.afterRevealUntil p pRest shuffle #[] effCause (some rest)] ++ moveCs)
      else
        (g.finishInspectLibraryRest p rest pRest effCause, none, #[])
    | _ =>
      (g, none, restContsFor hits ++ moveCs)
  | .takeMatching filter cnt dest mods revealTaken _ secondTake? splitDest? groupConstraint? attachEqPred? altDestIf? splitDestOptional =>
    let altMatchesCond : Option (DestZoneSpec × MoveMods) :=
      match altDestIf? with
      | some (cond, altDest, altMods) =>
        if EvalExpr.evalCondition g env cond then some (altDest, altMods) else none
      | none => none
    match altMatchesCond, secondTake?, chooser?.filter g.stillInGame with
    | some (altDest, altMods), some st2@(f2, _, _, _), some ch =>
      let hasAnyElig := allHits.any fun id =>
        (g.findObject? id).any fun o =>
          EvalExpr.evalObjectPred g env (.live o) filter || EvalExpr.evalObjectPred g env (.live o) f2
      if hasAnyElig then
        let requireAtLeastOne := groupConstraint? == some .atLeastOneCombined
        let g1 := g.beginResolutionChoice ch
          (.chooseBool "put the chosen card(s) onto the battlefield instead of into your hand?"
            (defaultAns := .accept) (kind := .interp))
          s!"{g.playerName ch} chooses whether to put the chosen cards onto the battlefield or into their hand"
        (g1, none, #[.ext (.inspectAltDestChoice ch ownersLooked allHits filter cnt dest mods altDest altMods st2 rest effCause revealTaken none requireAtLeastOne)])
      else
        (g, some { objects := #[], movedCount := 0, movedCardsCount? := some 0, succeeded := false }, restContsFor #[])
    | _, _, _ =>
    let (dest, mods) := altMatchesCond.getD (dest, mods)
    let (lo, hi) := evalInterpCountRange g env cnt
    let eligible := allHits.filter fun id =>
      (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) filter
    let (distinctNames, distinctPowers, maxTotalMv?) : Bool × Bool × Option Nat :=
      match groupConstraint? with
      | some .distinctNames => (true, false, none)
      | some .distinctPowers => (false, true, none)
      | some (.totalManaValueAtMost capExpr) => (false, false, some (EvalExpr.evalValue g env capExpr).toNat)
      | _ => (false, false, none)
    let attachExpr? := attachEqPred?.map (.inZones .battlefield ·)
    let finishOrSecond (g0 : Game) (skipIds : Array ObjectId) (moveCs : Array InterpCont) :
        Game × Option StepOutcome × Array InterpCont :=
      let attachCs : Array InterpCont :=
        match attachExpr?, dest with
        | some ae, .battlefield _ =>
          if skipIds.isEmpty then #[]
          else #[.afterInspectAttachEquipment (chooser?.getD ctx.controller) skipIds ae effCause]
        | _, _ => #[]
      let ov? : Option StepOutcome :=
        if secondTake?.isNone && moveCs.isEmpty then
          some { objects := skipIds, movedCount := skipIds.size,
                 movedCardsCount? := some skipIds.size, succeeded := !skipIds.isEmpty }
        else none
      match secondTake?, chooser?.filter g0.stillInGame with
      | some (f2, cnt2, dest2, mods2), some ch =>
        let ownersRem := ownersLooked.map fun (op, ls) => (op, ls.filter (!skipIds.contains ·))
        (g0, none, #[.afterInspectSecondTake ch ownersRem f2 cnt2 dest2 mods2 rest effCause revealTaken] ++ attachCs ++ moveCs)
      | _, _ => (g0, ov?, restContsFor skipIds ++ attachCs ++ moveCs)
    if eligible.isEmpty || hi == 0 then
      finishOrSecond g #[] #[]
    else if lo > 0 && eligible.size ≤ lo && splitDest?.isNone && maxTotalMv?.isNone then
      let g :=
        if revealTaken then
          g.record (GameEvent.revealed g.turnNumber (chooser?.getD ctx.controller) eligible (cause := some effCause))
        else g
      let (g, moveCs) := g.withBatchReturn (some effCause) fun g =>
        execMoveLoopStep g env ctx eligible dest .put mods effCause
      finishOrSecond g eligible moveCs
    else
      match chooser?.filter g.stillInGame with
      | none => (g, none, restContsFor #[])
      | some chooser =>
        promptInspectTakeMatching g chooser ownersLooked eligible lo hi dest mods rest
          effCause revealTaken secondTake? splitDest? distinctNames maxTotalMv? attachExpr? distinctPowers splitDestOptional
  | .excludeOneThenCast excludeChooserExpr castPerm =>
    let liveHits := allHits.filter fun id => (g.findObject? id).any (·.zone == .exile)
    if liveHits.isEmpty then
      (g, none, restContsFor #[])
    else
      let oppChooser? := (EvalExpr.evalPlayer g env excludeChooserExpr).find? g.stillInGame
      match oppChooser? with
      | none =>
        let g1 := offerResolutionCastOrPlay g env ctx (liveHits.filterMap g.findObject?) castPerm effCause
        (g1, none, restContsFor #[])
      | some opp =>
        let g1 := g.beginResolutionChoice opp
          (.chooseObjects {
            candidates := liveHits
            prompt := "choose one of the exiled cards (the other exiled cards may be cast)"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .resumeInterp
          })
          s!"{g.playerName opp} chooses an exiled card"
        (g1, none, restContsFor #[] ++ #[.onObjectsChoice (.excludeOneThenCast ctx.controller liveHits castPerm effCause)])
  | .faceDownFaceUpPiles .. =>
    (g, none, restContsFor #[])
  | .exileOnePerControlledColor castPerm =>
    let allShown := ownersLooked.foldl (fun acc (_, xs) => acc ++ xs) #[]
    let controlledCols := Color.all.filter fun col =>
      (g.permanentsOf ctx.controller).any fun o => (g.colors o).contains col
    let g1 := g.stepExileOnePerControlledColor ctx.controller controlledCols.toArray allShown #[] castPerm rest effCause
    (g1, none, #[])
  | .takeOnePerCardType dest onlyTypesOf? =>
    let allShown := ownersLooked.foldl (fun acc (_, xs) => acc ++ xs) #[]
    let allowedTypes : Array CardType :=
      match onlyTypesOf? with
      | none => atraxaCardTypes
      | some ofExpr =>
        let views := EvalExpr.evalObjects g env ofExpr
        atraxaCardTypes.filter fun ct =>
          views.any fun v => EvalExpr.evalObjectPred g env v (.hasType ct)
    let g1 := g.stepTakeOnePerCardType ctx.controller allowedTypes allShown #[] dest rest effCause
    (g1, none, #[])
  | .takeOnePerExactColorPair dest =>
    let allShown := ownersLooked.foldl (fun acc (_, xs) => acc ++ xs) #[]
    let g1 := g.stepTakeOnePerExactColorPair ctx.controller allTenColorPairs allShown #[] dest rest effCause
    (g1, none, #[])
  | .splitIntoPiles .. =>
    (g, none, restContsFor #[])
  | .sequentialPicks picks byOpp =>
    let p := perPlayer[0]?.map (·.1) |>.getD ctx.controller
    let liveRem := allHits.filter fun id => (g.findObject? id).isSome
    let (g1, cs) := stepSequentialPick g env ctx chooser? p liveRem picks rest effCause byOpp none
    (g1, none, restContsFor liveRem ++ cs)

def execRevealUntilExileLoop (g : Game) (ctx : InterpCtx)
    (p : PlayerId) (remainingPids : Array PlayerId)
    (matchPred : ObjectPred) (limit : Nat)
    (hits missed : Array ObjectId)
    (done : Array (PlayerId × Array ObjectId × Array ObjectId))
    (action : InspectAction) (rest : RestPlacement) (chooser? : Option PlayerId)
    (cause : EventCause) (pendingTop? : Option ObjectId := none) :
    Game × Option StepOutcome × Array InterpCont := Id.run do
  let mut g := g
  let mut curP := p
  let mut remPids := remainingPids
  let mut curHits := hits
  let mut curMissed := missed
  let mut curDone := done
  let mut curPendingTop? := pendingTop?
  while true do
    let mut stuck := false
    if let some prevTop := curPendingTop? then
      curPendingTop? := none
      let env := interpEnv g ctx
      match g.followMovedToZone? prevTop (· == .exile) with
      | some moved =>
        g := g.logMsg s!"{g.playerName curP} exiles {g.name moved}"
        if EvalExpr.evalObjectPred g env (.live moved) matchPred then
          curHits := curHits.push moved.id
        else
          curMissed := curMissed.push moved.id
      | none =>
        if ((g.findPlayer? curP).bind (·.library.back?)) == some prevTop then
          stuck := true
    while !stuck && curHits.size < limit && g.stillInGame curP do
      let some top := (g.findPlayer? curP).bind (·.library.back?) | break
      let (g', _) := g.move top .exile none (cause := some cause)
      g := g'
      if g.sbaPaused then
        return (g, none, #[.afterRevealUntilExileLoop curP remPids matchPred limit curHits curMissed
          curDone action rest chooser? cause (some top)])
      let env := interpEnv g ctx
      match g.followMovedToZone? top (· == .exile) with
      | some moved =>
        g := g.logMsg s!"{g.playerName curP} exiles {g.name moved}"
        if EvalExpr.evalObjectPred g env (.live moved) matchPred then
          curHits := curHits.push moved.id
        else
          curMissed := curMissed.push moved.id
      | none =>
        if ((g.findPlayer? curP).bind (·.library.back?)) == some top then
          stuck := true
    curDone := curDone.push (curP, curHits, curMissed)
    match remPids[0]? with
    | some nextP =>
      curP := nextP
      remPids := remPids.extract 1 remPids.size
      curHits := #[]
      curMissed := #[]
    | none =>
      break
  let env := interpEnv g ctx
  return finishRevealUntilAction g env ctx curDone action rest chooser? cause

/-- Pause-safe loop for `InspectSource.exileUntilTotalMv` (e.g. Improvisation Capstone):
exiles cards from top of `p`'s library one at a time until cumulative mana value reaches
`minTotalMv` (or library empties), then executes `action` (e.g. offering to cast any number
of the exiled spells without paying their mana costs). -/
def execExileUntilTotalMvLoop (g : Game) (ctx : InterpCtx)
    (p : PlayerId) (minTotalMv totalMv : Nat) (exiled : Array ObjectId)
    (action : InspectAction) (chooser? : Option PlayerId) (cause : EventCause)
    (pendingTop? : Option ObjectId := none) :
    Game × Option StepOutcome × Array InterpCont := Id.run do
  let mut g := g
  let mut curMv := totalMv
  let mut curExiled := exiled
  let mut stuck := false
  if let some prevTop := pendingTop? then
    match g.followMovedToZone? prevTop (· == .exile) with
    | some moved =>
      g := g.logMsg s!"{g.playerName p} exiles {g.name moved}"
      curExiled := curExiled.push moved.id
      curMv := curMv + g.objectManaValue moved
    | none =>
      if ((g.findPlayer? p).bind (·.library.back?)) == some prevTop then
        stuck := true
  while !stuck && curMv < minTotalMv && g.stillInGame p do
    let some top := (g.findPlayer? p).bind (·.library.back?) | break
    let (g', _) := g.move top .exile none (cause := some cause)
    g := g'
    if g.sbaPaused then
      return (g, none, #[.afterExileUntilTotalMv p minTotalMv curMv curExiled action chooser? cause (some top)])
    match g.followMovedToZone? top (· == .exile) with
    | some moved =>
      g := g.logMsg s!"{g.playerName p} exiles {g.name moved}"
      curExiled := curExiled.push moved.id
      curMv := curMv + g.objectManaValue moved
    | none =>
      if ((g.findPlayer? p).bind (·.library.back?)) == some top then
        stuck := true
  let ov : StepOutcome := { objects := curExiled, movedCount := curExiled.size, succeeded := !curExiled.isEmpty }
  let env := interpEnv g ctx
  match action with
  | .moveAll .exile mods _ =>
    match mods.grantPlayPerm? with
    | some gpp =>
      let caster := chooser?.getD p
      if gpp.castNow && g.stillInGame caster then
        let castable := curExiled.filter fun id =>
          (g.findObject? id).any fun o =>
            o.zone == .exile && isCastableObject o && !g.isLand o &&
              gpp.filter?.all (evalCastFilter g env o)
        if !castable.isEmpty then
          let maxCasts := gpp.maxCasts?.getD castable.size
          let effExtraGeneric :=
            if gpp.extraGenericCostOpponentOnly &&
                (caster == env.controller || g.areTeammates env.controller caster) then 0
            else gpp.extraGenericCost
          let spec : ResolutionCastSpec :=
            { ResolutionCastSpec.exileCasts castable maxCasts with
              withoutPaying := gpp.freeCast
              anyMana := gpp.anyManaColor || gpp.anyManaType
              extraGenericCost := effExtraGeneric
              landsAllowed := gpp.landsAllowed
              payLifeInsteadOfMana := gpp.payLifeInsteadOfMana }
          g := g.beginResolutionChoice caster (.castDuringResolution spec)
            s!"{g.playerName caster} may cast any number of spells from among the exiled cards without paying their mana costs"
      return (g, some ov, #[])
    | none => return (g, some ov, #[])
  | _ => return (g, some ov, #[])

/-- Pause-safe CR 701.57a discover loop: exiles cards from top of `p`'s library until a
nonland card with mana value ≤ `maxMv` is exiled (pausing cleanly on `g.sbaPaused` via
`InterpCont.afterDiscoverLoop`), then offers a free cast with `InterpCont.afterDiscoverCast`
fallback to hand and random-bottom placement of missed cards. -/
def execDiscoverLoop (g : Game) (p : PlayerId) (maxMv : Nat)
    (missed : Array ObjectId) (cause : EventCause)
    (pendingFromId? : Option ObjectId := none) :
    Game × Option StepOutcome × Array InterpCont := Id.run do
  if g.sbaPaused then
    return (g, none, #[.afterDiscoverLoop p maxMv missed cause pendingFromId?])
  if !g.stillInGame p then
    return (g, none, #[])
  let mut g := g
  let mut missed := missed
  let mut hit? : Option ObjectId := none
  let mut stuck := false
  if let some prevTop := pendingFromId? then
    match g.followMovedToZone? prevTop (· == .exile) with
    | some o =>
      if !g.isLand o && g.objectManaValue o ≤ maxMv then
        hit? := some o.id
      else
        missed := missed.push o.id
    | none =>
      if ((g.findPlayer? p).bind (·.library.back?)) == some prevTop then
        stuck := true
  let mut fuel := ((g.findPlayer? p).map (·.library.size)).getD 0
  while fuel > 0 && hit?.isNone && !stuck && g.stillInGame p do
    fuel := fuel - 1
    match (g.findPlayer? p).bind (·.library.back?) with
    | none => break
    | some topId =>
      let (gNext, _) := g.move topId .exile none (cause := some cause)
      g := gNext
      if g.sbaPaused then
        return (g, none, #[.afterDiscoverLoop p maxMv missed cause (some topId)])
      match g.followMovedToZone? topId (· == .exile) with
      | some o =>
        if !g.isLand o && g.objectManaValue o ≤ maxMv then
          hit? := some o.id
        else
          missed := missed.push o.id
      | none =>
        if ((g.findPlayer? p).bind (·.library.back?)) == some topId then
          stuck := true
  match hit? with
  | none =>
    g := g.putRestOnBottomRandom p missed (cause := some cause)
    g := g.record (GameEvent.discovered g.turnNumber p maxMv cause)
    return (g.logMsg s!"{g.playerName p} discovers {maxMv} (no matching card found)", none, #[])
  | some hitId =>
    let hitName := ((g.findObject? hitId).map g.name).getD "a card"
    g := g.beginResolutionChoice p
      (.castDuringResolution {
        eligible := #[hitId]
        withoutPaying := true
        maxManaValue? := some (Int.ofNat maxMv)
        defaultTryCast := true
        agentTryCast := true
        prompt := s!"may cast {hitName} without paying its mana cost, or decline to put it into your hand"
      })
      s!"{g.playerName p} discovers {maxMv} ({hitName}): may cast without paying its mana cost or put into hand"
    return (g, some { objects := #[hitId], movedCount := 1, succeeded := true },
      #[.afterDiscoverCast p hitId missed cause maxMv])

/-- Pause-safe multi-player APNAP CR 701.57a Discover loop. -/
def execDiscoverPlayersLoopStep (g : Game) (remainingPids : Array PlayerId)
    (maxMv : Nat) (cause : EventCause) :
    Game × Option StepOutcome × Array InterpCont := Id.run do
  let mut g := g
  let mut ov? : Option StepOutcome := none
  for i in [0:remainingPids.size] do
    if let some p := remainingPids[i]? then
      let rem := remainingPids.extract (i + 1) remainingPids.size
      if g.stillInGame p then
        let (g1, curOv?, curConts) := execDiscoverLoop g p maxMv #[] cause
        g := g1
        if let some curOv := curOv? then
          ov? := some (mergeStepOutcomeOverride ov? curOv (appendObjects := true))
        if (!curConts.isEmpty || g.pending != .none || g.afterRandom != .none || g.sbaPaused) && !rem.isEmpty then
          -- LIFO continuation stack: push `afterDiscoverPlayersLoop` below `curConts`
          -- so `p`'s entire discover (exile loop, free-cast / hand fallback, and
          -- random-bottoming of missed cards) finishes before the next player starts.
          return (g, ov?, #[.afterDiscoverPlayersLoop rem maxMv cause] ++ curConts)
        else if !curConts.isEmpty then
          return (g, ov?, curConts)
  return (g, ov?, #[])

/-- Prompt `splitter` to separate `looked` into two piles, then let `pileChooser` pick one
(or let controller pick an opponent from `pileChooserOptions` first in multiplayer). -/
def promptSplitPiles (g : Game) (owner splitter pileChooser : PlayerId)
    (looked : Array ObjectId) (chosenDest otherDest : DestZoneSpec) (cause : EventCause)
    (pileChooserOptions : Array PlayerId := #[])
    (faceDownAndFaceUp : Bool := false) :
    Game × Array InterpCont :=
  let prompt :=
    if faceDownAndFaceUp then
      "separate the cards into a face-up pile and a face-down pile (choose cards for the face-up pile, or decline for an empty face-up pile)"
    else
      "separate the revealed cards into two piles (choose cards for pile 1, or decline for an empty pile 1)"
  let logMsg :=
    if faceDownAndFaceUp then
      s!"{g.playerName splitter} separates the {looked.size} cards into a face-up pile and a face-down pile"
    else
      s!"{g.playerName splitter} separates the {looked.size} revealed cards into two piles"
  (g.beginResolutionChoice splitter
    (.chooseObjects {
      candidates := looked
      prompt
      policy := .range 0 looked.size true
      defaultPick := .first ((looked.size + 1) / 2)
      action := .resumeInterp
      subjectPlayer? := some owner
    })
    logMsg,
   #[.onObjectsChoice (.splitPilesChoose splitter pileChooser looked chosenDest otherDest cause pileChooserOptions faceDownAndFaceUp)])

/-- Execute one step of `InspectAction.sequentialPicks` (e.g. Expressive Iteration):
pick 1 card from `remaining` for `picks[0]` (moving it to `dest` with `mods`) and
continue through remaining picks; once `remaining` or `picks` is exhausted, place
any leftover cards via `rest`. -/
@[noinline] private def execInspectTopCardsTakeMatching (g : Game) (env : EvalEnv)
    (chooser? : Option PlayerId) (p : PlayerId) (looked : Array ObjectId)
    (rest : RestPlacement) (filter : ObjectPred) (cnt : ExprCountRange)
    (dest : DestZoneSpec) (mods : MoveMods) (revealTaken chooseRandom : Bool)
    (secondTake? : Option (ObjectPred × ExprCountRange × DestZoneSpec × MoveMods))
    (splitDest? : Option (ObjectPred × DestZoneSpec × MoveMods))
    (groupConstraint? : Option GroupTargetConstraint)
    (attachEqPred? : Option ObjectPred)
    (cause : EventCause)
    (splitDestOptional : Bool := false) : Game × Option StepOutcome × Array InterpCont :=
  let (lo, hi) := evalInterpCountRange g env cnt
  let eligible := looked.filter fun id =>
    (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) filter
  let (distinctNames, distinctPowers, maxTotalMv?) : Bool × Bool × Option Nat :=
    match groupConstraint? with
    | some .distinctNames => (true, false, none)
    | some .distinctPowers => (false, true, none)
    | some (.totalManaValueAtMost capExpr) => (false, false, some (EvalExpr.evalValue g env capExpr).toNat)
    | _ => (false, false, none)
  let attachExpr? := attachEqPred?.map (.inZones .battlefield ·)
  let isLandFilter : Bool :=
    filter == .hasType .land || filter == .all #[.hasType .land, .isKind .card]
  if chooseRandom && dest == .battlefield .controller && rest == .bottomRandom && splitDest?.isNone then
    if eligible.isEmpty then
      let g := g.logMsg "No creature card was revealed"
      (g.putRestOnBottomRandom p looked (cause := some cause), none, #[])
    else if h1 : eligible.size = 1 then
      (g.resolveRandomCreatureReveal p looked (eligible[0]'(by omega)) (cause := some cause), none, #[])
    else
      let g := g.changes #[
        .stashedCause (some cause),
        .pending (.resolveRandom (.chooseObject eligible)),
        .afterRandom (.continueInterpreter p)]
      (g, none, #[.afterRandomObject (.putBattlefieldRestBottom p looked)])
  else if dest == .battlefield .controller && isLandFilter && mods.tapped &&
      !mods.mayTransformOnEnter && !mods.assimilateOnEnter &&
      rest == .shuffleIntoLibrary && lo == 0 && hi ≥ 100 && secondTake?.isNone && splitDest?.isNone &&
      maxTotalMv?.isNone && attachExpr?.isNone then
    match chooser? with
    | some chooser =>
      (g.offerCardChoice chooser eligible hi (.landsTappedGainLife 0)
        s!"{g.playerName chooser} chooses land cards to put onto the battlefield tapped"
        (cause := some cause), none, #[])
    | none =>
      (g.finishInspectLibraryRest p rest looked cause, none, #[])
  else if eligible.isEmpty || hi == 0 then
    let requireAtLeastOne := groupConstraint? == some .atLeastOneCombined
    match secondTake?, chooser? with
    | some (f2, cnt2, dest2, mods2), some ch =>
      (g, none, #[.afterInspectSecondTake ch #[(p, looked)] f2 cnt2 dest2 mods2 rest cause revealTaken requireAtLeastOne #[]])
    | _, _ =>
      let g :=
        if rest == .leaveInPlace then g
        else g.finishInspectLibraryRest p rest looked cause
      (g, some { objects := #[], movedCount := 0, succeeded := false }, #[])
  else
    let requireAtLeastOne := groupConstraint? == some .atLeastOneCombined
    let loEff :=
      if requireAtLeastOne then
        let hasSecondElig :=
          match secondTake? with
          | some (f2, _, _, _) =>
            looked.any fun id => (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) f2
          | none => false
        if hasSecondElig then lo else max lo 1
      else lo
    match chooser? with
    | some chooser =>
      promptInspectTakeMatching g chooser #[(p, looked)] eligible loEff hi dest mods rest
        cause revealTaken secondTake? splitDest? distinctNames maxTotalMv? attachExpr? distinctPowers splitDestOptional requireAtLeastOne #[]
    | none =>
      let g :=
        if rest == .leaveInPlace then g
        else g.finishInspectLibraryRest p rest looked cause
      (g, some { objects := #[], movedCount := 0, succeeded := false }, #[])

@[noinline] private def execInspectTopCardsSplitPiles (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (p : PlayerId) (looked : Array ObjectId)
    (splitterExpr pileChooserExpr : PlayerExpr) (chosenDest otherDest : DestZoneSpec)
    (faceDownAndFaceUp : Bool) (cause : EventCause) : Game × Option StepOutcome × Array InterpCont :=
  if faceDownAndFaceUp && splitterExpr == .you then
    (g.beginResolutionChoice p
      (.chooseObjects {
        candidates := looked
        prompt := "choose cards for the face-up pile"
        policy := .range 0 looked.size true
        defaultPick := .first ((looked.size + 1) / 2)
        action := .riddlesSplit looked
      })
      s!"{g.playerName p} separates {looked.size} cards into a face-up pile and a face-down pile",
     none, #[])
  else
    let splitters := (EvalExpr.evalPlayer g env splitterExpr).filter g.stillInGame
    let pileChoosers := (EvalExpr.evalPlayer g env pileChooserExpr).filter g.stillInGame
    let pileChooser := pileChoosers[0]?.getD ctx.controller
    let pileChooserOpts := if pileChoosers.size > 1 then pileChoosers else #[]
    if splitters.isEmpty then
      if !g.stillInGame pileChooser then (g, none, #[])
      else
        let (g1, cs) := g.withBatchReturn (some cause) fun g =>
          execMoveLoopStep g env ctx looked chosenDest .put {} cause
        (g1, none, cs)
    else if h1 : splitters.size = 1 then
      let (g1, conts) := promptSplitPiles g p (splitters[0]'(by omega)) pileChooser looked chosenDest otherDest cause pileChooserOpts faceDownAndFaceUp
      (g1, none, conts)
    else
      (g.beginResolutionChoice ctx.controller
        (.chooseOption (.player splitters none "choose an opponent to separate the cards into two piles"))
        s!"{g.playerName ctx.controller} chooses an opponent to separate the cards into two piles",
       none,
       #[.afterChoosePileSplitter pileChooser looked chosenDest otherDest cause])

@[noinline] def execInspectTopCards (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (chooser? : Option PlayerId) (spec : InspectLibrarySpec)
    (whoExpr : PlayerExpr) (countExpr : ValueExpr) (reveal : Bool)
    (cause : EventCause) : Game × Option StepOutcome × Array InterpCont :=
  let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
  let n := (EvalExpr.evalValue g env countExpr).toNat
  if !g.stillInGame p || n == 0 then (g, none, #[])
  else
    let looked := g.scryLookedIds p n
    let g :=
      if reveal then
        let g := g.record (GameEvent.revealed g.turnNumber p looked (cause := some cause))
        looked.foldl (fun g id =>
          match g.findObject? id with
          | some c => g.logMsg s!"{g.playerName p} reveals {g.name c}"
          | none => g) g
      else g.logLookAtTop p looked.size looked
    if looked.isEmpty then (g, some { objects := #[], succeeded := false }, #[])
    else
      match spec.action with
      | .none =>
        if spec.rest == .topAnyOrder && looked.size > 1 then
          match chooser? with
          | some chooser =>
            (g.beginResolutionChoice chooser
              (.orderObjects looked (.library p) "order the cards on top of your library (last listed on top)" (onTop := true))
              s!"{g.playerName chooser} puts the cards back on top of {g.playerName p}'s library in any order",
             some { objects := looked, succeeded := true }, #[])
          | none => (g, some { objects := looked, succeeded := true }, #[])
        else
          (g, some { objects := looked, succeeded := true }, #[])
      | .moveAll dest mods filter =>
        let chosen :=
          if filter == .anyObject then looked
          else looked.filter fun id =>
            (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) filter
        let rest := looked.filter (!chosen.contains ·)
        let (g, (moveCs, paused)) :=
          if chosen.isEmpty then (g, (#[], false))
          else
            g.withBatchReturn (some cause) fun g =>
              let (g', cs) := execMoveLoopStep g env ctx chosen dest .put mods cause
              (g', (cs, g'.sbaPaused || g'.pending != .none || g'.afterRandom != .none))
        if spec.rest == .leaveInPlace || (rest.isEmpty && spec.rest != .shuffleIntoLibrary) then
          (g, none, moveCs)
        else if paused || !moveCs.isEmpty then
          (g, none, #[.afterRevealUntil p rest (spec.rest == .shuffleIntoLibrary) #[] cause (some spec.rest)] ++ moveCs)
        else
          (g.finishInspectLibraryRest p spec.rest rest cause, none, #[])
      | .takeMatching filter cnt dest mods revealTaken chooseRandom secondTake? splitDest? groupConstraint? attachEqPred? altDestIf? splitDestOptional =>
        let altMatchesCond : Option (DestZoneSpec × MoveMods) :=
          match altDestIf? with
          | some (cond, altDest, altMods) =>
            if EvalExpr.evalCondition g env cond then some (altDest, altMods) else none
          | none => none
        match altMatchesCond, secondTake?, chooser?.filter g.stillInGame with
        | some (altDest, altMods), some st2@(f2, _, _, _), some ch =>
          let hasAnyElig := looked.any fun id =>
            (g.findObject? id).any fun o =>
              EvalExpr.evalObjectPred g env (.live o) filter || EvalExpr.evalObjectPred g env (.live o) f2
          if hasAnyElig then
            let requireAtLeastOne := groupConstraint? == some .atLeastOneCombined
            let g1 := g.beginResolutionChoice ch
              (.chooseBool "put the chosen card(s) onto the battlefield instead of into your hand?"
                (defaultAns := .accept) (kind := .interp))
              s!"{g.playerName ch} chooses whether to put the chosen cards onto the battlefield or into their hand"
            (g1, none, #[.ext (.inspectAltDestChoice ch #[(p, looked)] looked filter cnt dest mods altDest altMods st2 spec.rest cause revealTaken none requireAtLeastOne)])
          else
            let g :=
              if spec.rest == .leaveInPlace then g
              else g.finishInspectLibraryRest p spec.rest looked cause
            (g, some { objects := #[], movedCount := 0, movedCardsCount? := some 0, succeeded := false }, #[])
        | _, _, _ =>
        let (dest, mods) := altMatchesCond.getD (dest, mods)
        execInspectTopCardsTakeMatching g env chooser? p looked spec.rest
          filter cnt dest mods revealTaken chooseRandom secondTake? splitDest? groupConstraint? attachEqPred? cause splitDestOptional
      | .splitIntoPiles splitterExpr pileChooserExpr _ chosenDest otherDest faceDownAndFaceUp =>
        execInspectTopCardsSplitPiles g env ctx p looked splitterExpr pileChooserExpr chosenDest otherDest faceDownAndFaceUp cause
      | .faceDownFaceUpPiles countEachExpr pileChooserExpr chosenDest otherCastPerm otherRestDest =>
        -- Abstract Performance: exile top N face-down, then exile top N face-up; opponent picks a pile.
        let k := (EvalExpr.evalValue g env countEachExpr).toNat
        let (g, fdPile) := Id.run do
          let mut g := g
          let mut acc : Array ObjectId := #[]
          for _ in [0:k] do
            if let some topId := (g.findPlayer? p).bind (·.library.back?) then
              let (g1, _) := g.move topId .exile none (faceDown? := some true) (cause := some cause)
              g := g1
              if let some ex := g.followMovedToZone? topId (· == Zone.exile) then
                acc := acc.push ex.id
          return (g, acc)
        let (g, fuPile) := Id.run do
          let mut g := g
          let mut acc : Array ObjectId := #[]
          for _ in [0:k] do
            if let some topId := (g.findPlayer? p).bind (·.library.back?) then
              let (g1, _) := g.move topId .exile none (cause := some cause)
              g := g1
              if let some ex := g.followMovedToZone? topId (· == .exile) then
                acc := acc.push ex.id
          return (g, acc)
        let g := g.logMsg s!"{g.playerName p} exiles {fdPile.size} card(s) face down and {fuPile.size} card(s) face up"
        let opp? := (EvalExpr.evalPlayer g env pileChooserExpr).find? g.stillInGame
        match opp? with
        | some opp =>
          let g1 := g.beginResolutionChoice opp
            (.chooseOption (.mode (.interp false "face-down pile" none false 0) #[0, 1]
              "choose the face-down pile (mode 0) or the face-up pile (mode 1)"))
            s!"{g.playerName opp} chooses the face-down pile or the face-up pile"
          (g1, none, #[.afterFaceDownFaceUpPileChoice p fdPile fuPile chosenDest otherCastPerm otherRestDest cause none])
        | none =>
          (g, none, #[.afterFaceDownFaceUpPileChoice p fdPile fuPile chosenDest otherCastPerm otherRestDest cause (some 0)])
      | .excludeOneThenCast excludeChooserExpr castPerm =>
        let opp? := (EvalExpr.evalPlayer g env excludeChooserExpr).find? g.stillInGame
        match opp? with
        | some opp =>
          let g1 := g.beginResolutionChoice opp
            (.chooseObjects {
              candidates := looked
              prompt := "choose one of the cards to exclude"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .resumeInterp
            })
            s!"{g.playerName opp} chooses a card to exclude"
          (g1, none, #[.onObjectsChoice (.excludeOneThenCast p looked castPerm cause)])
        | none =>
          (offerResolutionCastOrPlay g env ctx (looked.filterMap g.findObject?) castPerm cause, none, #[])
      | .distributeEachOpponent _ _ =>
        (g.putHitsToBattlefield p looked (cause := some cause), none, #[])
      | .exileOnePerControlledColor castPerm =>
        let controlledCols := Color.all.filter fun col =>
          (g.permanentsOf ctx.controller).any fun o => (g.colors o).contains col
        let g1 := g.stepExileOnePerControlledColor ctx.controller controlledCols.toArray looked #[] castPerm spec.rest cause
        (g1, none, #[])
      | .takeOnePerCardType dest onlyTypesOf? =>
        let allowedTypes : Array CardType :=
          match onlyTypesOf? with
          | none => atraxaCardTypes
          | some ofExpr =>
            let views := EvalExpr.evalObjects g env ofExpr
            atraxaCardTypes.filter fun ct =>
              views.any fun v => EvalExpr.evalObjectPred g env v (.hasType ct)
        let g1 := g.stepTakeOnePerCardType ctx.controller allowedTypes looked #[] dest spec.rest cause
        (g1, none, #[])
      | .takeOnePerExactColorPair dest =>
        let g1 := g.stepTakeOnePerExactColorPair ctx.controller allTenColorPairs looked #[] dest spec.rest cause
        (g1, none, #[])
      | .sequentialPicks picks byOpp =>
        let (g1, cs) := stepSequentialPick g env ctx chooser? p looked picks spec.rest cause byOpp none
        (g1, none, cs)

@[noinline] private def execInspectRevealUntil (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (chooser? : Option PlayerId) (spec : InspectLibrarySpec)
    (whoExpr : PlayerExpr) (matchPred : ObjectPred) (countExpr : ValueExpr)
    (exileWhileRevealing : Bool) (cause : EventCause) :
    Game × Option StepOutcome × Array InterpCont :=
  let evalPids := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
  let pids : Array PlayerId :=
    if !evalPids.isEmpty then
      if evalPids.size > 1 then g.apnapOrder.filter evalPids.contains
      else evalPids
    else if whoExpr == .triggerPlayer .damagedPlayer then
      let fallback? :=
        (match ctx.targets[0]? with | some (Target.player q) => some q | _ => none)
          |>.orElse (fun _ => g.loggedLastCombatDamagePlayer)
          |>.orElse (fun _ => if exileWhileRevealing then none else g.firstLivingOpponent? ctx.controller)
      match fallback? with
      | some q => if g.stillInGame q then #[q] else #[]
      | none => #[]
    else #[]
  match pids[0]? with
  | none =>
    let g :=
      if exileWhileRevealing && whoExpr == .triggerPlayer .damagedPlayer then
        g.logMsg s!"{g.effectSourceName ctx.sourceId} didn't deal combat damage"
      else g
    (g, some { objects := #[], succeeded := false }, #[])
  | some firstP =>
    let limit := (EvalExpr.evalValue g env countExpr).toNat
    if limit == 0 then
      let g :=
        if !exileWhileRevealing && spec.rest == .shuffleIntoLibrary then
          pids.foldl (fun g p => g.restBottomCards p #[] true (cause := some cause)) g
        else g
      (g, some { objects := #[], succeeded := false }, #[])
    else
      let (g, effCause) :=
        match cause with
        | .oneShotEffect .. => (g, cause)
        | _ => g.allocDelayedCause (some ctx.controller) ctx.sourceId
      if exileWhileRevealing then
        execRevealUntilExileLoop g ctx firstP (pids.extract 1 pids.size) matchPred limit
          #[] #[] #[] spec.action spec.rest chooser? effCause
      else
        let (g, perPlayer) : Game × Array (PlayerId × Array ObjectId × Array ObjectId) :=
          pids.foldl (fun (g, acc) p =>
            let (g, hits, rest) := g.revealUntilCards p
              (fun o => EvalExpr.evalObjectPred g env (.live o) matchPred) limit (cause := some effCause)
            (g, acc.push (p, hits, rest))) (g, #[])
        finishRevealUntilAction g env ctx perPlayer spec.action spec.rest chooser? effCause

/-- Mill `count` cards for each player in `remainingPlayers`, pausing cleanly if a mill
replacement prompts, then apply `spec.action` to all cards milled since `startEventIdx`
that remain in public zones (graveyards or replacement exile, CR 701.17c / Gyruda MUL 14792). -/
def execMillInspectStep (g : Game) (_env : EvalEnv) (ctx : InterpCtx)
    (remainingPlayers : Array PlayerId) (count : Nat) (startEventIdx : Nat)
    (spec : InspectLibrarySpec) (cause : EventCause) :
    Game × Option StepOutcome × Array InterpCont := Id.run do
  let mut g := g
  for i in [0:remainingPlayers.size] do
    if let some pid := remainingPlayers[i]? then
      if g.stillInGame pid then
        let prevPending := g.pending
        let prevRandom := g.afterRandom
        g := g.mill pid count (cause := some cause)
        if g.sbaPaused || (g.pending != prevPending && g.pending != .none) ||
            (g.afterRandom != prevRandom && g.afterRandom != .none) then
          let rem := remainingPlayers.extract (i + 1) remainingPlayers.size
          return (g, none, #[.ext (.afterMillInspect rem count startEventIdx spec cause)])
  let envPost := interpEnv g ctx
  let milledPublic : Array ObjectId :=
    (g.events.extract startEventIdx g.events.size).foldl (fun acc ev =>
      match ev.change with
      | .rules (.zone (.moved _ after (.library _) toZone .mill _ _ _)) =>
        if isPublicZone toZone then
          match after.id.bind g.findObject? with
          | some o =>
            if o.zone == toZone && !acc.contains o.id then acc.push o.id else acc
          | none => acc
        else acc
      | _ => acc) #[]
  match spec.action with
  | .takeMatching filter cnt dest mods revealTaken _ secondTake? splitDest? groupConstraint? attachEqPred? altDestIf? splitDestOptional =>
    let (dest, mods) :=
      match altDestIf? with
      | some (cond, altDest, altMods) =>
        if EvalExpr.evalCondition g envPost cond then (altDest, altMods) else (dest, mods)
      | none => (dest, mods)
    let eligible := milledPublic.filter fun id =>
      (g.findObject? id).any fun o => EvalExpr.evalObjectPred g envPost (.live o) filter
    let (lo, hi) := evalInterpCountRange g envPost cnt
    let (distinctNames, distinctPowers, maxTotalMv?) : Bool × Bool × Option Nat :=
      match groupConstraint? with
      | some .distinctNames => (true, false, none)
      | some .distinctPowers => (false, true, none)
      | some (.totalManaValueAtMost capExpr) => (false, false, some (EvalExpr.evalValue g envPost capExpr).toNat)
      | _ => (false, false, none)
    let attachExpr? := attachEqPred?.map (.inZones .battlefield ·)
    let chooser? := (EvalExpr.evalPlayer g envPost spec.chooser).find? g.stillInGame
    if eligible.isEmpty || hi == 0 then
      return (g, some { objects := milledPublic, movedCount := milledPublic.size, succeeded := !milledPublic.isEmpty }, #[])
    else
      match chooser? with
      | some chooser =>
        return promptInspectTakeMatching g chooser #[] eligible lo hi dest mods .leaveInPlace
          cause revealTaken secondTake? splitDest? distinctNames maxTotalMv? attachExpr? distinctPowers splitDestOptional
      | none =>
        return (g, some { objects := milledPublic, movedCount := milledPublic.size, succeeded := !milledPublic.isEmpty }, #[])
  | _ =>
    return (g, some { objects := milledPublic, movedCount := milledPublic.size, succeeded := !milledPublic.isEmpty }, #[])

@[noinline] private def execInspectMillAndOutside (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (spec : InspectLibrarySpec) (cause : EventCause) :
    Game × Option StepOutcome × Array InterpCont :=
  match spec.source with
  | .millCards whoExpr countExpr =>
    let rawPids := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
    let pids :=
      if rawPids.size ≤ 1 then rawPids
      else
        let apnap := g.apnapOrder.filter fun p => g.stillInGame p && rawPids.contains p
        if apnap.isEmpty then rawPids else apnap
    let n := (EvalExpr.evalValue g env countExpr).toNat
    if pids.isEmpty then (g, none, #[])
    else
      let isSingleHandTake :=
        pids.size == 1 &&
          match spec.action with
          | .takeMatching _ _ (.hand _) .. => true
          | _ => false
      if isSingleHandTake then
        let p := pids[0]?.getD ctx.controller
        let g :=
          match spec.action with
          | .takeMatching filter cnt (.hand _) _ _ _ _ _ _ _ _ =>
            let types : Array CardType :=
              match filter with
              | .hasType ty => #[ty]
              | .any ps =>
                let ts := ps.filterMap fun | .hasType ty => some ty | _ => none
                if ts.size == ps.size then ts else #[]
              | _ => #[]
            match cnt with
            | .anyNumber =>
              g.millThenPutFromGy p n (fun o => EvalExpr.evalObjectPred g env (.live o) filter) (types := types)
            | _ =>
              let (lo, hi) := evalInterpCountRange g env cnt
              g.millThenChooseForHand p n (fun o => EvalExpr.evalObjectPred g env (.live o) filter) hi (lo > 0) (types := types)
          | _ => g.mill p n (cause := some cause)
        (g, none, #[])
      else
        execMillInspectStep g env ctx pids n g.events.size spec cause
  | .allButBottom whoExpr keepCount =>
    let faceDown : Bool :=
      match spec.action with
      | .moveAll _ mods => mods.enterFaceDown
      | _ => false
    let pids := EvalExpr.evalPlayer g env whoExpr
    let g := g.withBatch (some cause) fun g =>
      g.exileOpponentLibrariesLoop pids (keepCount := keepCount) (faceDown := faceDown)
    (g, none, #[])
  | .outsideTheGame whoExpr _ =>
    match (EvalExpr.evalPlayer g env whoExpr).find? g.stillInGame with
    | none => (g, none, #[])
    | some revealer =>
      if !g.canChooseOutsideGame ((g.controllingPlayerOf? revealer).getD revealer) revealer then
        (g.logMsg s!"{g.playerName revealer} cannot choose cards from outside the game while controlled by another player (CR 724.5b)", none, #[])
      else
        let g1 := g.materializeSideboard revealer
        let outCards := g1.outsideCards revealer
        let names := outCards.foldl (fun acc o =>
          let nm := g1.name o
          if acc.contains nm then acc else acc.push nm) (#[] : Array String)
        if names.size < 2 then
          (g1.logMsg s!"{g1.playerName revealer} has no two cards with different names outside the game", none, #[])
        else
          (g1.beginResolutionChoice revealer
            (.chooseObjects {
              candidates := outCards.map (·.id)
              prompt := "may reveal two cards with different names from outside the game, or decline"
              policy := .range 2 2 true (distinctNames := true)
              defaultPick := .distinctNames 2
              action := .resumeInterp
              liveZone? := some .outside
            })
            s!"{g1.playerName revealer} may reveal two cards with different names from outside the game",
           none,
           #[.onObjectsChoice (.extrapolateReveal revealer spec.chooser)])
  | _ => (g, none, #[])

@[noinline] def execInspectLibrary (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (spec : InspectLibrarySpec) (cause : EventCause) :
    Game × Option StepOutcome × Array InterpCont :=
  let chooser? := (EvalExpr.evalPlayer g env spec.chooser).find? g.stillInGame
  match spec.source with
  | .topCards whoExpr countExpr reveal =>
    execInspectTopCards g env ctx chooser? spec whoExpr countExpr reveal cause
  | .revealUntil whoExpr matchPred countExpr exileWhileRevealing =>
    execInspectRevealUntil g env ctx chooser? spec whoExpr matchPred countExpr exileWhileRevealing cause
  | .exileUntilTotalMv whoExpr minTotalMvExpr =>
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    let minMv := (EvalExpr.evalValue g env minTotalMvExpr).toNat
    if !g.stillInGame p then (g, some { objects := #[], succeeded := false }, #[])
    else
      let (g, effCause) :=
        match cause with
        | .oneShotEffect .. => (g, cause)
        | _ => g.allocDelayedCause (some ctx.controller) ctx.sourceId
      execExileUntilTotalMvLoop g ctx p minMv 0 #[] spec.action chooser? effCause
  | .exileAsManyAsYouChoose whoExpr =>
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    if !g.stillInGame p || ((g.findPlayer? p).map (·.library.isEmpty)).getD true then
      (g, some { objects := #[], movedCount := 0, succeeded := false }, #[])
    else
      let (g, effCause) :=
        match cause with
        | .oneShotEffect .. => (g, cause)
        | _ => g.allocDelayedCause (some ctx.controller) ctx.sourceId
      let g1 := g.beginResolutionChoice p
        (.chooseBool "may exile the top card of your library, or decline" (defaultAns := .decline) (kind := .interp))
        s!"{g.playerName p} may exile the top card of their library"
      (g1, none, #[.afterExileAsManyAsYouChoose p #[] effCause none none])
  | .millCards .. | .allButBottom .. | .outsideTheGame .. =>
    execInspectMillAndOutside g env ctx spec cause
  | .revealSideboardRandomUntil whoExpr matchPred =>
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    match g.findPlayer? p with
    | none => (g, some { objects := #[], succeeded := false }, #[])
    | some pl =>
      if !g.stillInGame p || pl.sideboard.isEmpty then
        (g, some { objects := #[], succeeded := false }, #[])
      else
        let matchIdx? := pl.sideboard.findIdx? fun cd =>
          let probeObj : GameObject := {
            id := noSourceSentinelId, printed := cd, owner := p, controller := some p, zone := .outside p
          }
          EvalExpr.evalObjectPred g { env with controller := p } (.live probeObj) matchPred
        match matchIdx? with
        | none =>
          (g.logMsg s!"{g.playerName p} reveals no matching card from their sideboard", some { objects := #[], succeeded := false }, #[])
        | some idx =>
          if hidx : idx < pl.sideboard.size then
            let cd := pl.sideboard[idx]
            let remSb := pl.sideboard.extract 0 idx ++ pl.sideboard.extract (idx + 1) pl.sideboard.size
            let g := g.changePlayer p (.sideboard remSb)
            let newId : ObjectId := ⟨g.nextObjectId⟩
            let exObj : GameObject := {
              id := newId, printed := cd, owner := p, controller := some p, zone := .exile, timestamp := g.timestamp + 1
            }
            let g := g.record (GameEvent.created g.turnNumber p (g.snapshot exObj) (cause := cause))
            let g := g.logMsg s!"{g.playerName p} reveals {cd.name} from their sideboard and exiles it"
            let g :=
              match spec.action with
              | .takeMatching _ _ _ mods _ _ _ _ _ _ _ =>
                match mods.grantPlayPerm? with
                | some perm =>
                  g.change (.pending (.resolutionChoice p (.castDuringResolution {
                    eligible := #[newId]
                    withoutPaying := perm.freeCast
                    acceptSingle := true
                    defaultTryCast := false
                    agentTryCast := true
                    prompt := s!"may cast {cd.name} (accept/cast), or decline"
                  })))
                | none => g
              | _ => g
            (g, some { objects := #[newId], movedCount := 1, succeeded := true }, #[])
          else (g, some { objects := #[], succeeded := false }, #[])

/-- Sequentially search a library for up to one distinct card matching each predicate
in `remainingPreds` (e.g. Lotuslight Dancers), then move all found cards together and
shuffle once (CR 701.19). -/
def stepSearchMulti (g : Game) (searcher : PlayerId) (remainingPreds : Array ObjectPred)
    (foundSoFar : Array ObjectId) (dest : SearchDest) (after : Option Instruction)
    (kind : String) (shufflesLibrary : Bool) (libraryOwner? : Option PlayerId)
    (exileRest : Bool) (searchZones : Array ZoneKind)
    (exileForController? : Option (PlayerId × Bool)) : Game :=
  let libOwner := libraryOwner?.getD searcher
  let env : EvalEnv := { controller := searcher }
  let rec go (preds : List ObjectPred) : Game :=
    match preds with
    | [] =>
      g.finishLibrarySearch searcher foundSoFar dest after kind (noneEligible := false)
        shufflesLibrary libraryOwner? exileRest searchZones exileForController? (some searcher)
    | p0 :: rest =>
      let cands : Array ObjectId :=
        if !searchZones.contains .library then #[]
        else
          match g.findPlayer? libOwner with
          | none => #[]
          | some pl =>
            pl.library.filter fun id =>
              !foundSoFar.contains id &&
                (g.findObject? id).any fun o =>
                  isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) p0
      if cands.isEmpty then
        go rest
      else
        g.beginResolutionChoice searcher
          (.chooseObjects {
            candidates := cands
            prompt := s!"search for up to 1 {kind} (or decline)"
            policy := .range 0 1 true
            defaultPick := .first 1
            action := .finishSearchMulti rest.toArray foundSoFar dest after kind
              shufflesLibrary libraryOwner? exileRest searchZones exileForController? (some searcher)
            searchDisplay? := some { kind, zones := searchZones, shufflesLibrary, distinctNames := false }
          })
          s!"{g.playerName searcher} searches their library"
  go remainingPreds.toList

def execSearchLibrary (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (spec : SearchLibrarySpec) (optional : Bool := false)
    (searcherOverride? : Option PlayerId := none) : Game :=
  let searcher? : Option PlayerId :=
    match searcherOverride? with
    | some p => if g.stillInGame p then some p else none
    | none => resolveLivingPlayerOpt g env (some spec.searcher) ctx.controller
  match searcher? with
  | none => g
  | some searcher =>
    let libOwner? : Option PlayerId :=
      match spec.zones.owner with
      | .any => some searcher
      | .ofPlayer pe => resolveLivingPlayerOpt g env (some pe) searcher
      | .matching pf => (EvalExpr.evalPlayerFilter g env pf).find? g.stillInGame
    match libOwner? with
    | none => g
    | some libOwner =>
      let alsoHand := spec.zones.zones.contains .hand
      let alsoGraveyard := spec.zones.zones.contains .graveyard
      let includeLibrary := spec.zones.zones.contains .library
      let alsoOutside := spec.zones.zones.contains .outside
      let searchCtrl :=
        (if includeLibrary && libOwner == searcher then g.searchControllerOverride? searcher else none).getD searcher
      let allowOutside := alsoOutside &&
        g.canChooseOutsideGame ((g.controllingPlayerOf? searchCtrl).getD searchCtrl) libOwner
      let g := if allowOutside then g.materializeSideboard libOwner else g
      let distinctNames := spec.groupConstraint? == some .distinctNames
      let shareLandType := spec.groupConstraint? == some (.shareCharacteristic .landType)
      let maxTotalMv? : Option Nat :=
        match spec.groupConstraint? with
        | some (.totalManaValueAtMost capExpr) =>
          let cap := EvalExpr.evalValue g env capExpr
          some (if cap < 0 then 0 else cap.toNat)
        | _ => none
      let count :=
        match spec.count with
        | .anyNumber =>
          match g.findPlayer? libOwner with
          | none => 0
          | some pl =>
            (if includeLibrary then pl.library.size else 0) +
              (if alsoHand then pl.hand.size else 0) +
              (if alsoGraveyard then pl.graveyard.size else 0)
        | _ => (evalInterpCountRange g env spec.count).2
      let isUnrestrictedCard := spec.filter == .anyObject || spec.filter == .isKind .card
      let minReq :=
        match spec.count with
        | .anyNumber => 0
        | _ => (evalInterpCountRange g env spec.count).1
      let mustFind := !optional && !spec.exileRest && minReq > 0 && isUnrestrictedCard
      let pred (o : GameObject) : Bool :=
        EvalExpr.evalObjectPred g env (.live o) spec.filter
      let rawLabel := ToOracle.toOracle {} spec.filter
      let label :=
        if isUnrestrictedCard then "card"
        else if rawLabel.endsWith " card" || rawLabel.endsWith " cards" ||
            rawLabel.contains " card " || rawLabel.contains " cards " then rawLabel
        else s!"{rawLabel} card"
      let extraCounters : CounterBag := spec.mods.enterCounters.filterMap fun (k, ve) =>
        let n := (EvalExpr.evalValue g env ve).toNat
        if n > 0 then some (k, n) else none
      let sdest : SearchDest :=
        match spec.oppChooseToHand? with
        | some (oppExpr, toHandCount) =>
          let opp? :=
            match oppExpr with
            | .chosenBy _ _ pf => (EvalExpr.evalPlayerFilter g env pf).find? g.stillInGame
            | _ => (EvalExpr.evalPlayer g env oppExpr).find? g.stillInGame
          match opp?, spec.oppChooseDest? with
          | some opp, some (chosenDest, chosenMods) =>
            .oppChooseDest opp toHandCount chosenDest chosenMods spec.dest spec.mods
          | some opp, none => .oppChooseToHand opp toHandCount
          | none, _ => .hand
        | none =>
          let condAnyBfMods? : Option MoveMods :=
            match spec.conditionalDest? with
            | some (cond, .anyObject, .battlefield _, condMods) =>
              if EvalExpr.evalCondition g env cond then some condMods else none
            | _ => none
          let condBfSub? : Option CardSubtype :=
            match spec.conditionalDest? with
            | some (cond, pred, .battlefield _, _) =>
              if EvalExpr.evalCondition g env cond then
                match pred with
                | .hasSubtype (.literal s) => some s
                | .hasSubtype .chosenOnSource =>
                  (ctx.sourceId.bind g.findObject?).bind (·.status.chosenCreatureType)
                | _ => none
              else none
            | _ => none
          let condBfMaxMv? : Option Nat :=
            match spec.conditionalDest? with
            | some (cond, .stat .manaValue .le mvExpr false, .battlefield _, _) =>
              if EvalExpr.evalCondition g env cond then
                let mv := EvalExpr.evalValue g env mvExpr
                if mv ≥ 0 then some mv.toNat else none
              else none
            | _ => none
          let condBfType? : Option (CardType × Bool) :=
            match spec.conditionalDest? with
            | some (cond, .hasType ty, .battlefield _, condMods) =>
              if EvalExpr.evalCondition g env cond then some (ty, condMods.tapped) else none
            | _ => none
          match condAnyBfMods? with
          | some condMods =>
            .battlefield condMods.tapped extraCounters #[]
          | none =>
          match spec.dest, spec.secondDest?, spec.altDest? with
          | .battlefield _, some (.hand _, _), _ => .battlefieldTappedThenHand spec.firstDestCount
          | .battlefield _, _, _ =>
            let alsoIds : Array ObjectId :=
              match spec.alsoPutToDest? with
              | some objExpr =>
                (resolveLiveObjects g env objExpr).filterMap fun o =>
                  if !o.printed.isToken then some o.id else none
              | none => #[]
            .battlefield spec.mods.tapped extraCounters alsoIds spec.attachToMatching?
          | .hand _, _, some (.graveyard, _) => .handOrGraveyard
          | .hand _, _, some (.battlefield _, altMods) =>
            if spec.altDestIf?.all (EvalExpr.evalCondition g env) then
              .handOrBattlefield altMods.tapped
            else
              match condBfSub?, condBfMaxMv?, condBfType? with
              | some sub, _, _ => .handOrBattlefieldIfSubtype sub
              | none, some maxMv, _ => .handOrBattlefieldIfMaxMv maxMv
              | none, none, some (ty, tapped) => .handOrBattlefieldIfType ty tapped
              | none, none, none => .hand
          | .hand _, _, _ =>
            match condBfSub?, condBfMaxMv?, condBfType? with
            | some sub, _, _ => .handOrBattlefieldIfSubtype sub
            | none, some maxMv, _ => .handOrBattlefieldIfMaxMv maxMv
            | none, none, some (ty, tapped) => .handOrBattlefieldIfType ty tapped
            | none, none, none => .hand
          | .graveyard, _, _ => .graveyard
          | .exile, _, _ => .exileLinked (if spec.mods.linkToSource then ctx.sourceId else none)
          | .command, _, _ => .hand
          | .library _ _ _ _, _, _ => if spec.shuffle then .topAfterShuffle else .topNoShuffle
      match spec.secondFilter? with
      | some pred2 =>
        -- Dual-predicate library search (e.g. Aang's Journey kicked: basic land + Shrine):
        -- first pick up to 1 matching `spec.filter`, then pick up to 1 matching `pred2`.
        let matching1 : Array ObjectId :=
          match g.findPlayer? libOwner with
          | none => #[]
          | some pl =>
            (if includeLibrary then pl.library else #[]).filter fun id =>
              (g.findObject? id).any fun o => isDiscardableCard o && pred o
        let zonesArr : Array ZoneKind := if includeLibrary then #[.library] else #[]
        let shuf := includeLibrary && spec.shuffle
        if matching1.isEmpty then
          let pred2Fn (o : GameObject) : Bool := EvalExpr.evalObjectPred g env (.live o) pred2
          g.beginLibrarySearchObj searcher pred2Fn label sdest (count := 1)
            (alsoHand := alsoHand) (optional := optional) (alsoGraveyard := alsoGraveyard)
            (includeLibrary := includeLibrary) (distinctNames := distinctNames)
            (libraryOwner? := if libOwner == searcher then none else some libOwner)
            (shufflesLibrary? := some shuf) (exileRest := spec.exileRest) (alsoOutside := alsoOutside)
            (mandatoryLibrary := spec.mandatoryLibrary)
        else
          g.beginResolutionChoice searcher
            (.chooseObjects {
              candidates := matching1
              prompt := s!"search for up to 1 {label} (or decline)"
              policy := .range 0 1 true
              defaultPick := .first 1
              action := .finishSearchDual pred2 sdest none label shuf
                (if libOwner == searcher then none else some libOwner) spec.exileRest zonesArr none (some searcher)
              searchDisplay? := some { kind := label, zones := zonesArr, shufflesLibrary := shuf, distinctNames := false }
            })
            s!"{g.playerName searcher} searches their library"
      | none =>
        if !spec.extraFilters.isEmpty then
          let zonesArr : Array ZoneKind := if includeLibrary then #[.library] else #[]
          let shuf := includeLibrary && spec.shuffle
          let libOwnerOpt := if libOwner == searcher then none else some libOwner
          stepSearchMulti g searcher (#[spec.filter] ++ spec.extraFilters) #[] sdest none label shuf
            libOwnerOpt spec.exileRest zonesArr none
        else
          g.beginLibrarySearchObj searcher pred label sdest (count := count)
            (alsoHand := alsoHand)
            (optional := optional)
            (alsoGraveyard := alsoGraveyard)
            (includeLibrary := includeLibrary)
            (distinctNames := distinctNames)
            (libraryOwner? := if libOwner == searcher then none else some libOwner)
            (shufflesLibrary? := some (includeLibrary && spec.shuffle))
            (exileRest := spec.exileRest)
            (alsoOutside := alsoOutside)
            (shareLandType := shareLandType)
            (mustFind := mustFind)
            (maxTotalManaValue? := maxTotalMv?)
            (mandatoryLibrary := spec.mandatoryLibrary)

/-- True when `flipper` has already flipped a coin this turn (CR 705, e.g. Edgar, King of Figaro). -/
private def hasFlippedCoinThisTurn (g : Game) (flipper : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.player (.coinFlipped q _ _)) => q == flipper
    | _ => false) lo hi

/-- True when a static `firstCoinFlipsComeUpHeads` rule currently applies to `flipper`
and `flipper` has not yet flipped a coin this turn (Edgar, King of Figaro). -/
private def firstCoinFlipForcedHeads (g : Game) (flipper : PlayerId) : Bool :=
  !hasFlippedCoinThisTurn g flipper &&
    g.battlefieldAndEmblems.any fun src =>
      let ctrl := (g.controllerOf src).getD src.owner
      let env : EvalEnv := { controller := ctrl, sourceId := some src.id }
      (g.staticAbilities src).any fun
        | .ruleModifying cond? (.game (.firstCoinFlipsComeUpHeads who)) =>
          cond?.all (EvalExpr.evalCondition g env) &&
            (EvalExpr.evalPlayerFilter g env who).contains flipper
        | _ => false

/-- Pause-safe multi-player APNAP `.flipCoin` loop (CR 101.4 / 705 / 805.6–7). -/
def execFlipCoinLoopStep (g : Game) (remainingPids : Array PlayerId)
    (onWin onLose : Instruction) (cause : EventCause) (count : Nat := 1)
    (uncalled : Bool := false) : Game × Array InterpCont :=
  let living := remainingPids.filter g.stillInGame
  match living[0]? with
  | none => (g, #[])
  | some flipper =>
    let rem := living.extract 1 living.size
    let effCount := max 1 count
    if firstCoinFlipForcedHeads g flipper then
      let g := (List.range (effCount - 1)).foldl (fun g _ =>
        let g := g.record (GameEvent.coinFlipped g.turnNumber flipper true cause
          (won? := some true))
        g.logMsg s!"{g.playerName flipper} flips a coin: heads") g
      let conts : Array InterpCont :=
        (if rem.isEmpty then #[] else #[.afterFlipCoinLoop rem onWin onLose cause effCount uncalled]) ++
        #[.afterRandomIndex (.flipCoin flipper onWin onLose cause 0 (effCount - 1) false) (some 0)]
      (g, conts)
    else
      let g1 := g.changes #[
        .pending (.resolveRandom (.chooseIndex 2)),
        .afterRandom (.continueInterpreter flipper)]
      let conts : Array InterpCont :=
        (if rem.isEmpty then #[] else #[.afterFlipCoinLoop rem onWin onLose cause effCount uncalled]) ++
        #[.afterRandomIndex (.flipCoin flipper onWin onLose cause (effCount - 1) 0 uncalled)]
      (g1, conts)

/-- Pause-safe multi-player APNAP `.rollDie` loop (CR 101.4 / 706 / 805.6–7). -/
def execRollDieLoopStep (g : Game) (remainingPids : Array PlayerId)
    (sides : Nat) (cause : EventCause) (count : Nat := 1) : Game × Array InterpCont :=
  let living := remainingPids.filter g.stillInGame
  match living[0]? with
  | none => (g, #[])
  | some roller =>
    let rem := living.extract 1 living.size
    let effSides := max 1 sides
    let g1 := g.changes #[
      .pending (.resolveRandom (.chooseIndex effSides)),
      .afterRandom (.continueInterpreter roller)]
    let conts : Array InterpCont :=
      (if rem.isEmpty then #[] else #[.afterRollDieLoop rem effSides cause count]) ++
      #[.afterRandomIndex (.rollDie roller effSides cause (count - 1) 0 0 0)]
    (g1, conts)

/-- True when `c` was produced by applying at least one replacement effect on top of `base`
(CR 121.6c, Jace, Mirror Mage ruling 14051). -/
private def causeWasReplacedFrom (base : EventCause) : EventCause → Bool
  | .replaced _ inner => inner == base || causeWasReplacedFrom base inner
  | _ => false

/-- CR 121.6c (*Jace, Mirror Mage* ruling 14051): finalize `"draw a card and reveal it"`.
If any replacement effect modified the draw (even if replaced by one or more card draws),
no card is revealed and an empty `StepOutcome` (`{}`) is returned so downstream references
to the drawn card do nothing. Otherwise, reveal each unmodified drawn card and bind them
in `StepOutcome.objects`. -/
def finishDrawReveal (g : Game) (pids : Array PlayerId) (startIdx : Nat)
    (effCause : EventCause) : Game × StepOutcome := Id.run do
  let slice := g.events.extract (min startIdx g.events.size) g.events.size
  let wasReplaced := slice.any fun e =>
    match e.change with
    | .rules _ => e.cause?.any (causeWasReplacedFrom effCause)
    | .engine _ => false
  if wasReplaced then
    return (g, {})
  let mut g := g
  let mut allIds : Array ObjectId := #[]
  let mut drewPlayers : Array PlayerId := #[]
  for p in pids do
    let pIds : Array ObjectId := slice.filterMap fun e =>
      if e.cause? == some effCause then
        match e.change with
        | .rules (.zone (.moved _ after (.library _) (.hand q) (.draw _ _) _ _ _)) =>
          if q == p then after.id else none
        | _ => none
      else none
    if !pIds.isEmpty then
      g := g.record (GameEvent.revealed g.turnNumber p pIds (cause := some effCause))
      g := pIds.foldl (fun g id =>
        match g.findObject? id with
        | some c => g.logMsg s!"{g.playerName p} reveals {g.name c}"
        | none => g) g
      allIds := allIds ++ pIds
      if !drewPlayers.contains p then
        drewPlayers := drewPlayers.push p
  if allIds.isEmpty then
    return (g, {})
  return (g, { objects := allIds, players := drewPlayers, movedCount := allIds.size, succeeded := true })

@[noinline] private def execPlayerDrawCardsFor (g : Game) (ctx : InterpCtx) (env : EvalEnv)
    (whoExpr : PlayerExpr) (rawPids : Array PlayerId) (amtExpr : ValueExpr) (upTo : Bool)
    (revealDrawn : Bool) (cause : EventCause) :
    Game × Option StepOutcome × Array InterpCont :=
  let pids :=
    if rawPids.size > 1 then g.apnapOrder.filter rawPids.contains
    else rawPids
  if pids.isEmpty && whoExpr == .controllerOf .attachedHost then
    (g.logMsg "The enchanted creature has left. No card is drawn.", none, #[])
  else
    let n :=
      match amtExpr with
      | .aggregate .sum (.stat .power) .costPaidObjects
      | .objectStat .power .costPaidObjects =>
        if env.costPaidObjects.isEmpty then env.eventAmount.toNat
        else (EvalExpr.evalValue g env amtExpr).toNat
      | _ => (EvalExpr.evalValue g env amtExpr).toNat
    if n == 0 then
      let g :=
        match amtExpr with
        | .binary .max (.const 0) (.binary .sub (.const k) (.playerMetric .handSize .you)) =>
          if k == 10 then g.logMsg "You already have ten or more cards in hand"
          else g.logMsg s!"You already have {k} or more cards in hand"
        | .playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const 7))) =>
          pids.foldl (fun g p => g.logMsg s!"{g.playerName p} draws no cards") g
        | _ => g
      (g, some { players := #[], succeeded := false }, #[])
    else if upTo then
      let living := pids.filter g.stillInGame
      match living[0]? with
      | none => (g, some { players := #[], succeeded := false }, #[])
      | some first =>
        let rest := living.extract 1 living.size
        let prompt := s!"choose how many cards to draw (0 to {n}), or decline"
        (g.beginResolutionChoice first
          (.chooseOption (.drawUpTo n rest cause prompt))
          s!"{g.playerName first} may draw up to {n} card(s)", none, #[])
    else
      let startIdx := g.events.size
      let effCause := if ctx.drawReplApplied.isEmpty then cause else ctx.drawReplCause?.getD cause
      let g1 := pids.foldl (fun g p => g.draw p n (cause := some effCause) (applied := ctx.drawReplApplied)) g
      if revealDrawn then
        if g1.drawPaused then
          (g1, none, #[.ext (.afterDrawReveal pids startIdx effCause)])
        else
          let (g2, ov) := finishDrawReveal g1 pids startIdx effCause
          (g2, some ov, #[])
      else
        let drewPlayers := pids.filter fun p =>
          (g1.events.extract startIdx g1.events.size).any fun e =>
            match e.change with
            | .rules (.zone (.moved _ _ (.library _) (.hand q) (.draw _ _) _ _ _)) => q == p
            | _ => false
        (g1, some { players := drewPlayers, succeeded := !drewPlayers.isEmpty }, #[])

@[noinline] private def execPlayerDrawCards (g : Game) (ctx : InterpCtx) (env : EvalEnv)
    (whoExpr : PlayerExpr) (amtExpr : ValueExpr) (upTo : Bool) (revealDrawn : Bool) (cause : EventCause) :
    Game × Option StepOutcome × Array InterpCont :=
  match whoExpr with
  | .chosenBy whoSel _ pf =>
    -- OTC ruling 10984 (Baleful Mastery): choose which opponent draws on resolution
    -- (auto-resolving when only one legal opponent remains in the game).
    let legal := (EvalExpr.evalPlayerFilter g env pf).filter g.stillInGame
    if legal.isEmpty then
      (g, some { players := #[], succeeded := false }, #[])
    else if h1 : legal.size = 1 then
      execPlayerDrawCardsFor g ctx env whoExpr #[legal[0]'(by omega)] amtExpr upTo revealDrawn cause
    else
      let selector := ((EvalExpr.evalPlayer g env whoSel).find? g.stillInGame).getD ctx.controller
      let freshVar : VarId := ⟨9000 + env.stepEnv.size⟩
      let g1 := g.beginResolutionChoice selector
        (.chooseOption (.player legal none "choose a player"))
        s!"{g.playerName selector} chooses a player"
      (g1, none, #[.bindClose freshVar g.events.size ctx.oneShotEffectId
        (.player (.drawCards (.stepPlayers freshVar) amtExpr upTo revealDrawn))])
  | _ =>
    execPlayerDrawCardsFor g ctx env whoExpr (EvalExpr.evalPlayer g env whoExpr) amtExpr upTo revealDrawn cause

@[noinline] private def execPlayerExplore (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (objsExpr : ObjectExpr) (timesExpr : ValueExpr) (cause : EventCause) :
    Game × Option StepOutcome × Array InterpCont :=
  let baseTimes := (EvalExpr.evalValue g env timesExpr).toNat
  if baseTimes == 0 then (g, none, #[])
  else
  let live := resolveLiveObjects g env objsExpr
  if live.isEmpty then
    -- CR 701.44c: if the exploring permanent left the battlefield, still explore using LKI
    -- (`.this` uses source LKI, `.triggerSubject` uses trigger-subject LKI; empty non-self targets do nothing).
    if objsExpr == .this && (ctx.sourceId.isSome || ctx.sourceSnapshot.isSome) then
      let lki? := (ctx.sourceId.bind g.lastKnownBefore?).orElse (fun _ => ctx.sourceSnapshot)
      let times := baseTimes * (match lki? with
        | some eo => g.exploreDoubleCount (lkiEventObjectAsGameObject eo)
        | none => 1)
      if times > 1 then
        match ctx.sourceId <|> lki?.bind (·.id) with
        | some oid =>
          let (g', cs) := execExploreLoopStep g ctx (some (oid, times)) #[] cause baseTimes
          (g', none, cs)
        | none =>
          let (g', cont?) := execExploreOne g ctx none lki? cause
          (g', none, match cont? with | some c => #[c] | none => #[])
      else
        let (g', cont?) := execExploreOne g ctx none lki? cause
        (g', none, match cont? with | some c => #[c] | none => #[])
    else if objsExpr == .triggerSubject && (ctx.triggerSubjectSnapshot.isSome || ctx.triggerSubjectId.isSome) then
      let lki? := ctx.triggerSubjectSnapshot.orElse (fun _ => ctx.triggerSubjectId.bind g.lastKnownBefore?)
      let times := baseTimes * (match lki? with
        | some eo => g.exploreDoubleCount (lkiEventObjectAsGameObject eo)
        | none => 1)
      if times > 1 then
        match ctx.triggerSubjectId <|> lki?.bind (·.id) with
        | some oid =>
          let (g', cs) := execExploreLoopStep g ctx (some (oid, times)) #[] cause baseTimes
          (g', none, cs)
        | none =>
          let (g', cont?) := execExploreOne g ctx none lki? cause
          (g', none, match cont? with | some c => #[c] | none => #[])
      else
        let (g', cont?) := execExploreOne g ctx none lki? cause
        (g', none, match cont? with | some c => #[c] | none => #[])
    else
      (g, none, #[])
  else if h1 : live.size = 1 then
    let o := live[0]'(by omega)
    let (g', cs) := execExploreLoopStep g ctx (some (o.id, baseTimes * g.exploreDoubleCount o)) #[] cause baseTimes
    (g', none, cs)
  else
    let (g', cs) := execExploreLoopStep g ctx none (live.map (·.id)) cause baseTimes
    (g', none, cs)

@[noinline] private def execPlayerConnive (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (objsExpr : ObjectExpr) (amtExpr : ValueExpr) :
    Game × Option StepOutcome × Array InterpCont :=
  let n := (EvalExpr.evalValue g env amtExpr).toNat
  if n == 0 then (g, none, #[])
  else
    let live := (resolveLiveObjects g env objsExpr).filter (·.isOnBattlefield)
    if live.isEmpty then
      -- CR 701.50a / MSH Ruling 370 / SLZ Ruling 2474: if the conniving creature left
      -- the battlefield, its last-known controller still draws and discards.
      if objsExpr == .this && (ctx.sourceId.isSome || ctx.sourceSnapshot.isSome) then
        let lki? := (ctx.sourceId.bind g.lastKnownBefore?).orElse (fun _ => ctx.sourceSnapshot)
        let ctrl := (lki?.bind (·.controller)).orElse (fun _ => lki?.map (·.owner)) |>.getD ctx.controller
        (g.applyConnive ctrl (ctx.sourceId.orElse (fun _ => lki?.bind (·.id))) n, none, #[])
      else if objsExpr == .triggerSubject && (ctx.triggerSubjectSnapshot.isSome || ctx.triggerSubjectId.isSome) then
        let lki? := ctx.triggerSubjectSnapshot.orElse (fun _ => ctx.triggerSubjectId.bind g.lastKnownBefore?)
        let ctrl := (lki?.bind (·.controller)).orElse (fun _ => lki?.map (·.owner)) |>.getD ctx.controller
        (g.applyConnive ctrl (ctx.triggerSubjectId.orElse (fun _ => lki?.bind (·.id))) n, none, #[])
      else
        (g, none, #[])
    else
      let rawEntries := live.map fun o => ((g.controllerOf o).getD ctx.controller, o.id)
      let entries :=
        if rawEntries.size > 1 then
          let order := g.apnapOrder
          order.foldl (fun acc pid =>
            rawEntries.foldl (fun a pair => if pair.1 == pid then a.push pair else a) acc) #[]
            ++ rawEntries.filter (fun pair => !order.contains pair.1)
        else rawEntries
      let (g', cs) := execConniveLoopStep g entries n
      (g', none, cs)

@[noinline] private def execPlayerSetStatus (g : Game) (env : EvalEnv)
    (whoExpr : PlayerExpr) (kind : PlayerStatusKind) (cond? : Option Condition)
    (cause : EventCause) : Game × Option StepOutcome × Array InterpCont :=
  let ok := cond?.all (EvalExpr.evalCondition g env)
  if !ok then (g, none, #[])
  else
    let pids := EvalExpr.evalPlayer g env whoExpr
    let g := pids.foldl (fun g p =>
      if !g.stillInGame p then g
      else
        match kind with
        | .monarch =>
          if (g.findPlayer? p).any (·.isMonarch) then g
          else
            let prev := g.players.find? (·.isMonarch) |>.map (·.id)
            let g := (g.record (GameEvent.becameMonarch g.turnNumber p prev (cause := some cause))).logMsg
              s!"{g.playerName p} becomes the monarch"
            g.returnExiledOnOpponentMonarch p (cause := some cause)
        | .designation .citysBlessing =>
          g.grantDesignationIfNeeded p (·.citysBlessing) (fun _ _ => true) .citysBlessing "gets the city's blessing"
        | .designation .enduringStory =>
          g.grantDesignationIfNeeded p (·.enduringStory) (fun _ _ => true) .enduringStory "has an enduring story"
        | .designation .initiative =>
          g.grantDesignationIfNeeded p (·.hasInitiative) (fun _ _ => true) .initiative "takes the initiative"
        | .winGame =>
          -- CR 104.2b / 810.8b: a player or Two-Headed Giant team can't win while
          -- an opponent controls an `opponentsCantWin` effect on `.battlefield` or `.command`.
          let teamCantWin :=
            g.playerCantWin p ||
              g.livingPlayers.any (fun pl => g.areTeammates p pl.id && g.playerCantWin pl.id)
          if g.over || !g.stillInGame p || teamCantWin then g
          else
            let mates := g.livingPlayers.filter (fun pl => pl.id != p && g.areTeammates p pl.id)
            let winners := (#[p] ++ mates.map (·.id)).filter (fun q => decide (q.idx < g.players.size))
            let msg := g.formatWinMessage winners (fun q hq => by
              simp only [winners, Array.mem_filter, decide_eq_true_eq] at hq
              exact hq.2)
            let g := g.revealFaceDownAtGameEnd
            (g.record (GameEvent.gameEnded g.turnNumber (.won p) (cause := some cause))).logMsg msg
        | .loseGame =>
          -- CR 104.3a: a player instructed to lose the game loses unless shielded by cantLoseGame.
          let hasCantLose (g : Game) (pid : PlayerId) : Bool :=
            g.playerCantLoseByRule pid ||
            g.objects.any fun o =>
              (o.isOnBattlefield || o.zone == .command) &&
                let srcCtrl := (g.controllerOf o).getD o.owner
                g.stillInGame srcCtrl &&
                  let env' : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
                  (g.staticAbilities o).any fun ab =>
                    ab.anyRule fun cond? r =>
                      match r with
                      | .player (.cantLoseGame who) =>
                        cond?.all (EvalExpr.evalCondition g env') &&
                          EvalExpr.matchesPlayerFilter g env' who pid
                      | _ => false
          let shielded :=
            hasCantLose g p ||
              g.livingPlayers.any (fun mate => g.areTeammates p mate.id && hasCantLose g mate.id)
          if g.over || !g.stillInGame p || shielded then g
          else
            let g :=
              (g.record (GameEvent.playerLost g.turnNumber p .effect (cause := some cause))).logMsg
                s!"{g.playerName p} loses the game"
            g.players.foldl (fun g mate =>
              if mate.id != p && g.stillInGame mate.id && g.areTeammates p mate.id then
                let g := g.record (GameEvent.playerLost g.turnNumber mate.id .effect (cause := some cause))
                g.logMsg s!"{mate.name} loses the game (teammate lost; CR 810.8a)"
              else g) g) g
    -- CR 104.2a / 104.3a: if all remaining opponents lost during this effect (e.g. Triskaidekaphobia
    -- Ruling 7016), the last surviving player/team wins immediately before any later instruction runs.
    let g :=
      match kind with
      | .loseGame => (g.decideGameIfFinished).getD g
      | _ => g
    (g, none, #[])

@[noinline] def execPlayerChoose (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (whoExpr : PlayerExpr) (kind : ResolutionChoiceKind) :
    Game × Option StepOutcome × Array InterpCont :=
  match (EvalExpr.evalPlayer g env whoExpr).find? g.stillInGame with
  | none => (g, none, #[])
  | some chooser =>
    match kind with
    | .creatureType excluded =>
      let allTypes := ((g.zoneObjects .graveyard).foldl (fun acc o =>
        if g.isCreature o then
          (g.subtypes o).foldl (fun acc st =>
            if st.isCreatureType && !acc.contains st then acc.push st else acc) acc
        else acc) g.battlefieldCreatureTypes).filter (!excluded.contains ·)
      if allTypes.isEmpty then
        (g.logMsg s!"{g.playerName chooser} has no creature type to choose", none, #[])
      else
        let pref := g.chooseCreatureTypeFor chooser
        let types := if allTypes.contains pref then #[pref] ++ allTypes.filter (· != pref) else allTypes
        (g.beginResolutionChoice chooser (.chooseOption (.subtype types true "choose a creature type"))
          s!"{g.playerName chooser} chooses a creature type", none, #[])
    | .colorOrColorless =>
      (g.beginResolutionChoice chooser
        (.chooseOption (.color 0 none "choose a color (0-4) or decline for colorless" { allowColorless := true }))
        s!"{g.playerName chooser} chooses a color or colorless", none, #[])
    | .oddOrEven =>
      (g.beginResolutionChoice chooser (.chooseOption (.parity "choose even (0) or odd (1)"))
        s!"{g.playerName chooser} chooses odd or even", none, #[])
    | .keyword options recipient? atRandom =>
      let targetObj? : Option GameObject :=
        match recipient? with
        | some oe => (resolveLiveObjects g env oe)[0]?
        | none => ctx.sourceId.bind g.findObject?
      match targetObj? with
      | some o =>
        if o.isOnBattlefield && !options.isEmpty then
          if atRandom then
            if h1 : options.size == 1 then
              let kw := options[0]'(by have h := beq_iff_eq.mp h1; omega)
              let g1 := g.logMsg s!"{g.playerName chooser} chooses {ToOracle.toOracle {} kw} at random"
              (g1.grantKeywordsUntilEot o #[kw], some { chosenKeywords := #[kw], succeeded := true }, #[])
            else
              let g1 := g.changes #[
                .pending (.resolveRandom (.chooseIndex options.size)),
                .afterRandom (.continueInterpreter ctx.controller)]
              (g1, none, #[.afterRandomIndex (.chooseRandomKeyword chooser o.id options)])
          else
            (g.beginChooseKeyword chooser o.id options, none, #[])
        else (g, none, #[])
      | none => (g, none, #[])
    | .playerWithMostLife =>
      let tied := g.playersWithMostLife
      match tied.toList with
      | [] => (g, none, #[])
      | [pid] => (g, some { players := #[pid], succeeded := true }, #[])
      | _ =>
        let reqObj? := (resolveLiveObjects g env (.target 0))[0]?.map (·.id)
        (g.beginResolutionChoice chooser
          (.chooseOption (.player tied reqObj? "choose a player with the most life"))
          s!"{g.playerName chooser} chooses a player with the most life", none, #[])
    | .color =>
      (g.beginResolutionChoice chooser
        (.chooseOption (.color 0 none "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green"))
        s!"{g.playerName chooser} chooses a color", none, #[])
    | .cardName =>
      let nameTarget :=
        match ctx.sourceId with
        | some sid => if (g.findObject? sid).isSome then some sid else g.resolvingAbility.orElse (fun _ => g.resolvingSpell)
        | none => g.resolvingAbility.orElse (fun _ => g.resolvingSpell)
      (g.beginResolutionChoice chooser
        (.chooseOption (.cardName nameTarget "choose a card name"))
        s!"{g.playerName chooser} chooses a card name", none, #[])
    | .landCardName =>
      (g.beginResolutionChoice chooser
        (.chooseOption (.cardName ctx.sourceId "choose a land card name" (landsOnly := true)))
        s!"{g.playerName chooser} chooses a land card name", none, #[])
    | .opponent =>
      let opps := g.livingOpponents chooser
      match opps.toList with
      | [] => (g, some { players := #[], succeeded := false }, #[])
      | [opp] =>
        let g := g.logMsg s!"{g.playerName chooser} chooses {g.playerName opp.id}"
        (g, some { players := #[opp.id], succeeded := true }, #[])
      | _ =>
        let oppIds := opps.map (·.id)
        (g.beginResolutionChoice chooser
          (.chooseOption (.player oppIds none "choose an opponent"))
          s!"{g.playerName chooser} chooses an opponent", none, #[])
    | .player =>
      let allP := g.players.filter (fun pl => g.stillInGame pl.id)
      match allP.toList with
      | [] => (g, some { players := #[], succeeded := false }, #[])
      | [pl] =>
        let g := g.logMsg s!"{g.playerName chooser} chooses {g.playerName pl.id}"
        (g, some { players := #[pl.id], succeeded := true }, #[])
      | _ =>
        let pIds := allP.map (·.id)
        (g.beginResolutionChoice chooser
          (.chooseOption (.player pIds none "choose a player"))
          s!"{g.playerName chooser} chooses a player", none, #[])
    | .opponentAtRandom pred =>
      let opps := (g.livingOpponents chooser).filter fun opp =>
        pred == .any || EvalExpr.evalPlayerPred g env opp.id pred
      match opps.toList with
      | [] => (g, some { players := #[], succeeded := false }, #[])
      | [opp] =>
        let g := g.logMsg s!"{g.playerName chooser} chooses {g.playerName opp.id} at random"
        (g, some { players := #[opp.id], succeeded := true }, #[])
      | _ =>
        let oppIds := opps.map (·.id)
        let g1 := g.changes #[
          .pending (.resolveRandom (.chooseIndex oppIds.size)),
          .afterRandom (.continueInterpreter ctx.controller)]
        (g1, none, #[.afterRandomIndex (.chooseRandomPlayer chooser oppIds)])
    | .playerAtRandom pred =>
      let cands := g.livingPlayers.filter fun pl =>
        pred == .any || EvalExpr.evalPlayerPred g env pl.id pred
      match cands.toList with
      | [] => (g, some { players := #[], succeeded := false }, #[])
      | [pl] =>
        let g := g.logMsg s!"{g.playerName chooser} chooses {g.playerName pl.id} at random"
        (g, some { players := #[pl.id], succeeded := true }, #[])
      | _ =>
        let pIds := cands.map (·.id)
        let g1 := g.changes #[
          .pending (.resolveRandom (.chooseIndex pIds.size)),
          .afterRandom (.continueInterpreter ctx.controller)]
        (g1, none, #[.afterRandomIndex (.chooseRandomPlayer chooser pIds)])
    | .creatureCardName recordOnSource =>
      (g.beginResolutionChoice chooser
        (.chooseOption (.cardName (if recordOnSource then ctx.sourceId else none)
          "choose a creature card name" (creaturesOnly := true) (appendChosenName := recordOnSource)))
        s!"{g.playerName chooser} chooses a creature card name", none, #[])
    | .numberRange lo hi =>
      if hi < lo then
        (g, some { chosenNumber := Int.ofNat lo, succeeded := true }, #[])
      else if lo == hi then
        let g := g.logMsg s!"{g.playerName chooser} chooses {lo}"
        (g, some { chosenNumber := Int.ofNat lo, succeeded := true }, #[])
      else
        (g.beginResolutionChoice chooser
          (.chooseOption (.numberRange lo hi s!"choose a number between {lo} and {hi}"))
          s!"{g.playerName chooser} chooses a number between {lo} and {hi}", none, #[])
    | .nonbasicLandType =>
      (g.beginResolutionChoice chooser
        (.chooseOption (.subtype CardSubtype.allNonbasicLandSubtypes true "choose a nonbasic land type"))
        s!"{g.playerName chooser} chooses a nonbasic land type", none, #[])
    | .basicLandType =>
      (g.beginResolutionChoice chooser
        (.chooseOption (.subtype CardSubtype.basicLandSubtypes true "choose a basic land type"))
        s!"{g.playerName chooser} chooses a basic land type", none, #[])
    | .cardType opts =>
      let optList :=
        if opts.isEmpty then #[.artifact, .creature, .enchantment, .instant, .land, .planeswalker, .sorcery]
        else opts
      let desc := String.intercalate " or " (optList.toList.map CardType.oracleWord)
      (g.beginResolutionChoice chooser
        (.chooseOption (.cardType optList s!"choose {desc}"))
        s!"{g.playerName chooser} chooses {desc}", none, #[])
    | .twoPlayers =>
      let living := g.livingPlayers.map (·.id)
      if hlt : living.size < 2 then
        (g, some { players := #[], succeeded := false }, #[])
      else if h2 : living.size = 2 then
        let p0 := living[0]'(by omega)
        let p1 := living[1]'(by omega)
        let g := g.logMsg s!"{g.playerName chooser} chooses {g.playerName p0} and {g.playerName p1}"
        (g, some { players := #[p0, p1], succeeded := true }, #[])
      else
        let p0 := living[0]'(by omega)
        let rest := living.filter (· != p0)
        (g.beginResolutionChoice chooser
          (.chooseOption (.player living none "choose the first of two players"))
          s!"{g.playerName chooser} chooses two players",
         none, #[.ext (.chooseSecondPlayerStep p0 rest (interpCause g ctx) none)])
    | .landOrNonland =>
      (g.beginResolutionChoice chooser
        (.chooseOption (.landOrNonland "choose land (0) or nonland (1)"))
        s!"{g.playerName chooser} chooses land or nonland", none, #[])
    | .planeswalkerType =>
      let pwTypes : Array CardSubtype :=
        (subtypeEntries.filter (·.kind == .planeswalker)).map (·.subtype)
      (g.beginResolutionChoice chooser
        (.chooseOption (.subtype pwTypes true "choose a planeswalker type"))
        s!"{g.playerName chooser} chooses a planeswalker type", none, #[])
    | .leftOrRight =>
      (g.beginResolutionChoice chooser
        (.chooseOption (.leftOrRight "choose left (0) or right (1)"))
        s!"{g.playerName chooser} chooses left or right", none, #[])

@[noinline] private def execPlayerCountersAndMisc (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (op : PlayerOp) (cause : EventCause) :
    Game × Option StepOutcome × Array InterpCont :=
  match op with
  | .giveCounters whoExpr kind amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    if n == 0 then (g, none, #[])
    else
      let ps := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
      let suppress := g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
      let (needChoice?, _, resolved) :=
        ps.foldl (fun (acc : Option (PlayerId × Array ReplacementId) × Array ReplacementId ×
            Array (PlayerId × Nat × Array ReplacementId × Bool)) p =>
          let (ch?, remOrder, out) := acc
          if ch?.isSome then acc
          else
            let (effN, applied, c?, capApplied) :=
              g.resolvePlayerCounterReplacements p kind n (some ctx.controller) cause (order := remOrder)
            match c? with
            | some ch =>
              if !suppress then (some ch, remOrder, out)
              else
                let (sEffN, sApplied, sCapApplied) :=
                  g.resolvePlayerCounterReplacementsSuppressed p kind n (some ctx.controller) cause (order := remOrder)
                (none, filterConsumedReplacementOrder remOrder sApplied,
                  out.push (p, sEffN, sApplied, sCapApplied))
            | none =>
              (none, filterConsumedReplacementOrder remOrder applied,
                out.push (p, effN, applied, capApplied)))
          (none, g.replacementOrder, #[])
      match needChoice? with
      | some (chooser, choices) =>
        let g1 := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
        let g1 := g1.change (.pending (.chooseReplacement chooser choices))
        (g1, none, #[.seqRest #[.player (.giveCounters whoExpr kind (.const (Int.ofNat n)))]])
      | none =>
        let (g, totalPut) := resolved.foldl (fun (acc : Game × Nat) (p, effN, applied, capApplied) =>
          let (g, tot) := acc
          let g := g.consumeReplacementOrder applied
          let g := if capApplied then g.applyPlayerCounterCapEffect p kind cause else g
          if effN == 0 then (g, tot)
          else
            let g' := (g.record (GameEvent.playerCounters g.turnNumber p kind (.put effN)
              (byPlayer := some ctx.controller) (cause := cause)))
              |>.logMsg s!"{g.playerName p} gets {kind.countersPhrase effN}"
            (g', tot + effN)) (g, 0)
        (g, some { players := ps, countersChanged := Int.ofNat totalPut, succeeded := totalPut > 0 }, #[])
  | .removeCounters whoExpr kind? =>
    let ps := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
    let (g1, totalRemoved) := ps.foldl (fun (acc : Game × Nat) p =>
      let (g, tot) := acc
      let matching :=
        match g.findPlayer? p with
        | some pl => pl.counters.filter fun (k, cnt) => cnt > 0 && kind?.all (· == k)
        | none => #[]
      matching.foldl (fun (acc2 : Game × Nat) (k, cnt) =>
        let (g, tot) := acc2
        let g := (g.record (GameEvent.playerCounters g.turnNumber p k (.removed cnt)
          (byPlayer := some ctx.controller) (cause := cause)))
          |>.logMsg s!"{g.playerName p} loses {k.countersPhrase cnt}"
        (g, tot + cnt)) (g, tot)) (g, 0)
    (g1, some { players := ps, countersChanged := Int.ofNat totalRemoved, succeeded := totalRemoved > 0 }, #[])
  | .doubleCounters whoExpr kind? =>
    let ps := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
    let suppress := g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
    let (needChoice?, _, resolved) :=
      ps.foldl (fun (acc : Option (PlayerId × Array ReplacementId) × Array ReplacementId ×
          Array (PlayerId × CounterKind × Nat × Array ReplacementId × Bool)) p =>
        if acc.1.isSome then acc
        else
          let matching :=
            match g.findPlayer? p with
            | some pl => pl.counters.filter fun (k, cnt) => cnt > 0 && kind?.all (· == k)
            | none => #[]
          matching.foldl (fun acc2 (k, cnt) =>
            let (ch?, remOrder, out) := acc2
            if ch?.isSome then acc2
            else
              let (effCnt, applied, c?, capApplied) :=
                g.resolvePlayerCounterReplacements p k cnt (some ctx.controller) cause (order := remOrder)
              match c? with
              | some ch =>
                if !suppress then (some ch, remOrder, out)
                else
                  let (sEffCnt, sApplied, sCapApplied) :=
                    g.resolvePlayerCounterReplacementsSuppressed p k cnt (some ctx.controller) cause (order := remOrder)
                  (none, filterConsumedReplacementOrder remOrder sApplied,
                    out.push (p, k, sEffCnt, sApplied, sCapApplied))
              | none =>
                (none, filterConsumedReplacementOrder remOrder applied,
                  out.push (p, k, effCnt, applied, capApplied))) acc)
        (none, g.replacementOrder, #[])
    match needChoice? with
    | some (chooser, choices) =>
      let g1 := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
      let g1 := g1.change (.pending (.chooseReplacement chooser choices))
      (g1, none, #[.seqRest #[.player (.doubleCounters whoExpr kind?)]])
    | none =>
      let (g1, totalAdded) := resolved.foldl (fun (acc : Game × Nat) (p, k, effCnt, applied, capApplied) =>
        let (g, tot) := acc
        let g := g.consumeReplacementOrder applied
        let g := if capApplied then g.applyPlayerCounterCapEffect p k cause else g
        if effCnt == 0 then (g, tot)
        else
          let g := (g.record (GameEvent.playerCounters g.turnNumber p k (.put effCnt)
            (byPlayer := some ctx.controller) (cause := cause)))
            |>.logMsg s!"{g.playerName p} gets {k.countersPhrase effCnt}"
          (g, tot + effCnt)) (g, 0)
      (g1, some { players := ps, countersChanged := Int.ofNat totalAdded, succeeded := totalAdded > 0 }, #[])
  | .secretNumberBid biddersExpr trackAllExtremes =>
    let ordered := g.apnapOrder.filter fun q =>
      g.stillInGame q && EvalExpr.matchesPlayerFilter g env biddersExpr q
    match ordered[0]? with
    | none =>
      (g, some { succeeded := false }, #[])
    | some first =>
      let rest := ordered.extract 1 ordered.size
      (g.beginResolutionChoice first
        (.chooseOption (.secretBid rest #[] ctx.controller trackAllExtremes))
        s!"{g.playerName first} secretly chooses a number", none, #[])
  | .flipCoin whoExpr countExpr uncalled =>
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    if pids.isEmpty then (g, some { succeeded := false }, #[])
    else
      let n := (EvalExpr.evalValue g env countExpr).toNat
      if n == 0 then
        (g, some { players := pids, headsCount := 0, succeeded := false }, #[])
      else
        let (g1, cs) := execFlipCoinLoopStep g pids .noop .noop cause n uncalled
        (g1, none, cs)
  | .flipCoinForEach objsExpr keepHeads =>
    let live := (resolveLiveObjects g env objsExpr).filter (·.isOnBattlefield)
    let ids := live.map (·.id)
    match ids[0]? with
    | none =>
      (g, some { objects := #[], succeeded := false }, #[])
    | some firstId =>
      let rest := ids.extract 1 ids.size
      if firstCoinFlipForcedHeads g ctx.controller then
        -- Edgar, King of Figaro (ruling 5547 / 5647): "The first time you flip one or more
        -- coins each turn, those coins come up heads and you win those flips."
        let g1 := ids.foldl (fun g oid =>
          let objName := (g.findObject? oid).map g.name |>.getD "a creature"
          let g := g.record (GameEvent.coinFlipped g.turnNumber ctx.controller true cause (won? := some true))
          g.logMsg s!"{g.playerName ctx.controller} flips a coin for {objName}: heads") g
        let matched := if keepHeads then ids else #[]
        (g1, some { objects := matched, players := #[ctx.controller], succeeded := !matched.isEmpty }, #[])
      else
        let g1 := g.changes #[
          .pending (.resolveRandom (.chooseIndex 2)),
          .afterRandom (.continueInterpreter ctx.controller)]
        let conts : Array InterpCont :=
          #[.afterRandomIndex (.flipCoinForEach ctx.controller keepHeads firstId rest #[] cause)]
        (g1, none, conts)
  | .rollDie whoExpr sides countExpr =>
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    if pids.isEmpty then (g, some { succeeded := false }, #[])
    else
      let n := (EvalExpr.evalValue g env countExpr).toNat
      if n == 0 then
        (g, some { players := pids, dieResult := 0, oddCount := 0, evenCount := 0, succeeded := true }, #[])
      else
        let (g1, cs) := execRollDieLoopStep g pids (max 1 sides) cause n
        (g1, none, cs)
  | .emptyManaPool whoExpr transferTo? =>
    let livingFrom := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    let toRaw :=
      match transferTo? with
      | some toExpr => EvalExpr.evalPlayer g env toExpr
      | none => #[]
    let (g1, _) := g.loseAndTransferUnspentMana livingFrom toRaw cause
    (g1, some { players := livingFrom, succeeded := !livingFrom.isEmpty }, #[])
  | .clash whoExpr withOppExpr =>
    -- CR 701.30 (`Hoarder's Greed`): clash with a chosen opponent (or specific opponent).
    match (EvalExpr.evalPlayer g env whoExpr).find? g.stillInGame with
    | none => (g, some { clashWon := false, succeeded := false }, #[])
    | some actor =>
      let opps : Array PlayerId :=
        match withOppExpr with
        | .chosenBy _ _ pf =>
          (g.apnapOrder.filter fun q =>
            g.stillInGame q && EvalExpr.matchesPlayerFilter g env pf q)
        | _ =>
          (EvalExpr.evalPlayer g env withOppExpr).filter fun q => g.stillInGame q && q != actor
      match opps.toList with
      | [] => (g, some { clashWon := false, succeeded := false }, #[])
      | [opp] =>
        let (g1, out?) := g.startClashWithOpponent actor opp cause
        (g1, out?, #[])
      | _ =>
        (g.beginResolutionChoice actor
          (.chooseOption (.clashOpponent actor opps cause))
          s!"{g.playerName actor} chooses an opponent to clash with (CR 701.30b)", none, #[])
  | _ => (g, none, #[])

/-- Execute one look-and-decide step of Lim-Dûl's Vault (Gatherer 2007-09-16 /
rulings 8547, 8551, 8574): look at the top `lookCount` cards of `p`'s library;
if `p` can pay `lifeCost` life, offer paying `lifeCost` life to put those cards
on the bottom in any order and repeat, or declining to shuffle and put them on
top in any order. If `p` cannot pay `lifeCost` life, proceed directly to the
shuffle-and-reorder step. -/
def stepLimDulsVault (g : Game) (p : PlayerId) (lookCount lifeCost : Nat)
    (cause : EventCause) : Game × Option StepOutcome × Array InterpCont :=
  match g.findPlayer? p with
  | none => (g, none, #[])
  | some pl =>
    if !g.stillInGame p then (g, none, #[])
    else if pl.library.isEmpty then
      (g.shuffleThen p .none, some { objects := #[], succeeded := true }, #[])
    else
      let n := min lookCount pl.library.size
      let topIds := pl.library.extract (pl.library.size - n) pl.library.size
      let g1 := g.logMsg s!"{g.playerName p} looks at the top {topIds.size} card(s) of their library (Lim-Dûl's Vault)"
      if g1.canPayLife p lifeCost then
        let prompt :=
          s!"pay {lifeCost} life to put the top {topIds.size} card(s) on the bottom and look at the next {lookCount}, or decline to shuffle and put them on top"
        let g2 := g1.beginResolutionChoice p
          (.chooseBool prompt (defaultAns := .decline)
            (kind := .limDulsVault p topIds lookCount lifeCost cause))
          s!"{g1.playerName p} may pay {lifeCost} life (Lim-Dûl's Vault)"
        (g2, some { objects := topIds, succeeded := true }, #[])
      else
        (g1.shuffleThen p .none, some { objects := topIds, succeeded := true },
          #[.limDulsVaultTop p topIds cause])

def execPlayer (g : Game) (ctx : InterpCtx) (op : PlayerOp) :
    Game × Option StepOutcome × Array InterpCont :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .drawCards whoExpr amtExpr upTo revealDrawn =>
    execPlayerDrawCards g ctx env whoExpr amtExpr upTo revealDrawn cause
  | .scry whoExpr amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    let (g', cs) := execScryLoopStep g pids n
    (g', none, cs)
  | .surveil whoExpr amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    let (g', cs) := execSurveilLoopStep g pids n
    (g', none, cs)
  | .fateseal whoExpr amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    let (g', cs) := execFatesealLoopStep g pids n
    (g', none, cs)
  | .inspectLibrary spec =>
    execInspectLibrary g env ctx spec cause
  | .searchLibrary spec =>
    (execSearchLibrary g env ctx spec, none, #[])
  | .reveal whoExpr objsExpr count? atRandom lookOnly =>
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    if pids.isEmpty then (g, some { objects := #[], players := #[], succeeded := false }, #[])
    else if atRandom || lookOnly then
      let cands := resolveLiveObjects g env objsExpr
      if cands.isEmpty then (g, some { objects := #[], players := pids, succeeded := false }, #[])
      else
        let picked : Array GameObject :=
          if atRandom && cands.size > 1 then
            let h0 : UInt64 := (0x9e3779b97f4a7c15 ^^^ g.events.size.toUInt64 ^^^ g.nextObjectId.toUInt64 ^^^ g.timestamp.toUInt64) * 6364136223846793005 + 1442695040888963407
            let idx := (h0 % cands.size.toUInt64).toNat
            match cands[idx]? with | some o => #[o] | none => cands.extract 0 1
          else cands.extract 0 1
        let verb := if lookOnly then "looks at" else "reveals"
        let names := String.intercalate ", " (picked.toList.map g.name)
        let whoNm := g.playerName (pids[0]?.getD ctx.controller)
        (g.logMsg s!"{whoNm} {verb} {names}", some { objects := picked.map (·.id), players := pids, succeeded := true }, #[])
    else execRevealLoopStep g env ctx pids whoExpr objsExpr count? cause
  | .limDulsVault whoExpr lookCount lifeCost =>
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    stepLimDulsVault g p lookCount lifeCost cause
  | .planeswalk =>
    let (g1, toId?) := g.planeswalk ctx.controller (cause := some cause)
    if g1.pending != .none then (g1, none, #[])
    else
      (g1, some { objects := match toId? with | some id => #[id] | none => #[], succeeded := toId?.isSome }, #[])
  | .rollPlanarDie =>
    let g1 := g.rollPlanarDieWithReplacements ctx.controller (cause := some cause)
    if g1.pending != .none then (g1, none, #[])
    else (g1, some { succeeded := true }, #[])
  | .planeswalkRevealPlanes count keepExisting chaosOnly =>
    let g1 := g.planeswalkRevealPlanes ctx.controller count keepExisting chaosOnly (cause := some cause)
    (g1, some { succeeded := true }, #[])
  | .mergeTopTwoIntoMdfcToHand whoExpr =>
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    match g.findPlayer? p with
    | none => (g, none, #[])
    | some pl =>
      if !g.stillInGame p || pl.library.size < 2 then (g, none, #[])
      else
        let sz := pl.library.size
        let id1? := pl.library[sz - 1]?
        let id2? := pl.library[sz - 2]?
        match id1?.bind g.findObject?, id2?.bind g.findObject? with
        | some o1, some o2 =>
          let mergedCard : CardDef := { o1.printed with otherFace := some o2.printed }
          let g := g.changeObject o1.id (.printed mergedCard)
          let (g, _) := g.move o2.id (.outside p) none (verb := some .put) (actor := some p) (cause := some cause)
          let (g, _) := g.move o1.id (.hand p) none (verb := some .put) (actor := some p) (cause := some cause)
          (g.logMsg s!"{g.playerName p} merges {o1.printed.name} and {o2.printed.name} into an MDFC and puts it into their hand",
           some { objects := #[o1.id], movedCount := 1, succeeded := true }, #[])
        | _, _ => (g, none, #[])
  | .chooseRandomDigits count =>
    match ctx.sourceId.bind g.findObject? with
    | none => (g, none, #[])
    | some src =>
      let digits : Array (Nat × Bool) := Id.run do
        let mut r : UInt64 := 0x9e3779b97f4a7c15 ^^^ g.events.size.toUInt64 ^^^ g.nextObjectId.toUInt64 ^^^ src.id.raw.toUInt64
        let mut acc : Array (Nat × Bool) := #[]
        for _ in [0:count] do
          r := r * 6364136223846793005 + 1442695040888963407
          acc := acc.push (((r >>> 33) % 10).toNat, false)
        return acc
      let g := g.changeObject src.id (.chosenDigits digits)
      let str := String.join (digits.toList.map fun (d, _) => toString d)
      (g.logMsg s!"{g.playerName ctx.controller} chooses random {count}-digit number {str}", none, #[])
  | .crossOutDigitAndCheckWin objExpr =>
    match ctx.sourceId.bind g.findObject? with
    | none => (g, none, #[])
    | some src =>
      let mv := (EvalExpr.evalValue g env (.objectStat .manaValue objExpr)).toNat
      let (digits', crossed) :=
        match src.status.chosenDigits.findIdx? (fun (d, c) => !c && d == mv) with
        | none => (src.status.chosenDigits, false)
        | some idx =>
          if hidx : idx < src.status.chosenDigits.size then
            let (d, _) := src.status.chosenDigits[idx]
            (src.status.chosenDigits.set idx (d, true) hidx, true)
          else (src.status.chosenDigits, false)
      let g := if crossed then g.changeObject src.id (.chosenDigits digits') else g
      let (g, _, drawConts) := execPlayerDrawCards g ctx env .you (.const 1) false false cause
      let allCrossed := !digits'.isEmpty && digits'.all Prod.snd
      if allCrossed then
        let (gWin, ov?, winConts) := execPlayerSetStatus g env .you .winGame none cause
        (gWin, ov?, drawConts ++ winConts)
      else (g, none, drawConts)
  | .passTheBall =>
    let team := g.teamMembers ctx.controller
    let g1 := team.foldl (fun g pid => g.changePlayer pid (.hasTheBall true)) g
    (g1.logMsg s!"{g1.playerName ctx.controller}'s team passes the ball", none, #[])
  | .shuffle whoExpr =>
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    (pids.foldl (fun g p => g.shuffleThen p .none) g, none, #[])
  | .addMana whoExpr mp =>
    let out := g.evalManaSpec env mp.spec
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    let (g', cs) := execAddManaLoop g ctx pids out mp cause
    (g', none, cs)
  | .proliferate whoExpr timesExpr tgtOnly? =>
    let times := (EvalExpr.evalValue g env timesExpr).toNat
    if times == 0 then (g, none, #[])
    else
      match tgtOnly? with
      | some tgtExpr =>
        let ts : Array Target := (resolveLiveObjects g env tgtExpr).map (fun o => .permanent o.id)
        if ts.isEmpty then (g, none, #[])
        else
          let effTimes := times * g.proliferateFactor ctx.controller
          let g' := (List.range effTimes).foldl (fun acc _ =>
            acc.proliferateTarget ctx.controller ts (sourceId := ctx.sourceId)) g
          (g', none, #[])
      | none =>
        let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
        let (g', cs) := execProliferateLoopStep g pids times
        (g', none, cs)
  | .timeTravel whoExpr timesExpr =>
    let times := (EvalExpr.evalValue g env timesExpr).toNat
    if times == 0 then (g, none, #[])
    else
      let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
      let (g', cs) := execTimeTravelLoopStep g pids times (some cause)
      (g', none, cs)
  | .learn whoExpr timesExpr =>
    -- CR 701.48a: Learn means "You may discard a card. If you do, draw a card. If you didn't
    -- discard a card, you may reveal a Lesson card you own from outside the game and put it
    -- into your hand."
    let times := (EvalExpr.evalValue g env timesExpr).toNat
    if times == 0 then (g, some { succeeded := false }, #[])
    else
      let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
      let learnQueue := buildLearnQueue pids times
      if learnQueue.isEmpty then (g, some { succeeded := false }, #[])
      else (g, none, #[.ext (.learnStep learnQueue 0 0 0 false cause none)])
  | .temptWithRing whoExpr =>
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    (g.stepTemptWithRingPlayers pids, none, #[])
  | .explore objsExpr timesExpr =>
    execPlayerExplore g env ctx objsExpr timesExpr cause
  | .amass whoExpr subtype amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    let (g', cs) := execAmassLoopStep g pids subtype n cause
    (g', none, cs)
  | .connive objsExpr amtExpr =>
    execPlayerConnive g env ctx objsExpr amtExpr
  | .empowerPlaneswalker _ amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    (g.empowerJace ctx.controller n (cause := some cause), none, #[])
  | .setStatus whoExpr kind cond? =>
    execPlayerSetStatus g env whoExpr kind cond? cause
  | .discover whoExpr amtExpr =>
    -- CR 701.57a: Exile cards from the top of your library until you exile a nonland card
    -- with mana value N or less. Cast it without paying its mana cost or put it into your hand.
    -- Put the rest on the bottom in a random order.
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    execDiscoverPlayersLoopStep g pids n cause
  | .choose whoExpr kind =>
    execPlayerChoose g env ctx whoExpr kind
  | .blight whoExpr amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    g.stepBlightPlayers pids n cause
  | .bolster whoExpr amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
    let (g', ov?) := g.stepBolsterChoose pids n cause
    (g', ov?, #[])
  | .chooseObjects chExpr objsExpr cntRange linkToSource atRandom gc? =>
    let runWithChooser (chooser : PlayerId) : Game × Option StepOutcome × Array InterpCont :=
      if !g.stillInGame chooser then
        (g, some { objects := #[], succeeded := false }, #[])
      else
        let cands := (resolveLiveObjectsWithTargeting g env objsExpr).map (·.id)
        let (lo, hi) := evalInterpCountRange g env cntRange
        let linkSrc? := if linkToSource then ctx.sourceId else none
        if cands.size < lo then
          (g, some { objects := #[], succeeded := false }, #[])
        else
          let hiEff := min hi cands.size
          if atRandom && lo == 1 && hiEff == 1 && !cands.isEmpty then
            let picked : Array ObjectId :=
              if cands.size == 1 then cands
              else
                let h0 : UInt64 := (0x9e3779b97f4a7c15 ^^^ g.events.size.toUInt64 ^^^ g.nextObjectId.toUInt64 ^^^ g.timestamp.toUInt64) * 6364136223846793005 + 1442695040888963407
                let idx := (h0 % cands.size.toUInt64).toNat
                match cands[idx]? with | some oid => #[oid] | none => cands.extract 0 1
            let g :=
              match linkSrc? with
              | some sid => if (g.findObject? sid).isSome then g.changeObject sid (.linkedObjects picked) else g
              | none => g
            (g, some { objects := picked, movedCount := picked.size, succeeded := !picked.isEmpty }, #[])
          else if lo == hiEff && lo == cands.size && gc?.isNone then
            let g :=
              match linkSrc? with
              | some sid => if (g.findObject? sid).isSome then g.changeObject sid (.linkedObjects cands) else g
              | none => g
            (g, some { objects := cands, movedCount := cands.size, succeeded := !cands.isEmpty }, #[])
          else
            let canDecline := lo == 0
            let distinctNames := gc? == some .distinctNames
            let distinctPowers := gc? == some .distinctPowers
            let distinctManaValues := gc? == some .distinctManaValues
            let minCardTypes? : Option Nat := match gc? with | some (.minCardTypes n) => some n | _ => none
            let prompt :=
              let gcStr :=
                if distinctNames then " with different names"
                else if distinctPowers then " with different powers"
                else if distinctManaValues then " with different mana values"
                else match minCardTypes? with | some n => s!" with {n} or more card types among them" | none => ""
              if lo == hiEff then
                if lo == 1 then s!"choose an object{gcStr}"
                else s!"choose {lo} objects{gcStr}"
              else s!"choose {lo} to {hiEff} objects{gcStr}"
            let defPick : ObjectChoiceDefault :=
              if distinctNames then .distinctNames hiEff
              else if distinctPowers then .distinctPowers hiEff
              else if distinctManaValues then .distinctManaValues
              else match minCardTypes? with
              | some n => .minCardTypes n
              | none => .first (if lo > 0 then lo else hiEff)
            let g1 := g.beginResolutionChoice chooser
              (.chooseObjects {
                candidates := cands
                prompt
                policy := .range lo hiEff canDecline distinctNames
                defaultPick := defPick
                action := .resumeInterp
                distinctPowers
                distinctManaValues
                minCardTypes?
              })
              s!"{g.playerName chooser} chooses object(s)"
            (g1, none, #[.onObjectsChoice (.deliverChosenObjects linkSrc?)])
    match chExpr with
    | .chosenBy whoSel _ pf =>
      let legal := (EvalExpr.evalPlayerFilter g env pf).filter g.stillInGame
      if legal.isEmpty then
        (g, some { objects := #[], succeeded := false }, #[])
      else if h1 : legal.size = 1 then
        runWithChooser (legal[0]'(by omega))
      else
        let selector := ((EvalExpr.evalPlayer g env whoSel).find? g.stillInGame).getD ctx.controller
        let freshVar : VarId := ⟨9000 + env.stepEnv.size⟩
        let g1 := g.beginResolutionChoice selector
          (.chooseOption (.player legal none "choose a player"))
          s!"{g.playerName selector} chooses a player"
        (g1, none, #[.bindClose freshVar g.events.size ctx.oneShotEffectId
          (.player (.chooseObjects (.stepPlayers freshVar) objsExpr cntRange linkToSource atRandom gc?))])
    | _ =>
      let chooser := (EvalExpr.evalPlayer g env chExpr)[0]?.getD ctx.controller
      runWithChooser chooser
  | .chooseOnePerPlayerThenSacrificeUnshared chExpr filter =>
    let chooser := (EvalExpr.evalPlayer g env chExpr)[0]?.getD ctx.controller
    let pids := g.apnapOrder.filter g.stillInGame
    (g.stepChooseOnePerPlayerUnshared chooser filter pids #[] cause, none, #[])
  | .chooseOnePerSubtype chExpr subtypes pool =>
    let chooser := (EvalExpr.evalPlayer g env chExpr)[0]?.getD ctx.controller
    let (g1, ov?) := g.stepChooseOnePerSubtype chooser pool subtypes #[]
    (g1, ov?, #[])
  | .airbend objsExpr =>
    -- CR 701.65a–b: Exile each object in `objs` (permanents and/or spells), grant each
    -- exiled card's owner indefinite permission to cast it from exile for `{2}`, and
    -- emit `.bent .airbend` only when one or more objects are exiled.
    let objs := resolveLiveObjects g env objsExpr
    let (g1, exiledAny) := g.withBatchReturn (some cause) fun g => Id.run do
      let mut g := g
      let mut exiledPairs : Array (ObjectId × PlayerId × String) := #[]
      let mut anyEx : Bool := false
      for o in objs do
        if let some cur := g.findObject? o.id then
          if cur.isOnBattlefield || cur.zone == .stack then
            let nm := g.name cur
            let isTok := cur.printed.isToken || cur.isCopy
            let own := cur.owner
            let evIdxBefore := g.events.size
            let (g', _) := g.move cur.id .exile none (verb := some .exile) (actor := some ctx.controller) (cause := some cause)
            g := g'
            if !isTok then
              let exiledAll := g.followMovedAllToZone cur.id (· == .exile)
              for ex in exiledAll do
                exiledPairs := exiledPairs.push (ex.id, own, if exiledAll.size == 1 then nm else g.name ex)
                anyEx := true
            else
              let movedToExile :=
                !(g.followMovedAllToZone cur.id (· == .exile)).isEmpty ||
                (g.events.extract evIdxBefore g.events.size).any fun e =>
                  match e.change with
                  | .rules (.zone (.moved before _ _ toZone ..)) =>
                    before.id == some cur.id && toZone == .exile
                  | _ => false
              if movedToExile then
                anyEx := true
                g := g.logMsg s!"{nm} is exiled (airbend)"
      for (exId, own, nm) in exiledPairs do
        let perm : PlayPermission := {
          player := own
          whileExiled := true
          landsAllowed := false
          altCost? := some (CostSpec.ofMana (ManaCost.ofGeneric 2))
        }
        g := (g.createEffect (.playPermission exId perm (turnEnds := 0) (d := .whileInZone exId .exile)) (cause := some cause)).logMsg
          s!"{nm} is airbent (exiled; {g.playerName own} may cast it from exile for \{2})"
      if anyEx && g.stillInGame ctx.controller then
        g := g.record (GameEvent.bent g.turnNumber ctx.controller .airbend cause)
      return (g, anyEx)
    (g1, some { succeeded := exiledAny }, #[])
  | .chooseSubsetTotalPowerThenSacrificeRest maxPower =>
    let pids := g.apnapOrder.filter g.stillInGame
    (g.stepChooseSubsetTotalPower maxPower pids #[] cause, none, #[])
  | .choosePartyThenSacrificeRest who =>
    let evalPids := (EvalExpr.evalPlayer g env who).filter g.stillInGame
    let pids := g.apnapOrder.filter evalPids.contains
    (g.stepChooseParty pids pids #[] cause, none, #[])
  | .chooseUpToThenSacrificeRest filter maxKeep destroyInstead destroyFilter? =>
    let pids := g.apnapOrder.filter g.stillInGame
    (g.stepChooseUpToKeepThenSacrificeRest filter maxKeep pids #[] cause destroyInstead destroyFilter?, none, #[])
  | .exileAndCloakPile objExpr topCnt enterTapped =>
    let liveObjs := (resolveLiveObjects g env objExpr).filter (fun o => !o.printed.isToken)
    let topN := (EvalExpr.evalValue g env topCnt).toNat
    if topN == 0 then
      if liveObjs.isEmpty || !g.stillInGame ctx.controller then
        (g, some { succeeded := false }, #[])
      else
        let cands := liveObjs.map (·.id)
        (g.beginResolutionChoice ctx.controller
          (.chooseObjects {
            candidates := cands
            prompt := s!"choose any number of matching creatures to exile face down and cloak (0 to {cands.size}), or decline"
            policy := .range 0 cands.size true
            defaultPick := .all
            action := .resumeInterp
            liveZone? := some .battlefield
          })
          s!"{g.playerName ctx.controller} chooses any number of creatures to exile in a face-down pile and cloak",
         none, #[.onObjectsChoice (.exileAndCloakPileChosen enterTapped cause)])
    else
      let topIds : Array ObjectId :=
        match g.findPlayer? ctx.controller with
        | some pl =>
          let n := min topN pl.library.size
          (pl.library.extract (pl.library.size - n) pl.library.size).reverse
        | none => #[]
      let srcIds : Array ObjectId :=
        topIds.foldl (fun acc id => if acc.contains id then acc else acc.push id) (liveObjs.map (·.id))
      let g1 := g.withBatch (some cause) fun g => Id.run do
        let mut g := g
        for oid in srcIds do
          if (g.findObject? oid).isSome then
            let (g', _) := g.move oid .exile none (verb := some .exile) (actor := some ctx.controller)
              (cause := some cause) (faceDown? := some true)
            g := g'
        return g
      let pileIds : Array ObjectId :=
        srcIds.filterMap fun oid => (g1.followMovedToZone? oid (· == .exile)).map (·.id)
      if pileIds.isEmpty then
        (g1, some { succeeded := false }, #[])
      else if pileIds.size == 1 then
        let g2 := g1.cloakIdsInOrder ctx.controller pileIds enterTapped (cause := some cause)
        (g2, some { objects := pileIds, movedCount := pileIds.size, succeeded := true }, #[])
      else
        let g2 := g1.changes #[
          .pending (.resolveRandom (.orderInto pileIds .battlefield (some cause) (some (ctx.controller, enterTapped)))),
          .afterRandom (.continueInterpreter ctx.controller)
        ]
        (g2.logMsg s!"{g1.playerName ctx.controller} shuffles {pileIds.size} face-down exiled cards to cloak", none, #[])
  | .eachDiscardOrSacrifice playerExprs cardPred permPred =>
    let pids := playerExprs.foldl (fun acc pe =>
      (EvalExpr.evalPlayer g env pe).foldl (fun a q =>
        if a.contains q || !g.stillInGame q then a else a.push q) acc) #[]
    let (g1, out?) := g.stepEachDiscardOrSacrifice cardPred permPred pids #[] cause
    (g1, out?, #[])
  | .eachPlayerChoosesThenExile filter maxPerPlayer destroyInstead startWithNextOpp ownControlOnly exactCount untilSourceLeaves phaseOutUnchosen =>
    let order : Array PlayerId :=
      if ownControlOnly && !startWithNextOpp && !phaseOutUnchosen then
        -- CR 101.4 / Foreboding Steamboat ruling 147: starting with active player, in turn order.
        g.apnapOrder.filter g.stillInGame
      else
        let nPl := g.players.size
        let startOffset : Nat :=
          if !startWithNextOpp || nPl == 0 then 0
          else
            Id.run do
              for k in [1:nPl] do
                let pid : PlayerId := ⟨(ctx.controller.idx + k) % nPl⟩
                if g.isLivingOpponentOf ctx.controller pid then return k
              return 0
        Id.run do
          let mut out : Array PlayerId := #[]
          for k in [0:nPl] do
            let pid : PlayerId := ⟨(ctx.controller.idx + startOffset + k) % nPl⟩
            if g.stillInGame pid then out := out.push pid
          return out
    (g.stepEachPlayerChooseExile ctx.controller filter maxPerPlayer order #[] cause destroyInstead
      ownControlOnly exactCount untilSourceLeaves ctx.sourceId phaseOutUnchosen, none, #[])
  | .eachExilesCardOrPermanent whoFilter cardPred permPred =>
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayerFilter g env whoFilter)
    (g.stepEachExilesCardOrPermanent pids cardPred permPred #[] cause, none, #[])
  | .eachOpponentChoosesDistinctToBattlefield zones filter =>
    let nPl := g.players.size
    let order : Array PlayerId := Id.run do
      let mut out : Array PlayerId := #[]
      for k in [1:nPl] do
        let pid : PlayerId := ⟨(ctx.controller.idx + k) % nPl⟩
        if g.isLivingOpponentOf ctx.controller pid then out := out.push pid
      return out
    (g.stepEachOpponentChooseDistinctToBattlefield ctx.controller zones filter order #[] cause, none, #[])
  | .eachMayDiscardHandAndDraw drawCount opponentsOnly =>
    let pids := g.apnapOrder.filter fun q =>
      g.stillInGame q && (!opponentsOnly || g.isLivingOpponentOf ctx.controller q)
    let (g1, out?) := g.stepEachMayDiscardHandAndDraw drawCount pids #[] cause false
    (g1, out?, #[])
  | .eachMayShuffleHandGraveyardDraw drawCount =>
    let pids := g.apnapOrder.filter g.stillInGame
    let (g1, out?) := g.stepEachMayDiscardHandAndDraw drawCount pids #[] cause true
    (g1, out?, #[])
  | .eachDiscardThenDrawIfNot targetPlayers pred =>
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env targetPlayers)
    let (g1, out?) := g.stepEachDiscardThenDrawIfNot ctx.controller pred pids pids #[] cause
    (g1, out?, #[])
  | .chooseLinkedObject srcExpr filter =>
    match (resolveLiveObjects g env srcExpr)[0]? with
    | none => (g, none, #[])
    | some src =>
      let linkedIds := g.allLinkedExilesOf src.id
      let cands := linkedIds.filter fun eid =>
        (g.findObject? eid).any fun o =>
          o.zone == .exile && EvalExpr.evalObjectPred g env (.live o) filter
      if cands.isEmpty || !g.stillInGame ctx.controller then
        (g.logMsg s!"No matching exiled card to choose for {g.name src}", none, #[])
      else if h1 : cands.size = 1 then
        let cid := cands[0]'(by omega)
        let cName := ((g.findObject? cid).map g.name).getD "card"
        let g1 := (g.changeObject src.id (.linkedObjects #[cid])).logMsg
          s!"{g.playerName ctx.controller} chooses {cName} for {g.name src}"
        (g1, some { objects := #[cid], succeeded := true }, #[])
      else
        let g1 := g.beginResolutionChoice ctx.controller
          (.chooseObjects {
            candidates := cands
            prompt := s!"choose a card exiled with {g.name src}"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .chooseLinkedExileObject src.id
            autoResolveOnSingle := true
          })
          s!"{g.playerName ctx.controller} chooses a card exiled with {g.name src}"
        (g1, none, #[])
  | .discardHandThenDrawDelta whoFilter delta =>
    let pids := apnapLivingPlayers g (EvalExpr.evalPlayer g env (.matching whoFilter.relation whoFilter.pred))
    let pairs : Array (PlayerId × ObjectId) :=
      pids.foldl (fun acc q => acc ++ (g.discardableHandIds q).map (q, ·)) #[]
    let startIdx := g.events.size
    let g1 :=
      if pairs.isEmpty then g
      else g.withBatch (some cause) fun g =>
        g.discardMultiHandIdsLoop pairs (logEach := true) (cause := some cause)
    if g1.sbaPaused || g1.pending != .none then
      (g1, none, #[.afterDiscardHandBatch pids delta startIdx cause])
    else
      let (g2, cs) := finishDiscardHandThenDrawDelta g1 pids delta startIdx cause
      (g2, none, cs)
  | .mutualTopCardRevealLifeLoss playersExpr =>
    -- Parker Luck: two target players each reveal the top card of their library, each lose
    -- life equal to the mana value of the card revealed by the other player, then each put
    -- the card they revealed into their hand.
    let pids := (EvalExpr.evalPlayer g env playersExpr).filter g.stillInGame
    if pids.isEmpty then (g, none, #[])
    else
      let revealed : Array (PlayerId × Option ObjectId × Nat) := pids.map fun q =>
        match (g.findPlayer? q).bind (·.library.back?) with
        | some cid =>
          let mv := (g.findObject? cid).map (g.objectManaValue ·) |>.getD 0
          (q, some cid, mv)
        | none => (q, none, 0)
      let g := g.withBatch (some cause) fun g =>
        revealed.foldl (fun g (q, cid?, _) =>
          match cid? with
          | some cid =>
            let nm := (g.findObject? cid).map g.name |>.getD "a card"
            (g.record (GameEvent.revealed g.turnNumber q #[cid] (cause := some cause))).logMsg
              s!"{g.playerName q} reveals {nm} from the top of their library"
          | none => g) g
      let g :=
        if h2 : revealed.size >= 2 then
          let (p0, _, mv0) := revealed[0]'(by omega)
          let (p1, _, mv1) := revealed[1]'(by omega)
          g.withBatch (some cause) fun g =>
            let g := if mv1 > 0 then g.loseLife p0 mv1 (cause := some cause) else g
            if mv0 > 0 then g.loseLife p1 mv0 (cause := some cause) else g
        else g
      let g := g.withBatch (some cause) fun g =>
        revealed.foldl (fun g (q, cid?, _) =>
          match cid? with
          | some cid =>
            if (g.findObject? cid).any (·.zone == .library q) then
              let nm := (g.findObject? cid).map g.name |>.getD "a card"
              let (g', _) := g.move cid (.hand q) none (cause := some cause)
              g'.logMsg s!"{g'.playerName q} puts {nm} into their hand"
            else g
          | none => g) g
      (g, none, #[])
  | .modifySpeed whoExpr delta minSpeed =>
    let pids := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
    let g1 := pids.foldl (fun g p =>
      match g.findPlayer? p with
      | none => g
      | some pl =>
        if delta < 0 then
          -- Reducing speed (e.g., Spikeshell Harrier: "reduce that player's speed by 1 to a minimum of 1").
          -- If the player has no speed, speed cannot be reduced; never increase speed above current value.
          match pl.speed with
          | none => g
          | some cur =>
            let sub := delta.natAbs
            let target := max minSpeed (cur - sub)
            let next := min cur target
            if next == cur then g
            else
              (g.record (GameEvent.speedSet g.turnNumber p next (cause := cause))).logMsg
                s!"{pl.name}'s speed becomes {next}"
        else if delta > 0 then
          let cur := pl.speedValue
          let next := min 4 (max minSpeed (cur + delta.toNat))
          if some next == pl.speed then g
          else
            (g.record (GameEvent.speedSet g.turnNumber p next (cause := cause))).logMsg
              s!"{pl.name}'s speed becomes {next}"
        else g) g
    (g1, none, #[])
  | .separatePermanentsAndSacrificePile victimExpr splitterExpr =>
    -- Liliana of the Veil −6: `splitter` separates all permanents `victim` controls into two piles
    -- (either pile may be empty), then `victim` chooses one pile and sacrifices all permanents in it.
    let victim? := (EvalExpr.evalPlayer g env victimExpr).find? g.stillInGame
    let splitter? := (EvalExpr.evalPlayer g env splitterExpr).find? g.stillInGame
    match victim?, splitter? with
    | some victim, some splitter =>
      let allPerms := (g.permanentsOf victim).map (·.id)
      if allPerms.isEmpty then
        (g.logMsg s!"{g.playerName victim} controls no permanents", none, #[])
      else
        let g1 := g.beginResolutionChoice splitter
          (.chooseObjects {
            candidates := allPerms
            prompt := s!"choose permanents {g.playerName victim} controls for Pile 1 (the rest form Pile 2; either pile may be empty)"
            policy := .range 0 allPerms.size true
            defaultPick := .first (allPerms.size / 2)
            action := .resumeInterp
            liveZone? := some .battlefield
          })
          s!"{g.playerName splitter} separates {g.playerName victim}'s permanents into two piles"
        (g1, none, #[.onObjectsChoice (.lilianaSeparatePiles splitter victim allPerms cause)])
    | _, _ => (g, none, #[])
  | .anyOpponentMayTakeDamage srcExpr amtExpr =>
    -- Vexing Devil: in turn order, any opponent may have `src` deal `amt` damage to them;
    -- delivers `succeeded := anyAccepted` even if damage is prevented or redirected.
    let amount := (EvalExpr.evalValue g env amtExpr).toNat
    let srcObj? := (resolveLiveObjects g env srcExpr)[0]?
    let srcSnap? := (srcObj?.map g.snapshot).orElse (fun _ => ctx.sourceSnapshot)
    let opps := (g.playersInOrderFrom g.activePlayer (fun pl => g.stillInGame pl.id)).filter fun pid =>
      g.isLivingOpponentOf ctx.controller pid
    if opps.isEmpty then
      (g, some { succeeded := false }, #[])
    else
      (g, none, #[.vexingDevilStep (srcObj?.map (·.id)) srcSnap? amount opps 0 false cause])
  | .revealTopOpponentMayMillForDamage srcExpr whoExpr =>
    -- Sin Prodder: reveal top card of library; each opponent in turn order starting with
    -- the one after you may have you put it into your graveyard (immediately taking MV
    -- damage and stopping); otherwise put it into your hand.
    let owner := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    if !g.stillInGame owner then
      (g, none, #[])
    else
      match (g.findPlayer? owner).bind (·.library.back?) with
      | none => (g, none, #[])
      | some topId =>
        let cName := (g.findObject? topId).map g.name |>.getD "a card"
        let g1 := (g.record (GameEvent.revealed g.turnNumber owner #[topId] (cause := some cause)))
          |>.logMsg s!"{g.playerName owner} reveals {cName}"
        let srcObj? := (resolveLiveObjects g1 env srcExpr)[0]?
        let srcSnap? := (srcObj?.map g1.snapshot).orElse (fun _ => ctx.sourceSnapshot)
        let opps := (g1.playersInOrderFrom ctx.controller (fun pl => g1.stillInGame pl.id)).filter fun pid =>
          g1.isLivingOpponentOf ctx.controller pid
        if opps.isEmpty then
          let (g2, _) := g1.move topId (.hand owner) none (cause := some cause)
          (g2.logMsg s!"{g2.playerName owner} puts {cName} into their hand", none, #[])
        else
          (g1, none, #[.ext (.sinProdderStep (srcObj?.map (·.id)) srcSnap? owner topId opps 0 cause none none)])
  | .anyOpponentMaySacrifice pred =>
    -- Desecration Demon: in turn order, each opponent may sacrifice a matching permanent they control;
    -- delivers `succeeded := anySacrificed` after all opponents have decided.
    let opps := (g.playersInOrderFrom g.activePlayer (fun pl => g.stillInGame pl.id)).filter fun pid =>
      g.isLivingOpponentOf ctx.controller pid
    if opps.isEmpty then
      (g, some { succeeded := false }, #[])
    else
      (g, none, #[.desecrationDemonStep pred opps 0 false cause])
  | .killingWave scope xExpr =>
    -- Killing Wave: in APNAP order, each player chooses for each matching permanent they control whether to pay X life
    -- (against their available life total), then all life is paid and unpaid permanents are sacrificed simultaneously.
    let xLife := (EvalExpr.evalValue g env xExpr).toNat
    let entries : Array (PlayerId × ObjectId) :=
      g.apnapOrder.foldl (fun acc p =>
        if g.stillInGame p then
          let matching := (g.permanentsOf p).filter fun o =>
            EvalExpr.evalObjectPred g env (.live o) scope.pred
          acc ++ matching.map (fun c => (p, c.id))
        else acc) #[]
    if entries.isEmpty then
      (g, none, #[])
    else
      (g, none, #[.killingWaveStep xLife entries 0 #[] #[] cause])
  | .manifestDread whoExpr timesExpr =>
    let pids := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
    let times := (EvalExpr.evalValue g env timesExpr).toNat
    if pids.isEmpty || times == 0 then
      (g, some { objects := #[], movedCount := 0, succeeded := false }, #[])
    else
      let queue : Array PlayerId :=
        pids.foldl (fun acc p => acc ++ Array.replicate times p) #[]
      (g, none, #[.ext (.manifestDreadStep queue #[] cause)])
  | .opponentPicksOneOfTwoTargets dmgExpr =>
    let live := (resolveLiveObjects g env (.target 0)).filter (fun o => o.isOnBattlefield && g.isCreature o)
    let dmg := (EvalExpr.evalValue g env dmgExpr).toNat
    match live[0]?, live[1]? with
    | none, _ =>
      (g, none, #[])
    | some target, none =>
      let srcObj? := ctx.sourceId.bind g.findObject?
      let srcSnap? := (srcObj?.map g.snapshot).orElse (fun _ => ctx.sourceSnapshot)
      let srcName := (srcObj?.map g.name).orElse (fun _ => srcSnap?.map (·.name)) |>.getD "it"
      let g1 :=
        if dmg > 0 then
          g.dealDamageFrom srcName target (Int.ofNat dmg)
            (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
        else g
      (g1, none, #[])
    | some c0, some c1 =>
      let chooser := ((g.controllerOf c0).filter g.stillInGame).getD ctx.controller
      if !g.stillInGame chooser then
        (g, none, #[])
      else
        let g1 := g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := #[c0.id, c1.id]
            prompt := s!"choose a creature to be dealt {dmg} damage (the other can't block this turn)"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .resumeInterp
            liveZone? := some .battlefield
          })
          s!"{g.playerName chooser} chooses a creature to be dealt {dmg} damage"
        (g1, none, #[.onObjectsChoice (.trialOfAgonyPick c0.id c1.id dmg cause)])
  | .eachMayDiscardOrSacrifice playersFilter cardPred permPred =>
    let opps := (EvalExpr.evalPlayerFilter g env playersFilter).filter g.stillInGame
    if opps.isEmpty then
      (g, some { players := #[], succeeded := false }, #[])
    else
      (g, none, #[.ext (.eachMayDiscardOrSacrificeStep cardPred permPred opps 0 #[] cause)])
  | .schemeAction abandonSelf =>
    if abandonSelf then
      match ctx.sourceId with
      | some sid =>
        let (g', ok) := g.abandonScheme ctx.controller sid (cause := some cause)
        (g', some { objects := if ok then #[sid] else #[], succeeded := ok }, #[])
      | none =>
        (g, some { succeeded := false }, #[])
    else
      match ctx.triggerSubjectId with
      | some tid =>
        let isScheme := (g.findObject? tid).any fun o =>
          o.zone == .command && (g.baseCard o).types.contains .scheme
        if isScheme then
          let (g', ids) := g.setSchemeInMotionReturn ctx.controller tid (cause := some cause)
          (g', some { objects := ids, succeeded := !ids.isEmpty }, #[])
        else
          (g, some { succeeded := false }, #[])
      | none =>
        let (g', ids) := g.setTopSchemeInMotion ctx.controller (cause := some cause)
        (g', some { objects := ids, succeeded := !ids.isEmpty }, #[])
  | .putOnePerCardTypeFromHand cardTypeSource =>
    let refObjs := resolveLiveObjects g env cardTypeSource
    let typesPresent : Array CardType := refObjs.foldl (fun acc o =>
      (g.types o).foldl (fun a ty => if ty.isPermanentType && !a.contains ty then a.push ty else a) acc) #[]
    let handPermCards := ((((g.findPlayer? ctx.controller).map (·.hand)).getD #[]).filterMap g.findObject?).filter fun o =>
      (g.types o).any (fun ty => typesPresent.contains ty)
    if typesPresent.isEmpty || handPermCards.isEmpty || !g.stillInGame ctx.controller then
      (g, some { objects := #[], movedCount := 0, succeeded := false }, #[])
    else
      let rem := typesPresent.toList
      match rem with
      | [] => (g, some { objects := #[], movedCount := 0, succeeded := false }, #[])
      | ty0 :: restTys =>
        let cands := handPermCards.filter (fun o => (g.types o).contains ty0) |>.map (·.id)
        if cands.isEmpty then
          (g, none, #[.onObjectsChoice (.onePerTypeMove ctx.controller (handPermCards.map (·.id)) restTys.toArray #[] (.battlefield .controller) .put {} cause) (some #[])])
        else
          let g1 := g.beginResolutionChoice ctx.controller
            (.chooseObjects {
              candidates := cands
              prompt := s!"may put a {ty0.oracleWord} card from your hand onto the battlefield, or decline"
              policy := .range 0 1 true
              defaultPick := .first 1
              action := .resumeInterp
              liveZone? := some .hand
            })
            s!"{g.playerName ctx.controller} may put a {ty0.oracleWord} card from hand onto the battlefield"
          (g1, none, #[.onObjectsChoice (.onePerTypeMove ctx.controller (handPermCards.map (·.id)) restTys.toArray #[] (.battlefield .controller) .put {} cause)])
  | .parley manaColor lifePerNonland eachDraws investigateInstead =>
    let players := g.apnapOrder.filter g.stillInGame
    let (g1, revealedIds, nonlandCount) : Game × Array ObjectId × Nat :=
      players.foldl (fun (acc, revIds, nlCnt) p =>
        match (acc.findPlayer? p).bind (·.library.back?) with
        | none => (acc, revIds, nlCnt)
        | some cid =>
          let acc := acc.record (GameEvent.revealed acc.turnNumber p #[cid] (cause := some cause))
          let (acc, isNl) :=
            match acc.findObject? cid with
            | some card =>
              (acc.logMsg s!"{acc.playerName p} reveals {acc.name card}", !acc.isLand card)
            | none => (acc, false)
          (acc, revIds.push cid, if isNl then nlCnt + 1 else nlCnt)) (g, #[], 0)
    let drawConts : Array InterpCont :=
      if eachDraws && !players.isEmpty then
        #[.ext (.temptingOfferDrawLoop (players.map (·, 1)) cause)]
      else #[]
    if investigateInstead then
      let invConts : Array InterpCont :=
        if nonlandCount > 0 && g1.stillInGame ctx.controller then
          #[.afterCreateTokensLoop #[ctx.controller] nonlandCount (.predefined .clue #[])
            { isInvestigate := true } #[] env.toStored cause]
        else #[]
      (g1, some { objects := revealedIds, players, succeeded := !revealedIds.isEmpty }, drawConts ++ invConts)
    else
      let g2 :=
        if nonlandCount > 0 && g1.stillInGame ctx.controller then
          let gMana := g1.addMana ctx.controller (ManaType.colored manaColor) nonlandCount
            (source := ctx.sourceId) (cause := some cause)
          if lifePerNonland > 0 then
            gMana.gainLife ctx.controller (nonlandCount * lifePerNonland) (cause := some cause)
          else gMana
        else g1
      (g2, some { objects := revealedIds, players, succeeded := !revealedIds.isEmpty }, drawConts)
  | .temptingOfferSearch filter dest mods =>
    let opps : Array PlayerId :=
      (g.playersInOrderFrom ctx.controller (fun pl => g.stillInGame pl.id)).filter fun pid =>
        g.isLivingOpponentOf ctx.controller pid
    let searchers0 : Array PlayerId :=
      if g.stillInGame ctx.controller then #[ctx.controller] else #[]
    let spec0 : SearchLibrarySpec := {
      searcher := .you
      zones := .yourLibrary
      filter
      count := .upTo (.const 1)
      dest
      mods
      reveal := false
      shuffle := false
    }
    let g1 := if g.stillInGame ctx.controller then execSearchLibrary g env ctx spec0 else g
    (g1, none, #[.ext (.temptingOfferSearchStep filter dest mods opps 0 #[] searchers0 0 cause none #[] none 0)])
  | .eachPlayerMayDrawThenGainLife drawCount lifePerDrawer =>
    let players := g.apnapOrder.filter g.stillInGame
    if players.isEmpty || drawCount == 0 then
      (g, some { players := #[], succeeded := false }, #[])
    else
      (g, none, #[.ext (.eachPlayerMayDrawStep drawCount lifePerDrawer players 0 #[] 0 0 cause none)])
  | .selectiveObliteration =>
    let order := g.apnapOrder.filter g.stillInGame
    if order.isEmpty then (g, none, #[])
    else
      (g, none, #[.ext (.selectiveObliterationStep order 0 #[] cause none)])
  | .eachMayExileHandAndDraw drawCountExpr =>
    let drawCount := (EvalExpr.evalValue g env drawCountExpr).toNat
    let order := g.apnapOrder.filter g.stillInGame
    if order.isEmpty then (g, some { objects := #[], players := #[], succeeded := false }, #[])
    else
      (g, none, #[.ext (.eachMayExileHandAndDrawStep order 0 #[] drawCount cause none)])
  | .revealHandOrTopAndPut whoExpr pred =>
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    if !g.stillInGame p then (g, some { objects := #[], succeeded := false }, #[])
    else
      (g, none, #[.ext (.revealHandOrTopStep p pred cause none none)])
  | .willOfTheCouncilExile pred secret upToOne destroyInstead zones dest? =>
    -- CR 701.38 / OTC rulings (Council's Judgment), PIP Secret council (Vault 11: Voter's Dilemma),
    -- and CMM (Custodi Squire: graveyard voting returning to hand).
    let n := g.players.size
    let baseVoters : Array PlayerId :=
      (List.range n).toArray.filterMap fun offset =>
        let q : PlayerId := ⟨(ctx.controller.idx + offset) % n⟩
        if g.stillInGame q then some q else none
    let voters : Array (PlayerId × Bool) := g.expandVoterQueue baseVoters true
    let cands : Array ObjectId :=
      if zones == .battlefield then
        (g.battlefield.filter fun o => EvalExpr.evalObjectPred g env (.live o) pred).map (·.id)
      else
        (EvalExpr.evalObjects g env (.inZones zones pred)).filterMap ObjectView.id?
    if voters.isEmpty || cands.isEmpty then
      (g, some { objects := #[], succeeded := false }, #[])
    else
      (g, none, #[.willOfTheCouncilVote cands none voters #[] cause none secret upToOne destroyInstead false false dest?])
  | .eachPlayerChoosesCreatureType =>
    let order := g.apnapOrder.filter g.stillInGame
    if order.isEmpty then
      (g, some { chosenSubtypes := #[], succeeded := false }, #[])
    else
      (g, none, #[.ext (.eachPlayerChoosesCreatureTypeStep order 0 #[] cause none)])
  | .joinForcesPayMana =>
    let n := g.players.size
    let order : Array PlayerId :=
      (List.range n).toArray.filterMap fun offset =>
        let q : PlayerId := ⟨(ctx.controller.idx + offset) % n⟩
        if g.stillInGame q then some q else none
    if order.isEmpty then
      (g, some { chosenNumber := 0, succeeded := false }, #[])
    else
      (g, none, #[.ext (.joinForcesPayManaStep order 0 0 cause none)])
  | .eachExileUntilNonlandAndCast whoExpr =>
    let raw := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
    let order := g.apnapOrder.filter raw.contains
    if order.isEmpty then
      (g, some { objects := #[], succeeded := false }, #[])
    else
      (g, none, #[.ext (.eachExileUntilNonlandLoop order 0 #[] #[] cause none)])
  | .resolveRadiation =>
    -- CR 729.1: Mill N cards where N is your current rad counter count; for each nonland
    -- card milled this way, lose 1 rad counter and 1 life (or gain 1 life under Strong).
    let p := ctx.controller
    if !g.stillInGame p then (g, none, #[])
    else
      let radCount := ((g.findPlayer? p).map (·.counterCount .rad)).getD 0
      if radCount == 0 then (g, none, #[])
      else
        let g1 := g.millWithFollowUp p radCount (cause := some (.gameRule .radiation))
          (followUp? := some { isRadTrigger := true })
        (g1, none, #[])
  | .secretNumberMatch oppExpr lo hi =>
    -- `Expert-Level Safe`: controller and opponent each secretly choose a number in `[lo, hi]`.
    match (EvalExpr.evalPlayer g env oppExpr).find? g.stillInGame with
    | none => (g, some { succeeded := false }, #[])
    | some opp =>
      (g, none, #[.ext (.secretNumberMatchStep opp lo hi none none cause)])
  | .drawThenDiscardCompareMv oppExpr =>
    -- `Cait, Cage Brawler`: you and defending player (or `oppExpr`) each draw a card, then discard a card;
    -- succeeds iff you discarded a card with mana value ≥ the card that player discarded (PIP ruling).
    let opp? := (EvalExpr.evalPlayer g env oppExpr).find? g.stillInGame
    match opp? with
    | none =>
      let g1 := g.draw ctx.controller 1 (cause := some cause)
      (g1, none, #[.ext (.drawThenDiscardCompareStep ctx.controller ctx.controller 1 none cause none)])
    | some opp =>
      (g, none, #[.ext (.drawThenDiscardCompareStep ctx.controller opp 0 none cause none)])
  | .collectEvidence whoExpr amt? optional =>
    match (EvalExpr.evalPlayer g env whoExpr).find? g.stillInGame with
    | none => (g, some { succeeded := false }, #[])
    | some actor =>
      match amt? with
      | some ve =>
        let minMv := (EvalExpr.evalValue g env ve).toNat
        let pick : CostPick :=
          .custom (.exile (.totalManaValueAtLeast (.const (Int.ofNat minMv)))
            .yourGraveyard (.filter (.isKind .card)) true)
        if !g.costPicksPayable actor ctx.sourceId #[pick] then
          (g.logMsg s!"{g.playerName actor} can't collect evidence {minMv}", some { succeeded := false }, #[])
        else
          let cands := g.costPickCandidates actor ctx.sourceId pick
          if minMv == 0 && cands.isEmpty then
            let g1 := (g.record (GameEvent.collectedEvidence g.turnNumber actor (some cause)))
              |>.logMsg s!"{g.playerName actor} collects evidence 0"
            (g1, some { chosenNumber := 0, succeeded := true }, #[])
          else
            let prompt :=
              if optional then s!"may collect evidence {minMv} (exile cards with total mana value {minMv} or greater from your graveyard), or decline"
              else s!"collect evidence {minMv} (exile cards with total mana value {minMv} or greater from your graveyard)"
            (g.beginResolutionChoice actor
              (.chooseObjects {
                candidates := cands
                prompt
                policy := .costPick pick ctx.sourceId (canDecline := optional)
                defaultPick := if optional then .decline else .first cands.size
                action := .resumeInterp
                liveZone? := some .graveyard
              })
              s!"{g.playerName actor} {if optional then "may collect" else "collects"} evidence {minMv}",
             none, #[.onObjectsChoice (.collectEvidenceChosen actor minMv cause)])
      | none =>
        let maxMv : Nat := (((g.findPlayer? actor).map (·.graveyard)).getD #[]).foldl (fun acc id =>
          match g.findObject? id with
          | some o => if isDiscardableCard o then acc + g.objectManaValue o else acc
          | none => acc) 0
        (g.beginResolutionChoice actor
          (.chooseOption (.collectEvidenceX maxMv s!"choose X to collect evidence (0 to {maxMv}){if optional then ", or decline" else ""}"))
          s!"{g.playerName actor} {if optional then "may collect" else "collects"} evidence X",
         none, #[.ext (.collectEvidenceXStep actor .noop .noop cause none none)])
  | .secretChooseSubtype opts =>
    if !g.stillInGame ctx.controller || opts.isEmpty then
      (g, some { succeeded := false }, #[])
    else
      let sid? := ctx.sourceId.filter fun id => (g.findObject? id).isSome
      let prompt :=
        let labels := opts.toList.mapIdx fun i s => s!"{i} {s.englishName}"
        s!"secretly choose a creature type: {String.intercalate ", " labels}"
      (g.beginResolutionChoice ctx.controller
        (.chooseOption (.subtype opts true prompt false (sid?.map (·, ctx.controller))))
        s!"{g.playerName ctx.controller} secretly chooses a creature type",
       none, #[])
  | .secretChooseOpponent =>
    if !g.stillInGame ctx.controller then
      (g, some { succeeded := false }, #[])
    else
      let opps := g.apnapOrder.filter (g.isLivingOpponentOf ctx.controller)
      match ctx.sourceId.filter (fun id => (g.findObject? id).isSome), opps.toList with
      | some sid, [opp] =>
        let g1 := (g.changeObject sid (.chosenPlayer (some opp))
          |>.changeObject sid (.secretChooser (some ctx.controller))).logMsg
          s!"{g.playerName ctx.controller} secretly chooses an opponent"
        (g1, some { players := #[opp], succeeded := true }, #[])
      | some sid, _ :: _ :: _ =>
        (g.beginResolutionChoice ctx.controller
          (.chooseOption (.secretChooseOpponent sid ctx.controller opps cause))
          s!"{g.playerName ctx.controller} secretly chooses an opponent",
         none, #[])
      | _, _ => (g, some { succeeded := false }, #[])
  | .eachPlayerMayPutCounters kind amountExpr goadChosen cantAttackControllerUntilNextTurn =>
    let amount := (EvalExpr.evalValue g env amountExpr).toNat
    let order := g.apnapOrder.filter g.stillInGame
    (g.stepEachPlayerMayPutCounters ctx.controller kind amount goadChosen
      cantAttackControllerUntilNextTurn order #[] cause, none, #[])
  | .secretCouncilVoteOtherPlayer damagePerOppVote drawPerYourVote =>
    let order := g.expandVoterQueue (g.apnapOrder.filter g.stillInGame) true
    (g.stepSecretCouncilVoteOtherPlayer ctx.controller ctx.sourceId
      damagePerOppVote drawPerYourVote order #[] cause, none, #[])
  | .secretCouncilVotePlayer =>
    let order := g.expandVoterQueue (g.apnapOrder.filter g.stillInGame) true
    (g.stepSecretCouncilVotePlayer ctx.controller order #[] cause, none, #[])
  | .secretCouncilVotePermanentCounters pred counterKind tapAfter =>
    let order := g.expandVoterQueue (g.apnapOrder.filter g.stillInGame) true
    let cands : Array ObjectId :=
      (g.battlefield.filter fun o => EvalExpr.evalObjectPred g env (.live o) pred).map (·.id)
    (g.stepSecretCouncilVotePermanent ctx.controller cands counterKind tapAfter order #[] cause, none, #[])
  | .eachOpponentExilesGreatestPower spellMasteryCond? =>
    let opps := g.apnapOrder.filter (g.isLivingOpponentOf ctx.controller)
    let dealDmg := spellMasteryCond?.any (EvalExpr.evalCondition g env)
    (g.stepEachOpponentExilesGreatestPower ctx.controller ctx.sourceId dealDmg opps #[] cause, none, #[])
  | .eachPlayerReturnsFromGraveyard maxCount =>
    let order := g.apnapOrder.filter g.stillInGame
    (g.stepEachPlayerReturnsFromGraveyard maxCount order #[] cause, none, #[])
  | .eachOpponentChoosesPermanent pred who =>
    let ordered : Array PlayerId :=
      if who == .matching .opponent .any then
        g.apnapOrder.filter (g.isLivingOpponentOf ctx.controller)
      else
        let voters := EvalExpr.evalPlayer g env who
        g.apnapOrder.foldl (fun acc p =>
          if !g.stillInGame p then acc
          else
            let cnt := voters.foldl (fun c q => if q == p then c + 1 else c) 0
            acc ++ Array.replicate cnt p) #[]
    let (g1, out?) := g.stepEachOpponentChoosesPermanent ctx.controller pred ordered #[] cause
    (g1, out?, #[])
  | .secretBinaryChoiceDamage optA optB dmgAllA dmgAllB dmgMixedA =>
    let opps := g.apnapOrder.filter (g.isLivingOpponentOf ctx.controller)
    (g.stepSecretBinaryChoiceDamage ctx.controller ctx.sourceId
      optA optB dmgAllA dmgAllB dmgMixedA opps #[] cause, none, #[])
  | .noteUnusedCreatureType srcExpr =>
    if !g.stillInGame ctx.controller then
      (g, some { succeeded := false }, #[])
    else
      -- Read noted types from the live permanent on the battlefield, falling back to LKI
      -- (`lastKnownBefore?` / `sourceSnapshot`) plus any types noted on `noteSourceId?`
      -- in `g.events` after the Saga already left the battlefield.
      let liveSrc? :=
        ((resolveLiveObjects g env srcExpr).filter GameObject.isOnBattlefield)[0]?.orElse
          (fun _ => ctx.sourceId.bind g.findLiveSourceObject?)
      let noteSourceId? : Option ObjectId :=
        (liveSrc?.map (·.id)).orElse (fun _ => ctx.sourceId)
      let baseNoted : Array CardSubtype :=
        match liveSrc? with
        | some src => src.status.notedCreatureTypes
        | none =>
          match (ctx.sourceId.bind g.lastKnownBefore?).orElse (fun _ => env.sourceSnapshot) with
          | some eo => eo.notedCreatureTypes
          | none => #[]
      let noted : Array CardSubtype :=
        match noteSourceId? with
        | none => baseNoted
        | some sid =>
          if liveSrc?.isSome then baseNoted
          else
            (g.departedNotedCreatureTypes sid).foldl (fun acc sub =>
              if acc.contains sub then acc else acc.push sub) baseNoted
      let avail := CardSubtype.allCreatureSubtypes.filter (!noted.contains ·)
      if avail.isEmpty then
        (g, some { succeeded := false }, #[])
      else
        (g.beginResolutionChoice ctx.controller
          (.chooseOption (.subtype avail true
            "note a creature type that hasn't been noted for this Saga" false none noteSourceId?))
          s!"{g.playerName ctx.controller} notes an unnoted creature type",
         none, #[])
  | .opponentGuessesTopCardKind whoExpr =>
    let owner := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    if !g.stillInGame owner then
      (g, some { succeeded := false }, #[])
    else
      let opps := g.apnapOrder.filter (g.isLivingOpponentOf owner)
      if opps.isEmpty then
        (g, some { succeeded := false }, #[])
      else
        (g.beginResolutionChoice owner
          (.chooseOption (.gollumChooseKind owner opps))
          s!"{g.playerName owner} chooses land (0) or nonland (1)",
         none, #[])
  | .mayCastWithSuspendCostFromHand =>
    if !g.stillInGame ctx.controller then
      (g, some { succeeded := false }, #[])
    else
      let handSuspend : Array GameObject :=
        match g.findPlayer? ctx.controller with
        | none => #[]
        | some pl =>
          pl.hand.filterMap fun cid =>
            (g.findObject? cid).filter fun o =>
              isDiscardableCard o &&
                (g.currentKeywords o).any (fun | .suspend _ _ => true | _ => false)
      if handSuspend.isEmpty then
        (g, some { succeeded := false }, #[])
      else
        let g1 := g.logMsg s!"{g.playerName ctx.controller} may cast a spell with suspend from their hand by paying its suspend cost"
        (g1, some { objects := handSuspend.map (·.id), succeeded := true }, #[])
  | .seventhDoctorGuess =>
    if !g.stillInGame ctx.controller then
      (g, some { succeeded := false }, #[])
    else
      let handIds : Array ObjectId :=
        match g.findPlayer? ctx.controller with
        | none => #[]
        | some pl => pl.hand.filter fun cid => (g.findObject? cid).any isDiscardableCard
      let defP? : Option PlayerId :=
        ((EvalExpr.evalPlayer g env .defendingPlayer).find? g.stillInGame).orElse fun _ =>
          (g.livingOpponents ctx.controller)[0]?.map (·.id)
      match defP?, handIds.isEmpty with
      | some defP, false =>
        (g.beginResolutionChoice ctx.controller
          (.chooseObjects {
            candidates := handIds
            prompt := "choose a card in your hand (face down) for The Seventh Doctor"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .seventhDoctorChooseCard ctx.controller defP cause
            liveZone? := some .hand
          })
          s!"{g.playerName ctx.controller} chooses a card in their hand (The Seventh Doctor)",
         none, #[])
      | _, _ =>
        -- No card in hand or no defending player -> investigate (Gatherer ruling 13467).
        let (g1, _) := g.createToken ctx.controller clueToken (cause := some cause)
        let g1 := g1.record (GameEvent.investigated g1.turnNumber ctx.controller (cause := cause))
        (g1.logMsg s!"{g1.playerName ctx.controller} investigates", some { createdCount := 1, succeeded := true }, #[])
  | .toymakersTrapGuess =>
    if !g.stillInGame ctx.controller then
      (g, some { succeeded := false }, #[])
    else
      let alreadyChosen : Array String :=
        match ctx.sourceId.bind g.findObject? with
        | some src => src.status.chosenNames
        | none => #[]
      let avail : Array Nat := (#[1, 2, 3, 4, 5]).filter fun n => !alreadyChosen.contains (toString n)
      if avail.isEmpty then
        -- All 5 numbers already chosen ("If you do" fails -> nothing else happens, ruling 13468).
        (g.logMsg "No unchosen numbers remain for The Toymaker's Trap", some { succeeded := false }, #[])
      else
        let opps := (g.livingOpponents ctx.controller).map (·.id)
        (g.beginResolutionChoice ctx.controller
          (.chooseOption (.toymakerChooseNumber ctx.sourceId avail opps cause))
          s!"{g.playerName ctx.controller} secretly chooses an unused number (1-5) for The Toymaker's Trap",
         none, #[])
  | .exileHandWithMvSuspend whoExpr cardPred _optional =>
    let ps := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
    let (g1, movedIds) := ps.foldl (fun (acc, ids) p =>
      match acc.findPlayer? p with
      | none => (acc, ids)
      | some pl =>
        let cands := pl.hand.filterMap fun cid =>
          (acc.findObject? cid).filter fun o =>
            isDiscardableCard o && EvalExpr.evalObjectPred acc env (.live o) cardPred
        match cands[0]? with
        | none => (acc, ids)
        | some card =>
          let mv := acc.objectManaValue card
          let ctrs : CounterBag := if mv > 0 then #[(.time, mv)] else #[]
          let (acc1, newId) := acc.move card.id Zone.exile none
            (verb := some .exile) (actor := some p) (extraEntersWith := ctrs) (cause := some cause)
          let acc2 :=
            match acc1.findObject? newId with
            | some moved =>
              if moved.zone == Zone.exile &&
                  !(acc1.evalLayer6Fast moved).kw.any (fun | .suspend _ _ => true | _ => false) then
                acc1.createEffect
                  (.layered (.objects #[newId])
                    (.abilities { keywords := #[.suspend 0 {}] } .none)
                    (.whileInZone newId .exile))
                  (cause := some cause)
              else acc1
            | none => acc1
          let acc3 := acc2.logMsg s!"{acc2.playerName p} exiles {acc.name card} with {mv} time counter(s) and suspend"
          (acc3, ids.push newId)) (g, #[])
    (g1, some { objects := movedIds, movedCount := movedIds.size, succeeded := !movedIds.isEmpty }, #[])
  | .eachPlayerMayDrawNoAttackNextTurn =>
    let order := g.apnapOrder.filter g.stillInGame
    let (g1, drewPlayers) := order.foldl (fun (acc, ps) p =>
      let hasLib := (acc.findPlayer? p).any (fun pl => !pl.library.isEmpty)
      if !hasLib || acc.playerCantDrawCards p then (acc, ps)
      else
        let acc1 := acc.draw p 1 (cause := some cause)
        let acc2 :=
          if acc1.isLivingOpponentOf ctx.controller p then
            (acc1.createEffect
              (.playerRule p (.cantAttackPlayerAndPermanents ctx.controller) (.untilEndOfNextTurnOf p))
              (cause := some cause)).logMsg
              s!"{acc1.playerName p} can't attack {acc1.playerName ctx.controller} or permanents they control during their next turn"
          else acc1
        (acc2, ps.push p)) (g, #[])
    (g1, some { players := drewPlayers, succeeded := !drewPlayers.isEmpty }, #[])
  | .secretVoteCount optA optB =>
    let n := g.players.size
    let baseVoters : Array PlayerId :=
      (List.range n).toArray.filterMap fun offset =>
        let q : PlayerId := ⟨(ctx.controller.idx + offset) % n⟩
        if g.stillInGame q then some q else none
    let voters : Array (PlayerId × Bool) := g.expandVoterQueue baseVoters true
    if voters.isEmpty then
      (g, some { players := #[], optACount := 0, optBCount := 0, succeeded := false }, #[])
    else
      (g, none, #[.councilsDilemmaVote ⟨0⟩ optA optB .noop .noop none voters #[] #[] none false true false true false true])
  | .chaosEnsues =>
    let g1 := (g.record (GameEvent.chaosEnsued g.turnNumber ctx.controller (cause := cause)))
      |>.logMsg s!"Chaos ensues! (CR 311.7)"
    (g1, some { players := #[ctx.controller], succeeded := true }, #[])
  | .chooseNamedAnchor whoExpr options swapExisting =>
    let ps := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
    if swapExisting then
      let g1 := ps.foldl (fun acc p =>
        match (acc.findPlayer? p).bind (·.lastChosenAnchor) with
        | some cur =>
          if options.contains cur then
            match options.find? (· != cur) with
            | some nm =>
              (acc.change (.player p (.lastChosenAnchor (some nm)))).logMsg
                s!"{acc.playerName p} chooses {nm}"
            | none => acc
          else acc
        | none => acc) g
      (g1, some { players := ps, succeeded := !ps.isEmpty }, #[])
    else
      let ordered := g.apnapOrder.filter fun p => ps.contains p
      let (g1, out?) := g.stepChooseNamedAnchor options ordered cause
      (g1, out?, #[])
  | .eachPlayerCopiesLeftCreature grantMenace =>
    let order := g.apnapOrder.filter g.stillInGame
    let (g1, out?) := g.stepChooseLeftCreatureToCopy grantMenace order #[] cause
    (g1, out?, #[])
  | .humanTimeLordMetaCrisis =>
    let order := g.apnapOrder.filter g.stillInGame
    let (g1, out?) := g.stepMetaCrisisChooseFirst order #[] cause
    (g1, out?, #[])
  | .revealHandChooseAndGraveyardExile whoExpr handPred gyPred =>
    let victims := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
    match victims[0]? with
    | none => (g, some { succeeded := false }, #[])
    | some victim =>
      let g := g.revealHand victim
      let handCands :=
        (g.discardableHandIds victim).filterMap fun id =>
          (g.findObject? id).filter fun o => EvalExpr.evalObjectPred g env (.live o) handPred
      let gyCands :=
        (((g.findPlayer? victim).map (·.graveyard)).getD #[]).filterMap fun id =>
          (g.findObject? id).filter fun o =>
            isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) gyPred
      if !handCands.isEmpty && g.stillInGame ctx.controller then
        let g1 := g.beginResolutionChoice ctx.controller
          (.chooseObjects {
            candidates := handCands.map (·.id)
            prompt := s!"choose a matching card from {g.playerName victim}'s hand to exile"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .resumeInterp
          })
          s!"{g.playerName ctx.controller} chooses a card from {g.playerName victim}'s hand"
        (g1, none, #[.onObjectsChoice (.dreamsHandThenGyExile victim gyPred cause)])
      else if !gyCands.isEmpty && g.stillInGame ctx.controller then
        let g1 := g.beginResolutionChoice ctx.controller
          (.chooseObjects {
            candidates := gyCands.map (·.id)
            prompt := s!"choose a matching card from {g.playerName victim}'s graveyard to exile"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .resumeInterp
            liveZone? := some .graveyard
          })
          s!"{g.playerName ctx.controller} chooses a card from {g.playerName victim}'s graveyard"
        (g1, none, #[.onObjectsChoice (.dreamsGyExile #[] cause)])
      else
        (g, some { succeeded := false }, #[])
  | .twoFaceDownPilesTurnOneUp pileSize chooserExpr chosenDest otherDest =>
    if !g.stillInGame ctx.controller then (g, none, #[])
    else
      let exilePile (g : Game) (n : Nat) : Game × Array ObjectId := Id.run do
        let topIds : Array ObjectId :=
          match g.findPlayer? ctx.controller with
          | some pl =>
            let takeN := min n pl.library.size
            (pl.library.extract (pl.library.size - takeN) pl.library.size).reverse
          | none => #[]
        if topIds.isEmpty then return (g, #[])
        let mut g := g
        let mut exiledIds : Array ObjectId := #[]
        for oid in topIds do
          if (g.findObject? oid).isSome then
            let (g', newId) := g.move oid .exile none (verb := some .exile)
              (actor := some ctx.controller) (faceDown? := some true) (cause := some cause)
            g := g'
            if (g.findObject? newId).any (·.zone == .exile) then
              exiledIds := exiledIds.push newId
        return (g, exiledIds)
      let (g1, (pileA, pileB)) :=
        g.withBatchReturn (some cause) fun g =>
          let (gA, pA) := exilePile g pileSize
          let (gB, pB) := exilePile gA pileSize
          (gB, (pA, pB))
      let g1 := g1.logMsg s!"{g1.playerName ctx.controller} exiles {pileA.size} card(s) face down into Pile 1 and {pileB.size} card(s) face down into Pile 2"
      if pileA.isEmpty && pileB.isEmpty then
        (g1, some { succeeded := false }, #[])
      else
        let g1 := g1.record (GameEvent.lookedAt g1.turnNumber ctx.controller (pileA ++ pileB) (cause := some cause))
        let fmtSelfPile (xs : Array ObjectId) : String :=
          if xs.isEmpty then "(empty)"
          else String.intercalate ", " (xs.filterMap fun id => (g1.findObject? id).map (·.printed.name)).toList
        let pADesc := fmtSelfPile pileA
        let pBDesc := fmtSelfPile pileB
        let hiddenPrompt :=
          s!"turn a face-down pile face up: Pile 1 ({pileA.size} card(s)) or Pile 2 ({pileB.size} card(s))"
        let g2 := g1.beginResolutionChoice ctx.controller
          (.chooseBool
            s!"turn a pile face up: Pile 1 [{pADesc}] (accept) or Pile 2 [{pBDesc}] (decline)"
            (defaultAns := if pileA.size ≥ pileB.size then .accept else .decline)
            (guard := { subjectPlayer? := some ctx.controller, hiddenPrompt? := some hiddenPrompt }))
          s!"{g1.playerName ctx.controller} chooses a face-down pile to turn face up"
        (g2, none, #[.ext (.hostileNegotiationsTurnUp pileA pileB chooserExpr chosenDest otherDest cause none)])
  | .eachRevealCountPutRest countPred putPred restDest =>
    let pids := g.apnapOrder.filter g.stillInGame
    let counts : Array (PlayerId × Nat) := pids.map fun p =>
      let pEnv : EvalEnv := { env with controller := p }
      let n := ((g.permanentsOf p).filter fun o => EvalExpr.evalObjectPred g pEnv (.live o) countPred).size
      (p, n)
    let (g1, toPut, toRest) := Id.run do
      let mut g := g
      let mut putPairs : Array (PlayerId × ObjectId) := #[]
      let mut restPairs : Array (PlayerId × ObjectId) := #[]
      for (p, n) in counts do
        if n > 0 then
          let topIds : Array ObjectId :=
            match g.findPlayer? p with
            | some pl =>
              let takeN := min n pl.library.size
              (pl.library.extract (pl.library.size - takeN) pl.library.size).reverse
            | none => #[]
          if !topIds.isEmpty then
            g := g.record (GameEvent.revealed g.turnNumber p topIds (cause := some cause))
            let pEnv : EvalEnv := { env with controller := p }
            for oid in topIds do
              if let some o := g.findObject? oid then
                g := g.logMsg s!"{g.playerName p} reveals {g.name o}"
                if EvalExpr.evalObjectPred g pEnv (.live o) putPred then
                  putPairs := putPairs.push (p, oid)
                else
                  restPairs := restPairs.push (p, oid)
      return (g, putPairs, restPairs)
    if toPut.isEmpty then
      let g2 :=
        if toRest.isEmpty then g1
        else g1.withBatch (some cause) fun g =>
          toRest.foldl (fun g (p, oid) =>
            match g.findObject? oid with
            | none => g
            | some o =>
              let nm := g.name o
              let dstZ : Zone :=
                match restDest with
                | .graveyard => .graveyard o.owner
                | .exile => .exile
                | .hand _ => .hand o.owner
                | .library _ _ _ _ => .library o.owner
                | .command => .command
                | .battlefield _ => .battlefield
              let (g', _) := g.move oid dstZ none (actor := some p) (cause := some cause)
              g'.logMsg s!"{g'.playerName p} puts {nm} into {dstZ}") g
      (g2, some { succeeded := !toRest.isEmpty }, #[])
    else
      let preBf := g1.battlefield
      let coIds := toPut.map Prod.snd
      let g2 := g1.withBatch (some cause) fun g =>
        toPut.foldl (fun g (p, oid) =>
          match g.findObject? oid with
          | none => g
          | some o =>
            let nm := g.name o
            let (g', _) := g.move oid .battlefield (some p)
              (actor := some p) (preBattlefield := some preBf)
              (coEnteringIds := coIds) (cause := some cause)
            g'.logMsg s!"{g'.playerName p} puts {nm} onto the battlefield") g
      (g2, none, #[.ext (.overTheTopRest toRest restDest cause)])
  | .giveCounters .. | .removeCounters .. | .doubleCounters .. | .secretNumberBid ..
  | .flipCoin .. | .flipCoinForEach .. | .rollDie .. | .emptyManaPool .. | .clash .. =>
    execPlayerCountersAndMisc g env ctx op cause

/-- Tier-A contract for `execPlayer` on `.giveCounters whoExpr kind (.const (Int.ofNat n))`
(e.g. CR 702.70a Poisonous / CR 616.1): when `n = 0`, returns `(g, none, #[])` with zero events
emitted; when `n > 0`, evaluates `whoExpr`, filters to living players (`stillInGame`), resolves
CR 614.1a / 616.1 player-counter replacement effects (`resolvePlayerCounterReplacements`)
threading consumed preferences across recipients, pauses for `Pending.chooseReplacement` when an
interactive non-commuting tie opens, and otherwise consumes applied orders, installs any
once-per-turn cap lockout, records `GameEvent.playerCounters g.turnNumber p kind (.put effN)` for
each recipient with `effN > 0`, and returns the `StepOutcome` summary with no continuation frames. -/
theorem execPlayer_giveCounters_const (g : Game) (ctx : InterpCtx)
    (whoExpr : PlayerExpr) (kind : CounterKind) (n : Nat) :
    execPlayer g ctx (.giveCounters whoExpr kind (.const (Int.ofNat n))) =
      if n == 0 then (g, none, #[])
      else
        let env := interpEnv g ctx
        let cause := interpCause g ctx
        let ps := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
        let suppress := g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
        let (needChoice?, _, resolved) :=
          ps.foldl (fun (acc : Option (PlayerId × Array ReplacementId) × Array ReplacementId ×
              Array (PlayerId × Nat × Array ReplacementId × Bool)) p =>
            let (ch?, remOrder, out) := acc
            if ch?.isSome then acc
            else
              let (effN, applied, c?, capApplied) :=
                g.resolvePlayerCounterReplacements p kind n (some ctx.controller) cause (order := remOrder)
              match c? with
              | some ch =>
                if !suppress then (some ch, remOrder, out)
                else
                  let (sEffN, sApplied, sCapApplied) :=
                    g.resolvePlayerCounterReplacementsSuppressed p kind n (some ctx.controller) cause (order := remOrder)
                  (none, filterConsumedReplacementOrder remOrder sApplied,
                    out.push (p, sEffN, sApplied, sCapApplied))
              | none =>
                (none, filterConsumedReplacementOrder remOrder applied,
                  out.push (p, effN, applied, capApplied)))
            (none, g.replacementOrder, #[])
        match needChoice? with
        | some (chooser, choices) =>
          let g1 := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
          let g1 := g1.change (.pending (.chooseReplacement chooser choices))
          (g1, none, #[.seqRest #[.player (.giveCounters whoExpr kind (.const (Int.ofNat n)))]])
        | none =>
          let (g', totalPut) := resolved.foldl (fun (acc : Game × Nat) (p, effN, applied, capApplied) =>
            let (g, tot) := acc
            let g := g.consumeReplacementOrder applied
            let g := if capApplied then g.applyPlayerCounterCapEffect p kind cause else g
            if effN == 0 then (g, tot)
            else
              let g' := (g.record (GameEvent.playerCounters g.turnNumber p kind (.put effN)
                (byPlayer := some ctx.controller) (cause := cause)))
                |>.logMsg s!"{g.playerName p} gets {kind.countersPhrase effN}"
              (g', tot + effN)) (g, 0)
          (g', some { players := ps, countersChanged := Int.ofNat totalPut,
                      succeeded := totalPut > 0 }, #[]) := by
  unfold execPlayer execPlayerCountersAndMisc
  have hev : (EvalExpr.evalValue g (g.interpEnv ctx) (.const (Int.ofNat n))).toNat = n := rfl
  simp only [hev]

/-- Tier-A contract for `execPlayer` on `.emptyManaPool whoExpr transferTo?` (CR 106.4 /
CR 106.13): evaluates `whoExpr` (filtered to living players in APNAP order) and optional
`transferTo?`, invokes `Game.loseAndTransferUnspentMana`, and returns the `StepOutcome`
summary with no continuation frames. -/
theorem execPlayer_emptyManaPool (g : Game) (ctx : InterpCtx)
    (whoExpr : PlayerExpr) (transferTo? : Option PlayerExpr) :
    execPlayer g ctx (.emptyManaPool whoExpr transferTo?) =
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let livingFrom := apnapLivingPlayers g (EvalExpr.evalPlayer g env whoExpr)
      let toRaw :=
        match transferTo? with
        | some toExpr => EvalExpr.evalPlayer g env toExpr
        | none => #[]
      let (g1, _) := g.loseAndTransferUnspentMana livingFrom toRaw cause
      (g1, some { players := livingFrom, succeeded := !livingFrom.isEmpty }, #[]) := by
  unfold execPlayer execPlayerCountersAndMisc
  rfl

end Game
end Mtg.Engine
