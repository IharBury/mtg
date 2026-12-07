import Mtg.Engine.Game.TriggerMatch.Tasks

/-!
# Deterministic Event-Log Replay (`Game.TriggerMatch.Replay`)

`replayEvent` and `replayEvents` reconstructing `Game` deterministically from
its recorded `GameEvent` log, compiling in parallel with `TriggerMatch.Patterns`.
-/

namespace Mtg.Engine
namespace Game

def replayEventCore (g : Game) (e : GameEvent) : Game :=
  let evIdx := g.events.size
  let g := g.pushEvent e
  let g := g.applyChange e.change (some evIdx)
  match e with
  | .engine .. => g
  | .rules _ r cause batch =>
    let batchBump :=
      match batch with
      | some b => b.raw + 1
      | none => 0
    let extraBatch :=
      match r with
      | .triggerQueue (.triggered _ _ _ origin) => origin.raw + 1
      | _ => 0
    let nextBatch := max g.nextBatchId (max batchBump extraBatch)
    let nextEff :=
      match cause.oneShotEffectId? with
      | some eid => max g.nextEffectId (eid.raw + 1)
      | none => g.nextEffectId
    let curBatch :=
      match g.currentBatch with
      | some (bid, prevCause?) =>
        if batch == some bid then
          let (_, _, nextBatchCause?) := g.resolveCauseInBatch prevCause? cause
          some (bid, nextBatchCause?)
        else some (bid, prevCause?)
      | none => none
    { g with
      nextBatchId := nextBatch
      nextEffectId := nextEff
      currentBatch := curBatch }

/-- Replay a single recorded `GameEvent` envelope onto `g` without minting new
object/effect/batch ids or re-evaluating `closeBatch` triggers (CR 603.2). -/
def replayEvent (g : Game) (e : GameEvent) : Game :=
  let g :=
    match e with
    | .engine _ (.pauseBatch _ _ (some sIdx) none) _ =>
      if g.openBatch.startIdx? == some sIdx || sIdx == g.events.size then g
      else if sIdx < g.events.size then
        let preG := (g.events.extract 0 sIdx).foldl Game.replayEventCore {}
        { g with openBatch := preG.captureOpenBatchSnapshot }
      else g
    | _ => g
  g.replayEventCore e

/-- Deterministically reconstruct a `Game` from its recorded `GameEvent` stream,
starting from `init` (`({} : Game)` by default, matching `Start.startWithRng`). -/
def replayEvents (es : Array GameEvent) (init : Game := {}) : Game :=
  let neededStartIdxs : Array Nat :=
    es.foldl (fun acc ev =>
      match ev with
      | .engine _ (.pauseBatch _ _ (some sIdx) none) _ =>
        if acc.contains sIdx then acc else acc.push sIdx
      | _ => acc) #[]
  if neededStartIdxs.isEmpty then
    es.foldl Game.replayEventCore init
  else
    let initSnaps : Array (Nat × OpenBatchSnapshot) :=
      match init.openBatch.startIdx? with
      | some sIdx =>
        if neededStartIdxs.contains sIdx then #[(sIdx, init.openBatch)] else #[]
      | none => #[]
    (es.foldl (fun (cur, snaps) e =>
      let curIdx := cur.events.size
      let snaps :=
        if neededStartIdxs.contains curIdx && !snaps.any (·.1 == curIdx) then
          snaps.push (curIdx, cur.captureOpenBatchSnapshot)
        else snaps
      let cur' :=
        match e with
        | .engine _ (.pauseBatch _ _ (some sIdx) none) _ =>
          match snaps.find? (·.1 == sIdx) with
          | some (_, snap) => ({ cur with openBatch := snap }).replayEventCore e
          | none => cur.replayEvent e
        | _ => cur.replayEventCore e
      (cur', snaps)) (init, initSnaps)).1

end Game
end Mtg.Engine
