import Mtg.Engine.Game.State.Core
import Mtg.Engine.Game.State.Changes

/-!
# Permanent & Continuous-Effect Reducers (`Game.State.PermanentReducers`)

Pure state-transition appliers for `ContinuousEffectEvent` and
`PermanentEvent`, compiling in parallel with `State.PlayerReducers`,
`State.ZoneReducers`, and `State.Queries`.
-/

namespace Mtg.Engine
namespace Game

/-- Apply one `ContinuousEffectEvent` in isolation (CR 611). -/
def applyContinuousEffectEvent (g : Game) (e : ContinuousEffectEvent) : Game :=
  match e with
  | .created effectId spec =>
    { g with
      nextEffectId := max g.nextEffectId (effectId.raw + 1)
      activeEffects := g.activeEffects.push (effectId, spec) }
  | .expired effectId _ =>
    match g.activeEffects.findIdx? (·.1 == effectId) with
    | none => g
    | some idx =>
      { g with
        nextEffectId := max g.nextEffectId (effectId.raw + 1)
        activeEffects := g.activeEffects.eraseIdx! idx }

@[noinline] private def applyPermanentTapPhaseEvent (g : Game) (e : PermanentEvent) : Game :=
  let findEventIdx? (object : EventObject) : Option Nat :=
    object.id.bind g.findObjectIdx?
  match e with
  | .tapped object _ =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let s := { o.status with tapped := true }
      g.setObjectAt i { o with status := s }
    | none => g
  | .untapped object =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let s := { o.status with tapped := false }
      g.setObjectAt i { o with status := s }
    | none => g
  | .phasedOut object indirectly =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let pw := if indirectly then o.attachedTo else none
      g.setObjectAt i { o with status := { o.status with phasedOut := true, phasedWith := pw } }
    | none => g
  | .phasedIn object _ =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status := { o.status with
          phasedOut := false
          phasedWith := none
          phasedOutController := none
          phasedOutEventIdx := none } }
    | none => g
  | _ => g

@[noinline] private def applyPermanentFaceExertEvent (g : Game) (e : PermanentEvent) : Game :=
  let findEventIdx? (object : EventObject) : Option Nat :=
    object.id.bind g.findObjectIdx?
  match e with
  | .transformed object nowBackFace =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let printed :=
        if o.status.transformed != nowBackFace then
          match o.printed.otherFace with
          | some face =>
            let keepToken := o.printed.isToken
            { face with
              isToken := keepToken
              otherFace := some { o.printed with isToken := keepToken, otherFace := none } }
          | none => o.printed
        else o.printed
      g.setObjectAt i { o with printed, status := { o.status with transformed := nowBackFace } }
    | none => g
  | .turnedFaceUp object =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status := { o.status with faceDown := false, manifested := false } }
    | none => g
  | .turnedFaceDown object =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status := { o.status with faceDown := true } }
    | none => g
  | .notedManaType object mana =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status := { o.status with notedManaType := some mana } }
    | none => g
  | .exerted object actor =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let ex :=
        if o.status.exertedUntilNextUntapOf.contains actor then o.status.exertedUntilNextUntapOf
        else o.status.exertedUntilNextUntapOf.push actor
      g.setObjectAt i { o with status := { o.status with exertedUntilNextUntapOf := ex } }
    | none => g
  | .exertCleared object player =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let ex := o.status.exertedUntilNextUntapOf.filter (· != player)
      g.setObjectAt i { o with status := { o.status with exertedUntilNextUntapOf := ex } }
    | none => g
  | _ => g

@[noinline] private def applyPermanentCounterEvent (g : Game) (target : CounterTarget)
    (kind : CounterKind) (delta : CounterDelta) (evIdx? : Option Nat) : Game :=
  match target, kind, delta with
  | .player p, .poison, .removed n =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      -- CR 810.10b: remove from `p` first, spilling any remainder across teammates.
      let takeSelf := Nat.min pl.poison n
      let players0 := g.players.set! p.idx (pl.setCounter .poison (pl.poison - takeSelf))
      let rem0 := n - takeSelf
      if rem0 == 0 then { g with players := players0 }
      else
        let (playersFinal, _) :=
          (g.teamMembers p).foldl (fun (pls, rem) q =>
            if rem == 0 || q == p then (pls, rem)
            else if hq : q.idx < pls.size then
              let mq := pls[q.idx]
              let takeMate := Nat.min mq.poison rem
              (pls.set! q.idx (mq.setCounter .poison (mq.poison - takeMate)), rem - takeMate)
            else (pls, rem)) (players0, rem0)
        { g with players := playersFinal }
    else g
  | .player p, kind, delta =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      let cur := pl.counterCount kind
      let next :=
        match delta with
        | .put n => cur + n
        | .removed n => cur - n
      { g with players := g.players.set! p.idx (pl.setCounter kind next) }
    else g
  | .object object, kind, delta =>
    match object.id.bind g.findObjectIdx? with
    | some i =>
      let o := g.objects[i]!
      let st' := o.status.applyCounterDelta kind delta
      let o' := { o with status := st' }
      let o'' :=
        match delta, evIdx? with
        | .put n, some idx =>
          if n > 0 then o'.setCounterEventIdx kind idx else o'
        | .removed _, _ =>
          if st'.counterCount kind == 0 then o'.eraseCounterEventIdx kind else o'
        | _, _ => o'
      g.setObjectAt i o''
    | none => g

@[noinline] private def applyPermanentAttachEvent (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat) : Game :=
  let findEventIdx? (object : EventObject) : Option Nat :=
    object.id.bind g.findObjectIdx?
  match e with
  | .attached attachment host _ =>
    match findEventIdx? attachment with
    | some i =>
      let o := g.objects[i]!
      let ts := g.timestamp + 1
      { g.setObjectAt i { o with
          attachedTo := some host
          attachedToPlayer := none
          timestamp := ts
          attachedEventIdx := evIdx?.map (host, ·) } with
        timestamp := ts }
    | none => g
  | .unattached attachment _ =>
    match findEventIdx? attachment with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with attachedTo := none, attachedEventIdx := none }
    | none => g
  | .attachedToPlayer attachment pl _ _ =>
    match findEventIdx? attachment with
    | some i =>
      let o := g.objects[i]!
      let ts := g.timestamp + 1
      { g.setObjectAt i { o with
          attachedTo := none
          attachedToPlayer := some pl
          timestamp := ts
          attachedEventIdx := none } with
        timestamp := ts }
    | none => g
  | .unattachedFromPlayer attachment _ =>
    match findEventIdx? attachment with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with attachedToPlayer := none }
    | none => g
  | _ => g

@[noinline] private def applyPermanentDesignationEvent (g : Game) (object : EventObject)
    (d : PermanentDesignation) (gained : Bool) : Game :=
  match object.id.bind g.findObjectIdx? with
  | some i =>
    let o := g.objects[i]!
    let (g, o') : Game × GameObject :=
      match d with
      | .ringBearer =>
        let clearAll (g : Game) : Game :=
          { g with players := g.players.map fun (pl : Player) =>
              if pl.ringBearerId == some o.id then { pl with ringBearerId := none } else pl }
        let g :=
          match object.controller.orElse (fun _ => o.controller) with
          | some c =>
            if gained then
              g.modifyPlayer c (fun pl => { pl with ringBearerId := some o.id })
            else clearAll g
          | none =>
            if gained then g else clearAll g
        (g, o)
      | .goaded byPlayer untilNextTurn =>
        let (goadedBy, goadedUntilNextTurnOf) :=
          if gained then
            let byNow :=
              if o.status.goadedBy.contains byPlayer then o.status.goadedBy
              else o.status.goadedBy.push byPlayer
            let untilNow :=
              if !untilNextTurn then
                o.status.goadedUntilNextTurnOf.filter (· != byPlayer)
              else if !o.status.goadedBy.contains byPlayer ||
                  o.status.goadedUntilNextTurnOf.contains byPlayer then
                if o.status.goadedUntilNextTurnOf.contains byPlayer then
                  o.status.goadedUntilNextTurnOf
                else
                  o.status.goadedUntilNextTurnOf.push byPlayer
              else
                o.status.goadedUntilNextTurnOf
            (byNow, untilNow)
          else
            let untilNow := o.status.goadedUntilNextTurnOf.filter (· != byPlayer)
            let byNow :=
              if !untilNextTurn || o.status.goadedUntilNextTurnOf.contains byPlayer then
                o.status.goadedBy.filter (· != byPlayer)
              else
                o.status.goadedBy
            (byNow, untilNow)
        (g, { o with status := { o.status with goadedBy, goadedUntilNextTurnOf } })
      | .prepared => (g, { o with status := { o.status with prepared := gained } })
      | .harnessed => (g, { o with status := { o.status with harnessed := gained } })
      | .saddled => (g, { o with status := { o.status with saddled := gained } })
      | .solved => (g, { o with status := { o.status with solved := gained } })
    g.setObjectAt i o'
  | none =>
    match d, gained, object.id with
    | .ringBearer, false, some oid =>
      { g with players := g.players.map fun (pl : Player) =>
          if pl.ringBearerId == some oid then { pl with ringBearerId := none } else pl }
    | _, _, _ => g

/-- Apply one `PermanentEvent` in isolation (CR 110.5, 122, 701.3, 701.26). -/
def applyPermanentEvent (g : Game) (e : PermanentEvent) (evIdx? : Option Nat := none) : Game :=
  match e with
  | .tapped .. | .untapped .. | .phasedOut .. | .phasedIn .. =>
    applyPermanentTapPhaseEvent g e
  | .transformed .. | .turnedFaceUp .. | .turnedFaceDown .. | .notedManaType ..
  | .exerted .. | .exertCleared .. =>
    applyPermanentFaceExertEvent g e
  | .counters target kind delta _ =>
    applyPermanentCounterEvent g target kind delta evIdx?
  | .attached .. | .unattached .. | .attachedToPlayer .. | .unattachedFromPlayer .. =>
    applyPermanentAttachEvent g e evIdx?
  | .designation object d gained =>
    applyPermanentDesignationEvent g object d gained

end Game
end Mtg.Engine
