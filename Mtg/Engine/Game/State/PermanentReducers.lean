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
    match h : g.activeEffects.findIdx? (·.1 == effectId) with
    | none => g
    | some idx =>
      { g with
        nextEffectId := max g.nextEffectId (effectId.raw + 1)
        activeEffects := g.activeEffects.eraseIdx idx (Array.findIdx?_eq_some_iff_getElem.mp h).1 }

@[noinline] def findEventObjectIdx? (g : Game) (id? : Option ObjectId) : Option Nat :=
  id?.bind g.findObjectIdx?

private theorem findEventObjectIdx?_lt (g : Game) (id? : Option ObjectId) (i : Nat)
    (h : findEventObjectIdx? g id? = some i) : i < g.objects.size :=
  g.option_bind_findObjectIdx?_lt id? i h

@[noinline] def applyPermanentTapPhaseEvent (g : Game) (e : PermanentEvent) : Game :=
  match e with
  | .tapped object _ _ =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      let s := { o.status with tapped := true }
      g.setObjectAt i { o with status := s } hi rfl rfl
    | none => g
  | .untapped object =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      let s := { o.status with tapped := false }
      g.setObjectAt i { o with status := s } hi rfl rfl
    | none => g
  | .phasedOut object indirectly =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      let pw := if indirectly then o.attachedTo else none
      g.setObjectAt i { o with status := { o.status with phasedOut := true, phasedWith := pw } } hi rfl rfl
    | none => g
  | .phasedIn object indirectly =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      -- CR 702.26d, i, j & CR 702.103g: an Aura, Equipment, or Fortification that phased out
      -- directly phases in attached to the object/player it was attached to iff that object is
      -- still in the same zone (`.battlefield`, including while phased out per CR 702.26d) or
      -- that player is still in the game; otherwise it phases in unattached without attach/unattach
      -- triggers, and a bestowed Aura phasing in unattached ceases to be bestowed (CR 702.103g).
      -- If the host is still on `.battlefield` but phased out, the attachment phases in attached
      -- and CR 704.5m / 704.5n / 702.103f state-based actions apply afterward (CR 702.26i).
      let keepObjAtt :=
        indirectly ||
          match o.attachedTo with
          | none => false
          | some hostId =>
            match g.findObject? hostId with
            | some host => host.zone == .battlefield
            | none => false
      let keepPlayerAtt :=
        indirectly ||
          match o.attachedToPlayer with
          | none => false
          | some pid => g.stillInGame pid
      let attachedTo' := if keepObjAtt then o.attachedTo else none
      let attachedEventIdx' := if keepObjAtt then o.attachedEventIdx else none
      let attachedToPlayer' := if keepPlayerAtt then o.attachedToPlayer else none
      let bestowed' :=
        if o.status.bestowed && attachedTo'.isNone && attachedToPlayer'.isNone then false
        else o.status.bestowed
      g.setObjectAt i { o with
        attachedTo := attachedTo'
        attachedEventIdx := attachedEventIdx'
        attachedToPlayer := attachedToPlayer'
        status := { o.status with
          phasedOut := false
          phasedWith := none
          phasedOutController := none
          phasedOutEventIdx := none
          phasedOutUntilSourceLeaves := none
          phasedOutUntilPlaneswalk := false
          phasedOutPermanently := false
          bestowed := bestowed' } } hi rfl rfl
    | none => g
  | _ => g

@[noinline] def applyPermanentFaceEvent (g : Game) (e : PermanentEvent) : Game :=
  match e with
  | .transformed object nowBackFace =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      let didFlip := o.status.transformed != nowBackFace
      let printed :=
        if didFlip then
          match o.printed.otherFace with
          | some face =>
            let keepToken := o.printed.isToken
            let keepModal := o.printed.isModalDfc
            { face with
              isToken := keepToken
              isModalDfc := keepModal
              otherFace := some { o.printed with isToken := keepToken, isModalDfc := keepModal, otherFace := none } }
          | none => o.printed
        else o.printed
      let newTc := if didFlip then o.transformCount + 1 else o.transformCount
      g.setObjectAt i { o with printed, transformCount := newTc, status := { o.status with transformed := nowBackFace } } hi rfl rfl
    | none => g
  | .turnedFaceUp object _ =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      -- CR 731.2f: Turning a face-down merged permanent face up turns each face-down
      -- component that represents it face up.
      let mergedUnder' :=
        if o.mergedUnder.any (·.faceDown) then
          o.mergedUnder.map fun c => { c with faceDown := false }
        else o.mergedUnder
      g.setObjectAt i { o with
        mergedUnder := mergedUnder'
        status := { o.status with faceDown := false, manifested := false, faceDownForest := false, faceDownCyberman := false, faceDownWard := false } } hi rfl rfl
    | none => g
  | .turnedFaceDown object =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      -- CR 731.2f: Turning a merged permanent face down turns each face-up component
      -- that represents it face down.
      let mergedUnder' :=
        if o.mergedUnder.any (!·.faceDown) then
          o.mergedUnder.map fun c => { c with faceDown := true }
        else o.mergedUnder
      g.setObjectAt i { o with
        mergedUnder := mergedUnder'
        status := { o.status with
          faceDown := true
          manifested := false
          faceDownForest := false
          faceDownCyberman := false
          faceDownWard := false
          transformed := false } } hi rfl rfl
    | none => g
  | .notedManaType object mana =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      g.setObjectAt i { o with status := { o.status with notedManaType := some mana } } hi rfl rfl
    | none => g
  | .chosenCopyName object card =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      let chosen :=
        if o.status.chosenCopyNames.contains card then o.status.chosenCopyNames
        else o.status.chosenCopyNames.push card
      g.setObjectAt i { o with status := { o.status with chosenCopyNames := chosen } } hi rfl rfl
    | none => g
  | _ => g

@[noinline] def applyPermanentExertRegenEvent (g : Game) (e : PermanentEvent) : Game :=
  match e with
  | .exerted object actor =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      let ex :=
        if o.status.exertedUntilNextUntapOf.contains actor then o.status.exertedUntilNextUntapOf
        else o.status.exertedUntilNextUntapOf.push actor
      g.setObjectAt i { o with status := { o.status with exertedUntilNextUntapOf := ex } } hi rfl rfl
    | none => g
  | .exertCleared object player =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      let ex := o.status.exertedUntilNextUntapOf.filter (· != player)
      g.setObjectAt i { o with status := { o.status with exertedUntilNextUntapOf := ex } } hi rfl rfl
    | none => g
  | .regenerationShieldAdded object =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      g.setObjectAt i { o with status := { o.status with regenerationShields := o.status.regenerationShields + 1 } } hi rfl rfl
    | none => g
  | .regenerationShieldConsumed object =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      g.setObjectAt i { o with status := { o.status with regenerationShields := o.status.regenerationShields - 1 } } hi rfl rfl
    | none => g
  | .regenerationShieldsCleared objectIds =>
    objectIds.foldl (fun acc id =>
      match h : acc.findObjectIdx? id with
      | some i =>
        have hi : i < acc.objects.size := acc.findObjectIdx?_lt id i h
        let o := acc.objects[i]
        acc.setObjectAt i { o with status := { o.status with regenerationShields := 0 } } hi rfl rfl
      | none => acc) g
  | _ => g

@[noinline] def applyPermanentFaceExertEvent (g : Game) (e : PermanentEvent) : Game :=
  match e with
  | .transformed .. | .turnedFaceUp .. | .turnedFaceDown .. | .notedManaType .. | .chosenCopyName .. =>
    applyPermanentFaceEvent g e
  | .exerted .. | .exertCleared ..
  | .regenerationShieldAdded .. | .regenerationShieldConsumed .. | .regenerationShieldsCleared .. =>
    applyPermanentExertRegenEvent g e
  | _ => g

private theorem setCounterEventIdx_id (o : GameObject) (k : CounterKind) (idx : Nat) :
    (o.setCounterEventIdx k idx).id = o.id := by
  unfold GameObject.setCounterEventIdx; split <;> rfl

private theorem setCounterEventIdx_zone (o : GameObject) (k : CounterKind) (idx : Nat) :
    (o.setCounterEventIdx k idx).zone = o.zone := by
  unfold GameObject.setCounterEventIdx; split <;> rfl

private theorem eraseCounterEventIdx_id (o : GameObject) (k : CounterKind) :
    (o.eraseCounterEventIdx k).id = o.id := by
  unfold GameObject.eraseCounterEventIdx; split <;> rfl

private theorem eraseCounterEventIdx_zone (o : GameObject) (k : CounterKind) :
    (o.eraseCounterEventIdx k).zone = o.zone := by
  unfold GameObject.eraseCounterEventIdx; split <;> rfl

@[noinline] def applyPermanentCounterEvent (g : Game) (target : CounterTarget)
    (kind : CounterKind) (delta : CounterDelta) (evIdx? : Option Nat) : Game :=
  match target, kind, delta with
  | .player p, .poison, .removed n =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      -- CR 810.10b: remove from `p` first, spilling any remainder across teammates.
      let takeSelf := Nat.min pl.poison n
      let players0 := g.players.set p.idx (pl.setCounter .poison (pl.poison - takeSelf)) h
      let rem0 := n - takeSelf
      if rem0 == 0 then { g with players := players0 }
      else
        let (playersFinal, _) :=
          (g.teamMembers p).foldl (fun (pls, rem) q =>
            if rem == 0 || q == p then (pls, rem)
            else if hq : q.idx < pls.size then
              let mq := pls[q.idx]
              let takeMate := Nat.min mq.poison rem
              (pls.set q.idx (mq.setCounter .poison (mq.poison - takeMate)) hq, rem - takeMate)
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
      { g with players := g.players.set p.idx (pl.setCounter kind next) h }
    else g
  | .object object, kind, delta =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      let st' := o.status.applyCounterDelta kind delta
      let o' := { o with status := st' }
      let o'' : GameObject :=
        match delta, evIdx? with
        | .put n, some idx =>
          if n > 0 then o'.setCounterEventIdx kind idx else o'
        | .removed _, _ =>
          if st'.counterCount kind == 0 then o'.eraseCounterEventIdx kind else o'
        | _, _ => o'
      have hid : o.id = o''.id := by
        dsimp only [o'']
        split
        · split
          · exact (setCounterEventIdx_id o' kind _).symm
          · rfl
        · split
          · exact (eraseCounterEventIdx_id o' kind).symm
          · rfl
        · rfl
      have hzone : o.zone = o''.zone := by
        dsimp only [o'']
        split
        · split
          · exact (setCounterEventIdx_zone o' kind _).symm
          · rfl
        · split
          · exact (eraseCounterEventIdx_zone o' kind).symm
          · rfl
        · rfl
      g.setObjectAt i o'' hi hid hzone
    | none => g

@[noinline] def applyPermanentAttachEvent (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat) : Game :=
  match e with
  | .attached attachment host _ =>
    match h : findEventObjectIdx? g attachment.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g attachment.id i h
      let o := g.objects[i]
      let ts := g.timestamp + 1
      { g.setObjectAt i { o with
          attachedTo := some host
          attachedToPlayer := none
          timestamp := ts
          attachedEventIdx := evIdx?.map (host, ·) } hi rfl rfl with
        timestamp := ts }
    | none => g
  | .unattached attachment _ =>
    match h : findEventObjectIdx? g attachment.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g attachment.id i h
      let o := g.objects[i]
      let st := if o.status.bestowed then { o.status with bestowed := false } else o.status
      g.setObjectAt i { o with status := st, attachedTo := none, attachedEventIdx := none } hi rfl rfl
    | none => g
  | .attachedToPlayer attachment pl _ _ =>
    match h : findEventObjectIdx? g attachment.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g attachment.id i h
      let o := g.objects[i]
      let ts := g.timestamp + 1
      { g.setObjectAt i { o with
          attachedTo := none
          attachedToPlayer := some pl
          timestamp := ts
          attachedEventIdx := none } hi rfl rfl with
        timestamp := ts }
    | none => g
  | .unattachedFromPlayer attachment _ =>
    match h : findEventObjectIdx? g attachment.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g attachment.id i h
      let o := g.objects[i]
      g.setObjectAt i { o with attachedToPlayer := none } hi rfl rfl
    | none => g
  | _ => g

@[noinline] private def applyPermanentGoadedStatus (st : Status)
    (byPlayer : PlayerId) (untilNextTurn gained : Bool) : Status :=
  let (goadedBy, goadedUntilNextTurnOf) :=
    if gained then
      let byNow :=
        if st.goadedBy.contains byPlayer then st.goadedBy
        else st.goadedBy.push byPlayer
      let untilNow :=
        if !untilNextTurn then
          st.goadedUntilNextTurnOf.filter (· != byPlayer)
        else if !st.goadedBy.contains byPlayer ||
            st.goadedUntilNextTurnOf.contains byPlayer then
          if st.goadedUntilNextTurnOf.contains byPlayer then
            st.goadedUntilNextTurnOf
          else
            st.goadedUntilNextTurnOf.push byPlayer
        else
          st.goadedUntilNextTurnOf
      (byNow, untilNow)
    else
      let untilNow := st.goadedUntilNextTurnOf.filter (· != byPlayer)
      let byNow :=
        if !untilNextTurn || st.goadedUntilNextTurnOf.contains byPlayer then
          st.goadedBy.filter (· != byPlayer)
        else
          st.goadedBy
      (byNow, untilNow)
  { st with goadedBy, goadedUntilNextTurnOf }

@[noinline] private def applyPermanentStatusDesignation (st : Status)
    (d : PermanentDesignation) (gained : Bool) (evIdx? : Option Nat) : Status :=
  match d with
  | .goaded byPlayer untilNextTurn =>
    applyPermanentGoadedStatus st byPlayer untilNextTurn gained
  | .prepared => { st with prepared := gained }
  | .harnessed => { st with harnessed := gained }
  | .saddled => { st with saddled := gained }
  | .solved => { st with solved := gained }
  | .suspected =>
    let evIdx := if gained then evIdx?.orElse (fun _ => st.suspectedEventIdx) else none
    { st with suspected := gained, suspectedEventIdx := evIdx }
  | .monstrous x? =>
    { st with
      monstrous := gained
      monstrosityX := if gained then x?.orElse (fun _ => st.monstrosityX) else none }
  | .renowned => { st with renowned := gained }
  | .classLevel lvl => { st with classLevel := if gained then max st.classLevel lvl else 1 }
  | .echoUnpaid =>
    let evIdx := if gained then evIdx?.orElse (fun _ => st.echoControlEventIdx) else none
    { st with echoUnpaid := gained, echoControlEventIdx := evIdx }
  | .ringBearer => st

@[noinline] def applyPermanentDesignationEvent (g : Game) (object : EventObject)
    (d : PermanentDesignation) (gained : Bool) (evIdx? : Option Nat := none) : Game :=
  match h : findEventObjectIdx? g object.id with
  | some i =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
    let o := g.objects[i]
    match d with
    | .ringBearer =>
      let clearAll (g : Game) : Game :=
        { g with players := g.players.map fun (pl : Player) =>
            if pl.ringBearerId == some o.id then { pl with ringBearerId := none } else pl }
      match object.controller.orElse (fun _ => o.controller) with
      | some c =>
        if gained then
          g.modifyPlayer c (fun pl => { pl with ringBearerId := some o.id })
        else clearAll g
      | none =>
        if gained then g else clearAll g
    | _ =>
      g.setObjectAt i { o with status := applyPermanentStatusDesignation o.status d gained evIdx? } hi rfl rfl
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
  | .exerted .. | .exertCleared .. | .chosenCopyName ..
  | .regenerationShieldAdded .. | .regenerationShieldConsumed .. | .regenerationShieldsCleared .. =>
    applyPermanentFaceExertEvent g e
  | .connived .. | .explored .. | .exiledWhileActivating .. | .evolved .. | .trained .. | .mentored .. | .mutated .. | .exploited .. => g
  | .paired a b ctrl =>
    let g1 :=
      match h : g.findObjectIdx? a with
      | some i =>
        have hi : i < g.objects.size := g.findObjectIdx?_lt a i h
        let o := g.objects[i]
        g.setObjectAt i
          { o with status := { o.status with pairedWith := some b, pairedController := some ctrl } } hi rfl rfl
      | none => g
    match h : g1.findObjectIdx? b with
    | some i =>
      have hi : i < g1.objects.size := g1.findObjectIdx?_lt b i h
      let o := g1.objects[i]
      g1.setObjectAt i
        { o with status := { o.status with pairedWith := some a, pairedController := some ctrl } } hi rfl rfl
    | none => g1
  | .unpaired a b =>
    let g1 :=
      match h : g.findObjectIdx? a with
      | some i =>
        have hi : i < g.objects.size := g.findObjectIdx?_lt a i h
        let o := g.objects[i]
        if o.status.pairedWith == some b then
          g.setObjectAt i
            { o with status := { o.status with pairedWith := none, pairedController := none } } hi rfl rfl
        else g
      | none => g
    match h : g1.findObjectIdx? b with
    | some i =>
      have hi : i < g1.objects.size := g1.findObjectIdx?_lt b i h
      let o := g1.objects[i]
      if o.status.pairedWith == some a then
        g1.setObjectAt i
          { o with status := { o.status with pairedWith := none, pairedController := none } } hi rfl rfl
      else g1
    | none => g1
  | .protectorChanged battle prot? =>
    match h : findEventObjectIdx? g battle.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g battle.id i h
      let o := g.objects[i]
      g.setObjectAt i { o with status := { o.status with protector := prot? } } hi rfl rfl
    | none => g
  | .becamePlotted object _ =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      g.setObjectAt i { o with status := { o.status with plottedTurn := some g.turnNumber } } hi rfl rfl
    | none => g
  | .doorChanged object rightDoor unlocked _ _ =>
    match h : findEventObjectIdx? g object.id with
    | some i =>
      have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
      let o := g.objects[i]
      let st' :=
        if rightDoor then
          { o.status with
            rightDoorUnlocked := unlocked
            rightDoorUnlockedEventIdx := if unlocked then evIdx? else none }
        else
          { o.status with
            leftDoorUnlocked := unlocked
            leftDoorUnlockedEventIdx := if unlocked then evIdx? else none }
      g.setObjectAt i { o with status := st' } hi rfl rfl
    | none => g
  | .counters target kind delta _ =>
    applyPermanentCounterEvent g target kind delta evIdx?
  | .attached .. | .unattached .. | .attachedToPlayer .. | .unattachedFromPlayer .. =>
    applyPermanentAttachEvent g e evIdx?
  | .designation object d gained =>
    applyPermanentDesignationEvent g object d gained evIdx?

/-! ### Composable Tier-A Harness Designation Lemmas (CR 701.64) -/

/-- CR 701.64a–b: Applying `PermanentEvent.designation object .harnessed gained`
updates solely `status.harnessed := gained` on the matching object and leaves
`g` unchanged when `object.id` is absent. -/
theorem applyPermanentDesignationEvent_harnessed (g : Game) (object : EventObject)
    (gained : Bool) (evIdx? : Option Nat) :
    applyPermanentDesignationEvent g object .harnessed gained evIdx? =
      match h : findEventObjectIdx? g object.id with
      | some i =>
        have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
        let o := g.objects[i]
        g.setObjectAt i { o with status := { o.status with harnessed := gained } } hi rfl rfl
      | none => g := by
  unfold applyPermanentDesignationEvent
  split <;> rfl

/-- CR 701.64b: Any non-`.harnessed` `PermanentDesignation` event preserves
`g.objects.size` and every object's `id`, `zone`, and `status.harnessed`. -/
theorem applyPermanentDesignationEvent_other_preserves_harnessed (g : Game)
    (object : EventObject) (d : PermanentDesignation) (hd : d ≠ .harnessed)
    (gained : Bool) (evIdx? : Option Nat) :
    (applyPermanentDesignationEvent g object d gained evIdx?).objects.size = g.objects.size ∧
    ∀ (k : Nat) (hk : k < g.objects.size)
      (hk' : k < (applyPermanentDesignationEvent g object d gained evIdx?).objects.size),
      ((applyPermanentDesignationEvent g object d gained evIdx?).objects[k]'hk').id = (g.objects[k]'hk).id ∧
      ((applyPermanentDesignationEvent g object d gained evIdx?).objects[k]'hk').zone = (g.objects[k]'hk).zone ∧
      ((applyPermanentDesignationEvent g object d gained evIdx?).objects[k]'hk').status.harnessed = (g.objects[k]'hk).status.harnessed := by
  have hst : ∀ (st : Status), (applyPermanentStatusDesignation st d gained evIdx?).harnessed = st.harnessed := by
    intro st
    cases d with
    | harnessed => exact absurd rfl hd
    | goaded _ _ => rfl
    | prepared | saddled | solved | suspected | monstrous _ | renowned | classLevel _ | echoUnpaid | ringBearer => rfl
  have hmod : ∀ (p : PlayerId) (f : Player → Player), (g.modifyPlayer p f).objects = g.objects := by
    intro p f; unfold Game.modifyPlayer; split <;> rfl
  unfold applyPermanentDesignationEvent
  split
  · cases d with
    | ringBearer =>
      dsimp only
      split
      · split
        · refine ⟨by rw [hmod], fun k hk hk' => ?_⟩
          simp [hmod]
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
      · split
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | harnessed => exact absurd rfl hd
    | _ =>
      refine ⟨by simp [Game.setObjectAt], fun k hk hk' => ?_⟩
      simp only [Game.setObjectAt, Array.getElem_set]
      split
      · rename_i heq; subst heq; exact ⟨rfl, rfl, hst _⟩
      · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- CR 701.60a / CR 613.7: Applying `PermanentEvent.designation object .suspected gained`
updates solely `status.suspected := gained` and
`status.suspectedEventIdx := if gained then evIdx?.orElse (fun _ => o.status.suspectedEventIdx) else none`
on the matching object and leaves `g` unchanged when `object.id` is absent. -/
theorem applyPermanentDesignationEvent_suspected (g : Game) (object : EventObject)
    (gained : Bool) (evIdx? : Option Nat) :
    applyPermanentDesignationEvent g object .suspected gained evIdx? =
      match h : findEventObjectIdx? g object.id with
      | some i =>
        have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
        let o := g.objects[i]
        let evIdx := if gained then evIdx?.orElse (fun _ => o.status.suspectedEventIdx) else none
        g.setObjectAt i
          { o with status := { o.status with suspected := gained, suspectedEventIdx := evIdx } }
          hi rfl rfl
      | none => g := by
  unfold applyPermanentDesignationEvent
  split <;> rfl

/-- CR 701.60a: Any non-`.suspected` `PermanentDesignation` event preserves
`g.objects.size` and every object's `id`, `zone`, `status.suspected`, and
`status.suspectedEventIdx`. -/
theorem applyPermanentDesignationEvent_other_preserves_suspected (g : Game)
    (object : EventObject) (d : PermanentDesignation) (hd : d ≠ .suspected)
    (gained : Bool) (evIdx? : Option Nat) :
    (applyPermanentDesignationEvent g object d gained evIdx?).objects.size = g.objects.size ∧
    ∀ (k : Nat) (hk : k < g.objects.size)
      (hk' : k < (applyPermanentDesignationEvent g object d gained evIdx?).objects.size),
      ((applyPermanentDesignationEvent g object d gained evIdx?).objects[k]'hk').id = (g.objects[k]'hk).id ∧
      ((applyPermanentDesignationEvent g object d gained evIdx?).objects[k]'hk').zone = (g.objects[k]'hk).zone ∧
      ((applyPermanentDesignationEvent g object d gained evIdx?).objects[k]'hk').status.suspected =
        (g.objects[k]'hk).status.suspected ∧
      ((applyPermanentDesignationEvent g object d gained evIdx?).objects[k]'hk').status.suspectedEventIdx =
        (g.objects[k]'hk).status.suspectedEventIdx := by
  have hst : ∀ (st : Status),
      (applyPermanentStatusDesignation st d gained evIdx?).suspected = st.suspected ∧
      (applyPermanentStatusDesignation st d gained evIdx?).suspectedEventIdx = st.suspectedEventIdx := by
    intro st
    cases d with
    | suspected => exact absurd rfl hd
    | goaded _ _ => exact ⟨rfl, rfl⟩
    | prepared | harnessed | saddled | solved | monstrous _ | renowned | classLevel _ | echoUnpaid | ringBearer =>
      exact ⟨rfl, rfl⟩
  have hmod : ∀ (p : PlayerId) (f : Player → Player), (g.modifyPlayer p f).objects = g.objects := by
    intro p f; unfold Game.modifyPlayer; split <;> rfl
  unfold applyPermanentDesignationEvent
  split
  · cases d with
    | ringBearer =>
      dsimp only
      split
      · split
        · refine ⟨by rw [hmod], fun k hk hk' => ?_⟩
          simp [hmod]
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      · split
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    | suspected => exact absurd rfl hd
    | _ =>
      refine ⟨by simp [Game.setObjectAt], fun k hk hk' => ?_⟩
      simp only [Game.setObjectAt, Array.getElem_set]
      split
      · rename_i heq; subst heq; exact ⟨rfl, rfl, (hst _).1, (hst _).2⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- CR 702.112a–b: Applying `PermanentEvent.designation object .renowned gained`
updates solely `status.renowned := gained` on the matching object and leaves `g`
unchanged when `object.id` is absent. -/
theorem applyPermanentDesignationEvent_renowned (g : Game) (object : EventObject)
    (gained : Bool) (evIdx? : Option Nat) :
    applyPermanentDesignationEvent g object .renowned gained evIdx? =
      match h : findEventObjectIdx? g object.id with
      | some i =>
        have hi : i < g.objects.size := findEventObjectIdx?_lt g object.id i h
        let o := g.objects[i]
        g.setObjectAt i { o with status := { o.status with renowned := gained } } hi rfl rfl
      | none => g := by
  unfold applyPermanentDesignationEvent
  split <;> rfl

/-- CR 702.112b: Any non-`.renowned` `PermanentDesignation` event preserves
`g.objects.size` and every object's `id`, `zone`, and `status.renowned`. -/
theorem applyPermanentDesignationEvent_other_preserves_renowned (g : Game)
    (object : EventObject) (d : PermanentDesignation) (hd : d ≠ .renowned)
    (gained : Bool) (evIdx? : Option Nat) :
    (applyPermanentDesignationEvent g object d gained evIdx?).objects.size = g.objects.size ∧
    ∀ (k : Nat) (hk : k < g.objects.size)
      (hk' : k < (applyPermanentDesignationEvent g object d gained evIdx?).objects.size),
      ((applyPermanentDesignationEvent g object d gained evIdx?).objects[k]'hk').id = (g.objects[k]'hk).id ∧
      ((applyPermanentDesignationEvent g object d gained evIdx?).objects[k]'hk').zone = (g.objects[k]'hk).zone ∧
      ((applyPermanentDesignationEvent g object d gained evIdx?).objects[k]'hk').status.renowned =
        (g.objects[k]'hk).status.renowned := by
  have hst : ∀ (st : Status), (applyPermanentStatusDesignation st d gained evIdx?).renowned = st.renowned := by
    intro st
    cases d with
    | renowned => exact absurd rfl hd
    | goaded _ _ => rfl
    | prepared | harnessed | saddled | solved | suspected | monstrous _ | classLevel _ | echoUnpaid | ringBearer => rfl
  have hmod : ∀ (p : PlayerId) (f : Player → Player), (g.modifyPlayer p f).objects = g.objects := by
    intro p f; unfold Game.modifyPlayer; split <;> rfl
  unfold applyPermanentDesignationEvent
  split
  · cases d with
    | ringBearer =>
      dsimp only
      split
      · split
        · refine ⟨by rw [hmod], fun k hk hk' => ?_⟩
          simp [hmod]
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
      · split
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | renowned => exact absurd rfl hd
    | _ =>
      refine ⟨by simp [Game.setObjectAt], fun k hk hk' => ?_⟩
      simp only [Game.setObjectAt, Array.getElem_set]
      split
      · rename_i heq; subst heq; exact ⟨rfl, rfl, hst _⟩
      · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

end Game
end Mtg.Engine
