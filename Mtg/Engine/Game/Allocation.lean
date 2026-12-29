import Mtg.Engine.Game.Expiry.Core

/-!
# Object allocation

Fresh object ids and timestamps, materializing new `GameObject`s, and
putting spells and activated abilities on the stack (CR 405).
-/

namespace Mtg.Engine
namespace Game

/-- Materialize a new object identity and timestamp via `EngineChange.materializeObject`
without emitting `ZoneEvent.created` (CR 103.2 / 114 / 405 / 602.2a). -/
def allocObject (g : Game) (printed : CardDef) (owner : PlayerId) (zone : Zone)
    (controller : Option PlayerId := none) (status : Status := {})
    (abilityEffect : Option Effect := none)
    (triggeredAbility : Option TriggeredAbility := none)
    (sourceId : Option ObjectId := none)
    (attachedTo : Option ObjectId := none)
    (adventurerCard : Option CardDef := none)
    (isCommander : Bool := false)
    (grantorId? : Option ObjectId := none) : Game × GameObject :=
  let id : ObjectId := ⟨g.nextObjectId⟩
  let ts : Nat := g.timestamp + 1
  let obj : GameObject := {
    id, printed, owner, controller, zone, status,
    timestamp := ts,
    abilityEffect, triggeredAbility, sourceId,
    attachedTo := if zone == .battlefield then attachedTo else none,
    adventurerCard,
    isCommander,
    defaultController := if zone == .battlefield then controller else none,
    grantorId?
  }
  let g' := g.change (.materializeObject obj)
  have hobj : g'.HasObject id := g.change_materializeObject_hasObject obj
  (g', g'.object id hobj)

theorem allocObject_hasObject (g : Game) (printed : CardDef) (owner : PlayerId) (zone : Zone)
    (controller : Option PlayerId := none) (status : Status := {})
    (abilityEffect : Option Effect := none)
    (triggeredAbility : Option TriggeredAbility := none)
    (sourceId : Option ObjectId := none)
    (attachedTo : Option ObjectId := none)
    (adventurerCard : Option CardDef := none)
    (isCommander : Bool := false)
    (grantorId? : Option ObjectId := none) :
    let res := g.allocObject printed owner zone controller status abilityEffect
      triggeredAbility sourceId attachedTo adventurerCard isCommander grantorId?
    res.1.HasObject res.2.id := by
  unfold allocObject
  dsimp only
  rw [object_id]
  exact g.change_materializeObject_hasObject _

theorem allocObject_preserves_hasObject (g : Game) (printed : CardDef) (owner : PlayerId) (zone : Zone)
    (controller : Option PlayerId := none) (status : Status := {})
    (abilityEffect : Option Effect := none)
    (triggeredAbility : Option TriggeredAbility := none)
    (sourceId : Option ObjectId := none)
    (attachedTo : Option ObjectId := none)
    (adventurerCard : Option CardDef := none)
    (isCommander : Bool := false)
    (grantorId? : Option ObjectId := none)
    (id : ObjectId) (h : g.HasObject id) :
    (g.allocObject printed owner zone controller status abilityEffect
      triggeredAbility sourceId attachedTo adventurerCard isCommander grantorId?).1.HasObject id := by
  unfold allocObject
  dsimp only
  exact g.change_materializeObject_preserves_hasObject _ none true id h

/-- Push a stack entry for an already-allocated object (CR 601.2a / 602.2a / 603.3). -/
def putStackEntry (g : Game) (controller : PlayerId) (objectId : ObjectId)
    (delayedTrigger : Option (DelayedTriggerKind × EventCause) := none)
    (lastKnownPower : Option Int := none)
    (lastKnownToughness : Option Int := none) : Game :=
  g.changes #[
    .pushStack { objectId, controller, targets := #[], delayedTrigger, lastKnownPower, lastKnownToughness },
    .consecutivePasses 0]

/-- Allocate a stack object representing an activated or triggered ability of
`source` (CR 602.2a / 603.3). -/
def allocStackAbility (g : Game) (source : GameObject) (controller : PlayerId)
    (abilityEffect : Option Effect := none)
    (triggeredAbility : Option TriggeredAbility := none)
    (grantorId? : Option ObjectId := none) : Game × GameObject :=
  g.allocObject
    { name := s!"{g.name source}'s ability", types := #[] }
    source.owner .stack (some controller)
    (abilityEffect := abilityEffect) (triggeredAbility := triggeredAbility)
    (sourceId := some source.id) (grantorId? := grantorId?)

/-- Allocate a stack ability of `source` and push it onto the stack. -/
def putStackAbility (g : Game) (source : GameObject) (controller : PlayerId)
    (abilityEffect : Option Effect := none)
    (triggeredAbility : Option TriggeredAbility := none)
    (lastKnownPower : Option Int := none)
    (lastKnownToughness : Option Int := none)
    (delayedTrigger : Option (DelayedTriggerKind × EventCause) := none)
    (grantorId? : Option ObjectId := none) : Game × GameObject :=
  let (g, obj) := g.allocStackAbility source controller abilityEffect triggeredAbility grantorId?
  (g.putStackEntry controller obj.id delayedTrigger lastKnownPower lastKnownToughness, obj)

/-- Create the exiled copy of `o`'s prepare spell and grant permission to cast
it while `o` remains prepared (ruling 742). -/
def createPreparedCopy (g : Game) (o : GameObject) (face : SubFace)
    (cause : Option EventCause := none) : Game :=
  let p := (g.controllerOf o).getD o.owner
  let copyId : ObjectId := ⟨g.nextObjectId⟩
  let copyTs := g.timestamp + 1
  let copyObj : GameObject := {
    id := copyId
    printed := face.toCardDef
    owner := p
    zone := .exile
    timestamp := copyTs
    isCopy := true
  }
  let resolvedCause := g.resolveOptionalCause cause (fallbackSrc := some o.id) (fallbackCtrl := some p)
  let g := g.record (GameEvent.created g.turnNumber p (g.snapshot copyObj) (cause := resolvedCause))
  g.createEffectNoReconcile (.playPermission copyId {
    player := p
    whileExiled := true
    prepareSource := some o.id }) (cause := some resolvedCause)

/-- Ensure the exiled copy of `o`'s prepare spell exists when `o` enters
already prepared (CR 614.1c, ruling 742). -/
def ensurePreparedCopy (g : Game) (o : GameObject) : Game :=
  if !o.status.prepared || (g.preparedCopyOf? o.id).isSome then g
  else
    match (g.baseCard o).prepareFace with
    | none => g
    | some face =>
      let g := g.createPreparedCopy o face (cause := some (.gameRule .staticAbility))
      g.logMsg s!"{g.name o} becomes prepared. A copy of {face.name} is exiled"

/-- Karn, Argent Defender: an artifact or creature entering doesn't cause
abilities to trigger. Checked with the permanent as it exists on the
battlefield (rulings 891–893). Replacement effects still apply (ruling 890). -/
def enteringCausesNoTriggers (g : Game) (o : GameObject) : Bool :=
  (g.isCreature o || (g.types o).contains .artifact) &&
    g.battlefield.any (fun src =>
      (g.staticAbilities src).any fun ab =>
        ab.anyRule fun _ r =>
          match r with
          | .trigger (.suppressEnteringTriggers _ none) => true
          | _ => false)

/-- CR 306.5b: a planeswalker enters with loyalty counters equal to its
printed loyalty (placed in `entersWith` during the zone change). -/
def enterWithLoyalty (g : Game) (o : GameObject) : Game :=
  if o.status.faceDown then g
  else
    let bc := g.baseCard o
    match g.isPlaneswalker o, bc.loyalty with
    | true, some n =>
      if n > 0 && o.status.loyaltyCounters > 0 then
        let k := o.status.loyaltyCounters
        g.logMsg s!"{g.name o} enters with {k} loyalty counter(s)"
      else g
    | _, _ => g

/-- “This creature enters with N +1/+1 counters on it” (placed in `entersWith`
during the zone change). -/
private def plusOneManaRiderBonus (g : Game) (o : GameObject) : Nat :=
  if !g.wasCast o.id then 0
  else
    let sid := GameEvent.stackSpellIdOf g.events o.id
    let condBonus :=
      let condRiders := GameEvent.conditionalPlusOneCounterManaRidersSpentOn g.events sid
      if condRiders.isEmpty then 0
      else
        let oTypes := g.types o
        let oSups := g.supertypes o
        let oSubs := g.subtypes o
        let oMv := g.objectManaValue o
        let oHasX := (g.copiableValues o).manaCost.containsX
        condRiders.foldl (fun acc (pred, n) =>
          if pred.satisfies oTypes oSups oSubs o.isCommander oMv oHasX then acc + n else acc) 0
    GameEvent.plusOneCounterManaRidersSpentOn g.events sid +
      condBonus +
      GameEvent.commanderPlusOneRidersSpentOn g.events sid o.owner o.isCommander

def enterWithPlusOnes (g : Game) (o : GameObject) : Game :=
  if o.status.faceDown || o.status.plusOnePlusOne == 0 then g
  else
    let hasFixedPlusOne :=
      (g.staticAbilities o).any fun ab =>
        ab.anyReplacement fun _ sp =>
          match sp with
          | .entersWithCounters .self .plusOnePlusOne (.const n) false => n > 0
          | _ => false
    if !hasFixedPlusOne && g.plusOneManaRiderBonus o == 0 then g
    else
      let n := o.status.plusOnePlusOne
      g.logMsg s!"{g.name o} enters with {n} +1/+1 counter(s)"

def enterWithIndestructibleCounter (g : Game) (o : GameObject) : Game :=
  let hasInd :=
    (g.staticAbilities o).any fun ab =>
      ab.anyReplacement fun _ sp =>
        match sp with
        | .entersWithCounters .self .indestructible _ false => true
        | _ => false
  if !o.status.faceDown && hasInd && o.status.indestructibleCounters > 0 then
    let phrase := CounterKind.indestructible.countersPhrase o.status.indestructibleCounters
    g.logMsg s!"{g.name o} enters with {phrase}"
  else g

def enterWithShield (g : Game) (o : GameObject) : Game :=
  if o.status.faceDown || o.status.shield == 0 then g
  else
    let hasShield :=
      (g.staticAbilities o).any fun ab =>
        ab.anyReplacement fun _ sp =>
          match sp with
          | .entersWithCounters .self .shield _ false => true
          | _ => false
    if !hasShield then g
    else
      let n := o.status.shield
      g.logMsg s!"{g.name o} enters with {n} shield counter(s)"

def enterWithXPlusOnes (g : Game) (o : GameObject) : Game :=
  let sas := g.staticAbilities o
  let hasXPlusOne :=
    sas.any fun ab =>
      ab.anyReplacement fun _ sp =>
        match sp with
        | .entersWithCounters .self .plusOnePlusOne .chosenX false => true
        | _ => false
  let hasFixedPlusOne :=
    sas.any fun ab =>
      ab.anyReplacement fun _ sp =>
        match sp with
        | .entersWithCounters .self .plusOnePlusOne (.const n) false => n > 0
        | _ => false
  if !o.status.faceDown && hasXPlusOne &&
      ((g.chosenXOf? o.id).getD 0) > 0 &&
      o.status.plusOnePlusOne > 0 &&
      !hasFixedPlusOne then
    let n := o.status.plusOnePlusOne
    g.logMsg s!"{g.name o} enters with {n} +1/+1 counter(s)"
  else g

def enterWithHope (g : Game) (o : GameObject) : Game :=
  let hasHope :=
    (g.staticAbilities o).any fun ab =>
      ab.anyReplacement fun _ sp =>
        match sp with
        | .entersWithCounters .self .hope _ false => true
        | _ => false
  if !o.status.faceDown && hasHope && o.status.hope > 0 then
    g.logMsg s!"{g.name o} enters with {o.status.hope} hope counter(s)"
  else g

/-- Counters and statuses a permanent enters with (CR 614.1c / 614.12):
loyalty, +1/+1, indestructible, shield, X +1/+1, prepared, and hope. The
counters and `prepared` status are placed in `moved.after` / `created.object`
and `entersWith` during the atomic zone change; this step logs the entry
effects, queues loyalty-put triggers, and creates the exiled prepare copy. -/

theorem enterWithLoyalty_hasObject_iff (g : Game) (o : GameObject) (id : ObjectId) :
    (g.enterWithLoyalty o).HasObject id ↔ g.HasObject id := by
  unfold enterWithLoyalty
  split
  · exact Iff.rfl
  · dsimp only; split
    · split
      · exact g.logMsg_hasObject_iff _ id
      · exact Iff.rfl
    · exact Iff.rfl

theorem enterWithPlusOnes_hasObject_iff (g : Game) (o : GameObject) (id : ObjectId) :
    (g.enterWithPlusOnes o).HasObject id ↔ g.HasObject id := by
  unfold enterWithPlusOnes
  split
  · exact Iff.rfl
  · dsimp only
    split
    · exact Iff.rfl
    · exact g.logMsg_hasObject_iff _ id

theorem enterWithIndestructibleCounter_hasObject_iff (g : Game) (o : GameObject) (id : ObjectId) :
    (g.enterWithIndestructibleCounter o).HasObject id ↔ g.HasObject id := by
  unfold enterWithIndestructibleCounter
  dsimp only; split
  · exact g.logMsg_hasObject_iff _ id
  · exact Iff.rfl

theorem enterWithShield_hasObject_iff (g : Game) (o : GameObject) (id : ObjectId) :
    (g.enterWithShield o).HasObject id ↔ g.HasObject id := by
  unfold enterWithShield
  split
  · exact Iff.rfl
  · dsimp only; split
    · exact Iff.rfl
    · exact g.logMsg_hasObject_iff _ id

theorem enterWithXPlusOnes_hasObject_iff (g : Game) (o : GameObject) (id : ObjectId) :
    (g.enterWithXPlusOnes o).HasObject id ↔ g.HasObject id := by
  unfold enterWithXPlusOnes
  dsimp only; split
  · exact g.logMsg_hasObject_iff _ id
  · exact Iff.rfl

theorem createPreparedCopy_preserves_hasObject (g : Game) (o : GameObject) (face : SubFace)
    (cause : Option EventCause) (id : ObjectId) (h : g.HasObject id) :
    (g.createPreparedCopy o face cause).HasObject id := by
  unfold createPreparedCopy
  dsimp only
  rw [createEffectNoReconcile_hasObject_iff]
  exact g.record_created_preserves_hasObject _ _ _ _ id h

theorem ensurePreparedCopy_preserves_hasObject (g : Game) (o : GameObject) (id : ObjectId)
    (h : g.HasObject id) :
    (g.ensurePreparedCopy o).HasObject id := by
  unfold ensurePreparedCopy
  split
  · exact h
  · split
    · exact h
    · rw [logMsg_hasObject_iff]
      exact createPreparedCopy_preserves_hasObject g o _ _ id h

theorem enterWithHope_hasObject_iff (g : Game) (o : GameObject) (id : ObjectId) :
    (g.enterWithHope o).HasObject id ↔ g.HasObject id := by
  unfold enterWithHope
  dsimp only; split
  · exact g.logMsg_hasObject_iff _ id
  · exact Iff.rfl

def applyEntersWith (g : Game) (o : GameObject) (h : g.HasObject o.id) : Game :=
  let id := o.id
  let g1 := g.enterWithLoyalty (g.object id h)
  have h1 : g1.HasObject id := (g.enterWithLoyalty_hasObject_iff _ id).mpr h
  let g2 := g1.enterWithPlusOnes (g1.object id h1)
  have h2 : g2.HasObject id := (g1.enterWithPlusOnes_hasObject_iff _ id).mpr h1
  let g3 := g2.enterWithIndestructibleCounter (g2.object id h2)
  have h3 : g3.HasObject id := (g2.enterWithIndestructibleCounter_hasObject_iff _ id).mpr h2
  let g4 := g3.enterWithShield (g3.object id h3)
  have h4 : g4.HasObject id := (g3.enterWithShield_hasObject_iff _ id).mpr h3
  let g5 := g4.enterWithXPlusOnes (g4.object id h4)
  have h5 : g5.HasObject id := (g4.enterWithXPlusOnes_hasObject_iff _ id).mpr h4
  let g6 := g5.ensurePreparedCopy (g5.object id h5)
  have h6 : g6.HasObject id := g5.ensurePreparedCopy_preserves_hasObject _ id h5
  g6.enterWithHope (g6.object id h6)

theorem applyEntersWith_preserves_hasObject (g : Game) (o : GameObject)
    (h : g.HasObject o.id) (id : ObjectId) (hid : g.HasObject id) :
    (g.applyEntersWith o h).HasObject id := by
  unfold applyEntersWith
  dsimp only
  rw [enterWithHope_hasObject_iff]
  apply ensurePreparedCopy_preserves_hasObject
  rw [enterWithXPlusOnes_hasObject_iff, enterWithShield_hasObject_iff,
    enterWithIndestructibleCounter_hasObject_iff, enterWithPlusOnes_hasObject_iff,
    enterWithLoyalty_hasObject_iff]
  exact hid

private def addLoreLogs (g : Game) (oName : String) (i n : Nat) : Game :=
  if h : i < n then
    addLoreLogs (g.logMsg s!"{oName} gets a lore counter ({i + 1})") oName (i + 1) n
  else g
termination_by n - i

private theorem addLoreLogs_hasObject_iff (g : Game) (oName : String) (i n : Nat) (id : ObjectId) :
    (addLoreLogs g oName i n).HasObject id ↔ g.HasObject id := by
  unfold addLoreLogs
  split
  · rw [addLoreLogs_hasObject_iff, logMsg_hasObject_iff]
  · exact Iff.rfl
termination_by n - i

/-- As a Saga enters, put a lore counter on it (CR 715.3a). The lore counter(s)
are placed in `entersWith` during the zone change, so we log the lore
counter(s) on `o`. -/
def addLoreAsSagaEnters (g : Game) (o : GameObject) : Game :=
  if (g.controllerOf o).isSome && g.hasSubtype o .saga && !o.status.faceDown && o.status.lore > 0 then
    addLoreLogs g (g.name o) 0 o.status.lore
  else g

theorem addLoreAsSagaEnters_hasObject_iff (g : Game) (o : GameObject) (id : ObjectId) :
    (g.addLoreAsSagaEnters o).HasObject id ↔ g.HasObject id := by
  unfold addLoreAsSagaEnters
  split
  · exact addLoreLogs_hasObject_iff ..
  · exact Iff.rfl

/-- Batch-scoped post-entry effects (`applyEntersWith`, `addLoreAsSagaEnters`,
and Karn's trigger-suppression log) without prompting stack-placement trigger
targets yet (used inside simultaneous-entry batches such as `runLinkedExileBatch`). -/
def afterPermanentEntersInBatch (g : Game) (o : GameObject) : Game :=
  match hfind : g.findObject? o.id with
  | none => g
  | some cur =>
    if !cur.isOnBattlefield then
      if let .chooseReplacement .. := g.pending then
        g.chainWork (.afterLastPermanentEnters (some o.id))
      else g
    else
      have h0 : g.HasObject o.id := findObject?_some_hasObject hfind
      have hcurId : cur.id = o.id := g.findObject?_get_id o.id cur hfind
      let g1 := g.applyEntersWith cur (hcurId ▸ h0)
      have h1 : g1.HasObject o.id := g.applyEntersWith_preserves_hasObject cur (hcurId ▸ h0) o.id h0
      let o1 := g1.object o.id h1
      let g2 := g1.addLoreAsSagaEnters o1
      have h2 : g2.HasObject o.id := (g1.addLoreAsSagaEnters_hasObject_iff o1 o.id).mpr h1
      let o2 := g2.object o.id h2
      if g2.enteringCausesNoTriggers o2 then
        g2.logMsg s!"{g2.name o2} entering doesn't cause abilities to trigger"
      else g2

end Game
end Mtg.Engine
