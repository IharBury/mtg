import Mtg.Engine.Game.Casting

/-!
# Modeled trigger helpers

Supporting helpers for trigger resolution, boast, teamwork, and pay-or-counter
flows.
-/

namespace Mtg.Engine
namespace Game

/-- Let `controller` cast the exiled nonland with any type of mana until end of turn. -/
def grantWidowCast (g : Game) (controller : PlayerId) (exiled : Option ObjectId)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame controller then g
  else
    match exiled.bind g.findObject? with
    | none => g.logMsg "No nonland card was exiled"
    | some o =>
      if !isCastableObject o || g.isLand o then
        g.logMsg "No nonland card was exiled"
      else
        let cause := cause.orElse (fun _ => g.lastMoveCauseOf? o.id)
        g.createEffect (.playPermission o.id {
          player := controller
          anyMana := true
          landsAllowed := false }) (cause := cause)
          |>.logMsg s!"{(g.player controller).name} may cast {g.name o} until end of turn"

/-- Commit staged multi-slot retarget choices on `spellId` after all slots have
been answered (CR 115.3 / 115.7d / MSH 722). -/
def commitStagedSpellTargets (g : Game) (spellId : ObjectId) (staged : Array Target) : Game :=
  if staged.isEmpty then g
  else
    match g.stack.findIdx? (fun e => e.objectId == spellId), g.findObject? spellId with
    | some i, some spell =>
      let e := g.stack[i]!
      if staged == e.targets then g
      else
        let spec := g.targetSpecOf spell
        if g.validTargetArrayForEntry e spell spec staged (allowUnchangedIllegal := true) then
          g.setStackEntryTargets spellId staged (dividedDamage := e.dividedDamage)
            |>.logMsg "A new target is chosen for the spell"
        else
          g.logMsg "That target stays unchanged"
    | _, _ => g.logMsg "The spell is no longer on the stack"

/-- Ask to change the spell's target at `index`, then the later slots, staging
choices across slots before committing (CR 115.3 / 115.7d). -/
def offerSpellRetarget (g : Game) (controller : PlayerId) (spellId : ObjectId)
    (index : Nat) (staged : Array Target := #[]) (mustChange : Bool := false) : Game :=
  match g.stackEntry? spellId with
  | none => g
  | some e =>
    if index < e.targets.size then
      let curStaged := if staged.isEmpty then e.targets else staged
      let msg :=
        if mustChange then "Choose a new target for the spell"
        else "You may choose a new target for the spell"
      g.beginResolutionChoice controller
        (.retargetStackObjects #[spellId] index curStaged (strictErrors := mustChange) (mustChange := mustChange))
        msg
    else
      g.commitStagedSpellTargets spellId staged

end Game
end Mtg.Engine
