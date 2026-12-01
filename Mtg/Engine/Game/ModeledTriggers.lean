import Mtg.Engine.Game.ResolutionEffects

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

/-- Finish entering and animating token(s) recorded in `recentTokenIds` for
Ultron's artifact-copy trigger (MSH 547 / 574 / 656). -/
def finishArtifactCopyTokens (g : Game) : Game :=
  let ids := g.recentTokenIds
  let g := if g.continuations.isEmpty then g else g.change (.recentTokenIds #[])
  ids.foldl (fun g tid =>
    match g.findObject? tid with
    | none => g
    | some tok =>
      if !tok.isOnBattlefield then g
      else
        let g := g.afterPermanentEnters tok
        match g.findObject? tid with
        | none => g
        | some tok =>
          if !tok.isOnBattlefield || g.isCreature tok then g
          else
            let g := g.withBatch none fun g =>
              let g := g.createEffect
                (.layered (.objects #[tok.id]) (.types .add #[.creature] #[.robot, .villain] #[]) .indefinite)
              g.createEffect
                (.layered (.objects #[tok.id]) (.ptSet 2 2) .indefinite)
            g.logMsg s!"{g.name tok} becomes a 2/2 Robot Villain creature after it enters") g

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
    (index : Nat) (staged : Array Target := #[]) : Game :=
  match g.stackEntry? spellId with
  | none => g
  | some e =>
    if index < e.targets.size then
      let curStaged := if staged.isEmpty then e.targets else staged
      g.beginResolutionChoice controller
        (.retargetStackObjects #[spellId] index curStaged (strictErrors := false))
        "You may choose a new target for the spell"
    else
      g.commitStagedSpellTargets spellId staged

/-- Add `types` to `p`'s mana pool and log it (shared `.addMana` resolution). -/
def addManaLogged (g : Game) (p : PlayerId) (types : Array ManaType)
    (source : Option ObjectId := none) : Game :=
  if !g.stillInGame p then g
  else
    let g := g.addManaUnits p (types.map fun t => { mana := t, source })
      (cause := g.resolvingOneShotCause p source)
    g.logMsg s!"{(g.player p).name} adds mana"

end Game
end Mtg.Engine
