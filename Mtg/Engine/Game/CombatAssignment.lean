import Mtg.Engine.Game.EvalExpr
import Mtg.Engine.Game.TriggerMatch

/-!
# Combat damage assignment (CR 510.1)

Assigned-damage queries, lethal damage remaining (deathtouch-aware,
CR 702.2c), first-strike rounds (CR 510.4 / 702.7b), and which creatures still
need a combat-damage-assignment choice.
-/

namespace Mtg.Engine
namespace Game

/-- Combat damage already assigned to `id` in `asgns`. -/
def damageAssignedTo (asgns : Array CreatureCombatAssignment) (id : ObjectId) : Int :=
  asgns.foldl
    (fun acc a =>
      acc + a.toCreatures.foldl (fun n (tid, amt) => if tid == id then n + amt else n) 0)
    0

/-- Remaining lethal for trample (CR 702.19b): toughness minus marked damage
and damage already assigned this step. Any positive assignment from a
deathtouch source is lethal (CR 702.2c). `fromDeathtouch` is the source
currently assigning, so that source needs only 1 more if lethal remains. -/
def lethalRemaining (g : Game) (o : GameObject) (already : Array CreatureCombatAssignment)
    (fromDeathtouch := false) : Int :=
  let remaining := max (g.toughness o - o.status.damage - damageAssignedTo already o.id) 0
  let alreadyDeathtouch := already.any (fun a =>
    a.toCreatures.any (fun (tid, amt) => tid == o.id && amt > 0) &&
      match g.findObject? a.source with
      | some src => g.hasDeathtouch src
      | none => false)
  if remaining == 0 || alreadyDeathtouch then 0
  else if fromDeathtouch then 1
  else remaining

/-- True when any attacking or blocking creature has first strike or double
strike (CR 510.4 / 702.7b). -/
def combatHasFirstStrike (g : Game) : Bool :=
  g.battlefield.any (fun o =>
    g.isCreature o && (g.hasFirstStrike o || g.hasDoubleStrike o) &&
      (o.status.attacking || !o.status.blocking.isEmpty))

/-- Creatures that assign combat damage in the current half of CR 510.1.
A first-strike combat damage step includes only creatures with first strike or
double strike; the second step includes remaining creatures that had neither as
the first step began plus creatures with double strike (CR 510.4 / 702.7b–c). -/
def creaturesAssigningCombatDamage (g : Game) (forAttackers : Bool) : Array GameObject :=
  let all :=
    if forAttackers then
      g.battlefield.filter (fun o => g.isCreature o && o.status.attacking)
    else
      g.battlefield.filter (fun o => g.isCreature o && !o.status.blocking.isEmpty)
  if !g.combatHasFirstStrike && g.firstStrikeAssignedThisCombat.isEmpty then all
  else if !g.firstStrikeDamageDone then
    all.filter (fun o => g.hasFirstStrike o || g.hasDoubleStrike o)
  else
    all.filter (fun o =>
      if g.firstStrikeAssignedThisCombat.any (· == o.id) then
        g.hasDoubleStrike o
      else
        true)

/-- Legal creature recipients for `source`'s combat damage (CR 510.1c–d). -/
def legalCombatDamageRecipients (g : Game) (source : GameObject) (forAttackers : Bool) :
    Array GameObject :=
  if forAttackers then g.blockersOf source.id else g.creaturesBlockedBy source

/-- True when the player, planeswalker, or battle `source` is attacking is still
in combat as a valid attack destination (CR 506.4 / 506.4c / 800.4e / 810.7). -/
def hasLiveAttackDestination (g : Game) (source : GameObject) : Bool :=
  let ctrl := (g.controllerOf source).getD g.activePlayer
  match source.status.attackingTarget with
  | some (.player p) => g.isLivingOpponentOf ctrl p
  | some (.planeswalker pwId) =>
    !g.removedFromCombatThisCombat pwId &&
      (g.findObject? pwId).any (fun pw =>
        pw.isOnBattlefield && g.isPlaneswalker pw &&
          (g.livingOpponents ctrl).any (fun pl => g.controlledBy pw pl.id))
  | some (.battle bId) =>
    !g.removedFromCombatThisCombat bId &&
      (g.findObject? bId).any (fun b =>
        b.isOnBattlefield &&
          (g.livingOpponents ctrl).any (fun pl => g.controlledBy b pl.id))
  | none =>
    g.isLivingOpponentOf ctrl (g.defendingPlayerOf source)

/-- True when leftover combat damage may be assigned to the player or
planeswalker `source` is attacking (unblocked, or trample while that attack
destination remains in combat; CR 506.4c / 510.1a / 702.19b / 702.19f). -/
def canAssignCombatDamageToDefendingPlayer (g : Game) (source : GameObject)
    (forAttackers : Bool) : Bool :=
  forAttackers && g.hasLiveAttackDestination source &&
    (!source.status.blocked || g.hasTrample source)

/-- Combat damage `source` assigns before any recipient checks (CR 510.1a):
its power, or its toughness while Ghalta, the Immovable (or a similar
effect) applies and toughness is greater, or the absolute value of a
negative power for Loot, the Anomaly. Neither changes the creature's power
(rulings 825 / 850 / 851). -/
def combatDamageAmount (g : Game) (source : GameObject) : Int :=
  let pw := g.power source
  let tg := g.toughness source
  let byToughnessStatic :=
    g.battlefield.any fun o =>
      let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
      (g.staticAbilities o).any fun ab =>
        ab.anyRule fun cond? r =>
          match r with
          | .combat (.assignCombatDamageByToughness sc onlyIfGreater) =>
            cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.evalObjectPred g env (.live source) sc.pred &&
              (!onlyIfGreater || tg > pw)
          | _ => false
  let byToughness :=
    byToughnessStatic ||
      (g.assignCombatDamageEqualToughness.any (g.controlledBy source ·) && tg > pw)
  let negAsPos :=
    let selfEnv : EvalEnv := { controller := (g.controllerOf source).getD source.owner, sourceId := some source.id }
    (g.staticAbilities source).any (fun ab =>
      ab.anyRule fun cond? r =>
        match r with
        | .combat (.assignNegativePowerAsPositive .self) => cond?.all (EvalExpr.evalCondition g selfEnv)
        | _ => false) ||
    g.battlefield.any (fun o =>
      let env : EvalEnv := { controller := (g.controllerOf o).getD o.owner, sourceId := some o.id }
      (g.staticAbilities o).any fun ab =>
        ab.anyRule fun cond? r =>
          match r with
          | .combat (.assignNegativePowerAsPositive (.matching sc)) =>
            cond?.all (EvalExpr.evalCondition g env) &&
              EvalExpr.evalObjectPred g env (.live source) sc.pred
          | _ => false)
  let amt :=
    if byToughness then tg
    else if negAsPos then Int.ofNat pw.natAbs
    else pw
  max amt 0

/-- Combat damage `source` must assign this step (CR 510.1a), or `0` if it
assigns none because no recipients remain (CR 510.1c–d). -/
def combatDamageToAssign (g : Game) (source : GameObject) (forAttackers : Bool) : Int :=
  if (g.legalCombatDamageRecipients source forAttackers).isEmpty &&
      !g.canAssignCombatDamageToDefendingPlayer source forAttackers then
    0
  else g.combatDamageAmount source

/-- True when any creature in this half has two or more creature recipients, so
its controller must divide combat damage (CR 510.1c–d). -/
def needsCombatDamageChoice (g : Game) (forAttackers : Bool) : Bool :=
  (g.creaturesAssigningCombatDamage forAttackers).any (fun o =>
    (g.legalCombatDamageRecipients o forAttackers).size ≥ 2 && g.combatDamageAmount o > 0)

end Game
end Mtg.Engine
